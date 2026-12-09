import OMAReductions.R_Green14_W_3_15_R2

-- Credit: @Augustjoe

/-!
Split a 218-site coloring at the two consecutive red sites on opposite
sides of the midpoint. Reflection makes the right-hand site at least as
far from the midpoint as the left-hand site. For a fixed gap, translation
then gives a window common to every location of that gap. The gap of
length nine uses two slightly longer windows to cover its positions.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R3

private theorem red_in_run {c : Nat → Bool}
    (noBlue : ∀ a d : Nat, 0 < d → a+14*d < 218 → ¬∀ t ≤ 14, c (a+t*d) = false)
    {o : Nat} (ho : o+14 < 218) : ∃ i, o ≤ i ∧ i ≤ o+14 ∧ c i = true := by
  classical
  by_contra missing
  apply noBlue o 1 (by decide) (by simpa using ho)
  intro t ht
  rw [Nat.mul_one]
  cases hc : c (o+t) with
  | false => rfl
  | true => exact False.elim (missing ⟨o+t, by omega, by omega, hc⟩)

private theorem central_pair {c : Nat → Bool}
    (noBlue : ∀ a d : Nat, 0 < d → a+14*d < 218 → ¬∀ t ≤ 14, c (a+t*d) = false) :
    ∃ p q, p ≤ 108 ∧ 109 ≤ q ∧ q ≤ 217 ∧ q ≤ p+15 ∧
      c p = true ∧ c q = true ∧ ∀ i, p < i → i < q → c i = false := by
  classical
  obtain ⟨u, hul, hur, hu⟩ := red_in_run noBlue (o := 94) (by decide)
  obtain ⟨v, hvl, hvr, hv⟩ := red_in_run noBlue (o := 109) (by decide)
  have left : ∃ j, j ≤ 108 ∧ c (108-j) = true :=
    ⟨108-u, by omega, by rwa [show 108-(108-u)=u by omega]⟩
  have right : ∃ j, j ≤ 108 ∧ c (109+j) = true :=
    ⟨v-109, by omega, by rwa [show 109+(v-109)=v by omega]⟩
  let l := Nat.find left
  let r := Nat.find right
  let p := 108-l
  let q := 109+r
  have hl : l ≤ 108 ∧ c p = true := Nat.find_spec left
  have hr : r ≤ 108 ∧ c q = true := Nat.find_spec right
  have blue (i : Nat) (hip : p < i) (hiq : i < q) : c i = false := by
    cases hci : c i with
    | false => rfl
    | true =>
      exfalso
      by_cases hil : i ≤ 108
      · have hidx : 108-i < l := by dsimp [p] at hip; omega
        apply Nat.find_min left hidx
        exact ⟨by omega, by rwa [show 108-(108-i)=i by omega]⟩
      · have hidx : i-109 < r := by dsimp [q] at hiq; omega
        apply Nat.find_min right hidx
        exact ⟨by have := hr.1; omega, by rwa [show 109+(i-109)=i by omega]⟩
  have hq : q ≤ 217 := by dsimp [q]; omega
  have gap : q ≤ p+15 := by
    by_contra bad
    obtain ⟨i, hi, hi', hred⟩ := red_in_run noBlue (o := p + 1) (by omega)
    simp [blue i (by omega) (by omega)] at hred
  exact ⟨p, q, by dsimp [p]; omega, by dsimp [q]; omega, hq, gap, hl.2, hr.2, blue⟩

private theorem shifted_progression {c : Nat → Bool} {n off : Nat} (hwidth : off+n ≤ 218)
    (h : ∃ (b : Bool) (a d : Nat), 0 < d ∧ a+(if b then 2 else 14)*d<n ∧
      ∀ t ≤ (if b then 2 else 14), c (off+(a+t*d)) = b) :
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a+(if b then 2 else 14)*d<218 ∧
      ∀ t ≤ (if b then 2 else 14), c (a+t*d) = b := by
  obtain ⟨b, a, d, hd, hab, hm⟩ := h
  refine ⟨b, off+a, d, hd, by omega, ?_⟩
  intro t ht
  simpa only [Nat.add_assoc] using hm t ht

def H1 : Prop :=
  ∀ (c : Nat → Bool) (p q : Nat), p ≤ 108 → 109 ≤ q → 217-p ≤ q → q ≤ p+2 →
    c p = true → c q = true → (∀ i, p < i → i < q → c i = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 218 ∧
      ∀ t ≤ (if b then 2 else 14), c (a+t*d) = b

def H2 : Prop :=
  ∀ (c : Nat → Bool) (right : Bool),
    let p := if right then 107 else 104
    let n := if right then 217 else 216
    c p = true → c (p+9) = true → (∀ i, p < i → i < p+9 → c i = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < n ∧
      ∀ t ≤ (if b then 2 else 14), c (a+t*d) = b

def H3 : Prop :=
  ∀ (c : Nat → Bool) (g : Nat), 4 ≤ g → g ≤ 14 → g % 2 = 0 →
    let p := (218-g)/2
    c p = true → c (p+g) = true → (∀ i, p < i → i < p+g → c i = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 110+p ∧
      ∀ t ≤ (if b then 2 else 14), c (a+t*d) = b

def H4 : Prop :=
  ∀ (c : Nat → Bool) (g : Nat), 3 ≤ g → g ≤ 15 → g % 2 = 1 → g ≠ 9 →
    let p := (218-g)/2
    c p = true → c (p+g) = true → (∀ i, p < i → i < p+g → c i = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 110+p ∧
      ∀ t ≤ (if b then 2 else 14), c (a+t*d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2.H2 := by
  classical
  intro small nine even odd c _
  have close (f : Nat → Bool) (p q : Nat) (hp : p ≤ 108) (hq : 109 ≤ q)
      (orient : 217-p ≤ q) (gap : q ≤ p+15) (hred : f p = true) (hred' : f q = true)
      (hblue : ∀ i, p < i → i < q → f i = false) :
      ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 218 ∧
        ∀ t ≤ (if b then 2 else 14), f (a+t*d) = b := by
    by_cases hsmall : q ≤ p+2
    · exact small f p q hp hq orient hsmall hred hred' hblue
    by_cases hnine : q = p+9
    · have useWindow (right : Bool) (hl : (if right then 107 else 104) ≤ p)
          (hu : (p-(if right then 107 else 104))+(if right then 217 else 216) ≤ 218) :
          ∃ (b : Bool) (a d : Nat), 0 < d ∧ a+(if b then 2 else 14)*d<218 ∧
            ∀ t ≤ (if b then 2 else 14), f (a+t*d)=b := by
        let base : Nat := if right then 107 else 104
        let width : Nat := if right then 217 else 216
        let off := p-base
        have hl' : off+base=p := by dsimp [off]; omega
        have hr' : off+(base+9)=q := by omega
        apply shifted_progression (c := f) (off := off) (n := width) hu
        have redAtLeft : (fun i => f (off+i)) base = true := by
          change f (off+base) = true
          rwa [hl']
        have redAtRight : (fun i => f (off+i)) (base+9) = true := by
          change f (off+(base+9)) = true
          rwa [hr']
        exact nine (fun i => f (off+i)) right
          redAtLeft redAtRight
          (fun i hi hj => hblue (off+i) (by omega) (by omega))
      by_cases hnear : p ≤ 106
      · exact useWindow false (by simp; omega) (by simp; omega)
      · exact useWindow true (by simp; omega) (by simp; omega)
    let g := q-p
    have gapEq : p+g=q := by dsimp [g]; omega
    have hg : 3 ≤ g := by omega
    have hg' : g ≤ 15 := by omega
    have hg9 : g ≠ 9 := by omega
    let k := (218-g)/2
    have hkp : k ≤ p := by dsimp [k]; omega
    let off := p-k
    let shifted : Nat → Bool := fun i => f (off+i)
    have atLeft : off+k=p := by dsimp [off]; omega
    have atRight : off+(k+g)=q := by omega
    have hsblue (i : Nat) (hi : k < i) (hj : i < k+g) : shifted i = false :=
      hblue (off+i) (by omega) (by omega)
    have hsred : shifted k = true := by simpa only [shifted, atLeft] using hred
    have hsred' : shifted (k+g) = true := by simpa only [shifted, atRight] using hred'
    have hlocal : ∃ (b : Bool) (a d : Nat), 0 < d ∧ a+(if b then 2 else 14)*d < 110+k ∧
        ∀ t ≤ (if b then 2 else 14), shifted (a+t*d) = b := by
      by_cases he : g%2=0
      · exact even shifted g (by omega) (by omega) he hsred hsred' hsblue
      · exact odd shifted g hg hg' (by omega) hg9 hsred hsred' hsblue
    exact shifted_progression (c := f) (off := off) (n := 110+k) (by omega) hlocal
  by_contra missing
  have noBlue (a d : Nat) (hd : 0 < d) (hb : a+14*d < 218) :
      ¬∀ t ≤ 14, c (a+t*d) = false := fun hm => missing ⟨false, a, d, hd, hb, hm⟩
  obtain ⟨p, q, hp, hq, hqb, gap, hr, hr', hblue⟩ := central_pair noBlue
  by_cases orient : 217-p ≤ q
  · exact missing (close c p q hp hq orient gap hr hr' hblue)
  let reflected : Nat → Bool := fun i => c (217-i)
  have hleft : reflected (217-q) = true := by
    simpa only [reflected, show 217-(217-q)=q by omega] using hr'
  have hright : reflected (217-p) = true := by
    simpa only [reflected, show 217-(217-p)=p by omega] using hr
  have hmid (i : Nat) (hi : 217-q < i) (hj : i < 217-p) : reflected i = false :=
    hblue (217-i) (by omega) (by omega)
  obtain ⟨b, a, d, hd, halt, hmono⟩ := close reflected (217-q) (217-p)
    (by omega) (by omega) (by omega) (by omega) hleft hright hmid
  let k : Nat := if b then 2 else 14
  have hb : a+k*d<218 := halt
  apply missing
  refine ⟨b, 217-(a+k*d), d, hd, ?_, ?_⟩
  · change 217-(a+k*d)+k*d<218
    omega
  · intro t ht
    have ht' : t ≤ k := ht
    have he := hmono (k-t) (show k-t ≤ k by omega)
    unfold reflected at he
    have htd := Nat.mul_le_mul_right d ht'
    rw [Nat.sub_mul] at he
    have eq : 217-(a+(k*d-t*d))=217-(a+k*d)+t*d := by omega
    rwa [eq] at he

end OMA.R_Green14_W_3_15_R2_H2_R3
