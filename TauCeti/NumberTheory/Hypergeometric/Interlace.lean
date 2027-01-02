/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.Dictionary
public import TauCeti.NumberTheory.Hypergeometric.Zigzag

/-!
# Interlacing of hypergeometric parameter pairs

This file proves HypergeometricMotives §1.10.  For two multisets `α`, `β` of classes in `ℚ/ℤ`
with representatives in `(0, 1]`, `InterlaceMultisets α β` says that the counting function
`Z(x) = #{a ∈ α : rep a ≤ x} - #{b ∈ β : rep b ≤ x}` takes only the values `{0, 1}` or only
the values `{0, -1}`.  For a parameter pair this is equivalent to the sorted walk's heights
taking only two adjacent values, and to the colours of the sorted representatives alternating.

The predicate is invariant under shifts, negation and swap; for a cyclotomic datum it is
invariant under scaling by a unit (the datum is fixed).

## Main results

* `TauCeti.Hypergeometric.InterlaceMultisets`
* `TauCeti.Hypergeometric.Parameters.Interlace`
* `TauCeti.Hypergeometric.Parameters.interlace_iff_heights`
* `TauCeti.Hypergeometric.Parameters.interlace_vadd_iff`,
  `interlace_neg_iff`, `interlace_swap_iff`
* `TauCeti.Hypergeometric.CyclotomicData.interlace`,
  `interlace_scale_iff`

## References

* D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives*, Notices Amer. Math. Soc. 69
  (2022), §1–2.
* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function `ₙFₙ₋₁`*, Invent. Math.
  95 (1989).
-/

public section

open scoped BigOperators

namespace TauCeti.Hypergeometric

/-- The counting function `Z` of two bare multisets of classes in `ℚ/ℤ`, evaluated on the
representatives in `(0, 1]`. -/
noncomputable def interlaceZ (α β : Multiset (AddCircle (1 : ℚ))) (x : ℚ) : ℤ :=
  ((α.filter fun a ↦ rep a ≤ x).card : ℤ) - ((β.filter fun b ↦ rep b ≤ x).card : ℤ)

/-- **1.10, interlacing of two multisets of classes.**  In the increasing list of all
representatives the colours alternate, equivalently the counting function `Z` takes only the
values `{0, 1}` or only the values `{0, -1}`. -/
noncomputable def InterlaceMultisets (α β : Multiset (AddCircle (1 : ℚ))) : Prop :=
  (∀ x : ℚ, interlaceZ α β x ∈ ({0, 1} : Set ℤ)) ∨
    (∀ x : ℚ, interlaceZ α β x ∈ ({0, -1} : Set ℤ))

theorem interlaceZ_swap (α β : Multiset (AddCircle (1 : ℚ))) (x : ℚ) :
    interlaceZ β α x = -interlaceZ α β x := by
  unfold interlaceZ
  ring

theorem interlaceMultisets_swap (α β : Multiset (AddCircle (1 : ℚ))) :
    InterlaceMultisets β α ↔ InterlaceMultisets α β := by
  unfold InterlaceMultisets
  constructor
  · rintro (h | h)
    · right
      intro x
      have hx := h x
      rw [interlaceZ_swap] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      omega
    · left
      intro x
      have hx := h x
      rw [interlaceZ_swap] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      omega
  · rintro (h | h)
    · right
      intro x
      have hx := h x
      rw [interlaceZ_swap]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      omega
    · left
      intro x
      have hx := h x
      rw [interlaceZ_swap]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      omega

namespace Parameters

/-- **1.10, interlacing of a parameter pair.** -/
noncomputable def Interlace (P : Parameters) : Prop := InterlaceMultisets P.α P.β

theorem interlace_iff_countingFunction (P : Parameters) :
    P.Interlace ↔
      (∀ x : ℚ, P.countingFunction x ∈ ({0, 1} : Set ℤ)) ∨
        (∀ x : ℚ, P.countingFunction x ∈ ({0, -1} : Set ℤ)) := by
  unfold Interlace InterlaceMultisets
  simp only [interlaceZ, P.countingFunction_def]

/-- The heights of the zigzag walk take only the values `{0, 1}` or only `{0, -1}`. -/
def InterlaceHeights (P : Parameters) : Prop :=
  (∀ i : ℕ, P.height i ∈ ({0, 1} : Set ℤ)) ∨
    (∀ i : ℕ, P.height i ∈ ({0, -1} : Set ℤ))

/-- **Interlacing via heights.**  The two-valued counting-function condition is equivalent to
the zigzag walk staying in `{0, 1}` or in `{0, -1}`. -/
private theorem mem_sortedReps_alpha_or_beta (P : Parameters) {i : ℕ}
    (hi : i < P.sortedReps.length) :
    (P.sortedReps[i] : AddCircle (1 : ℚ)) ∈ P.α ∨
      (P.sortedReps[i] : AddCircle (1 : ℚ)) ∈ P.β := by
  obtain ⟨a, ha, hrep⟩ := P.mem_sortedReps.mp (List.getElem_mem hi)
  have hcoe : a = (P.sortedReps[i] : AddCircle (1 : ℚ)) := by
    rw [← coe_rep a, hrep]
  rcases Multiset.mem_add.mp ha with hα | hβ
  · left
    rwa [hcoe] at hα
  · right
    rwa [hcoe] at hβ

private theorem heights_mem_of_countingFunction (P : Parameters) (c : ℤ)
    (hc : c = 1 ∨ c = -1)
    (hZ : ∀ x : ℚ, P.countingFunction x ∈ ({0, c} : Set ℤ)) :
    ∀ i : ℕ, P.height i ∈ ({0, c} : Set ℤ) := by
  have hmain : ∀ i ≤ 2 * P.degree, P.height i ∈ ({0, c} : Set ℤ) := by
    intro i hi
    induction i with
    | zero => simp [P.height_zero]
    | succ i ih =>
      have hi' : i < 2 * P.degree := by omega
      have hlen : i < P.sortedReps.length := by
        rw [P.length_sortedReps]
        exact hi'
      have hstep := P.height_succ hlen
      have hih := ih (by omega)
      have hZmem := hZ (P.sortedReps[i])
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hih hZmem
      rcases mem_sortedReps_alpha_or_beta P hlen with hα | hβ
      · have hle := P.height_succ_le_countingFunction hlen hα
        rw [hstep, P.step_of_mem hα] at hle ⊢
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hle ⊢
        rcases hc with rfl | rfl <;> omega
      · have hge := P.countingFunction_le_height_succ hlen hβ
        have hnot : (P.sortedReps[i] : AddCircle (1 : ℚ)) ∉ P.α :=
          Multiset.disjoint_right.1 P.disjoint hβ
        rw [hstep, P.step_of_notMem hnot] at hge ⊢
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hge ⊢
        rcases hc with rfl | rfl <;> omega
  intro i
  by_cases hi : i ≤ 2 * P.degree
  · exact hmain i hi
  · have h0 := P.height_of_two_mul_degree_le (le_of_lt (Nat.lt_of_not_ge hi))
    rw [h0]
    simp

theorem interlace_iff_heights (P : Parameters) :
    P.Interlace ↔ P.InterlaceHeights := by
  rw [interlace_iff_countingFunction]
  constructor
  · rintro (hZ | hZ)
    · exact Or.inl (heights_mem_of_countingFunction P 1 (Or.inl rfl) (by simpa using hZ))
    · exact Or.inr (heights_mem_of_countingFunction P (-1) (Or.inr rfl) (by simpa using hZ))
  · rintro (hH | hH)
    · left
      intro x
      rw [← P.height_card_filter_rep_le x]
      exact hH _
    · right
      intro x
      rw [← P.height_card_filter_rep_le x]
      exact hH _

def Alternating (P : Parameters) : Prop :=
  ∀ i : ℕ, ∀ hi : i + 1 < P.sortedReps.length,
    P.step (P.sortedReps[i]'(Nat.lt_of_succ_lt hi)) =
      - P.step (P.sortedReps[i + 1]'hi)

private theorem height_add_two_of_alternating (P : Parameters) (hA : Alternating P)
    {i : ℕ} (hi : i + 2 ≤ P.sortedReps.length) :
    P.height (i + 2) = P.height i := by
  have hi2 : i + 1 < P.sortedReps.length := by omega
  have hi1 : i < P.sortedReps.length := by omega
  have halt := hA i hi2
  rw [P.height_succ hi2, P.height_succ hi1, halt]
  ring

private theorem height_even_of_alternating (P : Parameters) (hA : Alternating P) :
    ∀ k : ℕ, 2 * k ≤ 2 * P.degree → P.height (2 * k) = 0 := by
  intro k hk
  induction k with
  | zero => simp [P.height_zero]
  | succ k ih =>
    have hk' : 2 * k ≤ 2 * P.degree := by omega
    have h := height_add_two_of_alternating P hA (i := 2 * k)
      (by rw [P.length_sortedReps]; omega)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, h, ih hk']

private theorem height_odd_of_alternating (P : Parameters) (hA : Alternating P) :
    ∀ k : ℕ, ∀ hk : 2 * k + 1 ≤ 2 * P.degree,
      P.height (2 * k + 1) =
        P.step (P.sortedReps[0]'(by rw [P.length_sortedReps]; omega)) := by
  intro k hk
  induction k with
  | zero =>
    have hlen0 : 0 < P.sortedReps.length := by
      rw [P.length_sortedReps]
      omega
    have h := P.height_succ (i := 0) hlen0
    simp only [P.height_zero, zero_add] at h
    simpa using h
  | succ k ih =>
    have hk' : 2 * k + 1 ≤ 2 * P.degree := by omega
    have h := height_add_two_of_alternating P hA (i := 2 * k + 1)
      (by rw [P.length_sortedReps]; omega)
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring,
      show 2 * k + 3 = (2 * k + 1) + 2 by ring, h, ih hk']

theorem interlaceHeights_of_alternating (P : Parameters) (hA : Alternating P) :
    P.InterlaceHeights := by
  rcases Nat.eq_zero_or_pos P.degree with hd0 | hd
  · left
    intro i
    have h0 := P.height_of_two_mul_degree_le (i := i) (by omega)
    rw [h0]
    simp
  · let s : ℤ := P.step (P.sortedReps[0]'(by rw [P.length_sortedReps]; omega))
    have hs : s = 1 ∨ s = -1 := P.step_eq_one_or_eq_neg_one _
    have hmain : ∀ i, P.height i = 0 ∨ P.height i = s := by
      intro i
      by_cases hi : i ≤ 2 * P.degree
      · rcases Nat.even_or_odd i with hEven | hOdd
        · rcases hEven with ⟨k, hk⟩
          have hik : i = 2 * k := by rw [hk, two_mul]
          rw [hik, height_even_of_alternating P hA k (by omega)]
          exact Or.inl rfl
        · rcases hOdd with ⟨k, hk⟩
          rw [hk, height_odd_of_alternating P hA k (by omega)]
          exact Or.inr rfl
      · have h0 := P.height_of_two_mul_degree_le (i := i) (le_of_lt (Nat.lt_of_not_ge hi))
        rw [h0]
        exact Or.inl rfl
    rcases hs with hs | hs
    · left
      intro i
      rcases hmain i with h | h
      · rw [h]; simp
      · rw [h, hs]; simp
    · right
      intro i
      rcases hmain i with h | h
      · rw [h]; simp
      · rw [h, hs]; simp

theorem interlace_iff_alternating (P : Parameters) :
    P.Interlace ↔ Alternating P := by
  rw [interlace_iff_heights]
  constructor
  · intro hH i hi
    have hlen1 : i < P.sortedReps.length := Nat.lt_of_succ_lt hi
    have hstep0 := P.height_succ hlen1
    have hstep1 := P.height_succ hi
    have hs0 := P.step_eq_one_or_eq_neg_one (P.sortedReps[i]'hlen1)
    have hs1 := P.step_eq_one_or_eq_neg_one (P.sortedReps[i + 1]'hi)
    rcases hH with hH | hH
    · have h0 := hH i
      have h1 := hH (i + 1)
      have h2 := hH (i + 2)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2
      rw [hstep0] at h1
      rw [hstep1] at h2
      rcases hs0 with hs0 | hs0 <;> rcases hs1 with hs1 | hs1 <;>
        rw [hs0] at hstep0 h1 <;> rw [hs1] at hstep1 h2 <;> omega
    · have h0 := hH i
      have h1 := hH (i + 1)
      have h2 := hH (i + 2)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2
      rw [hstep0] at h1
      rw [hstep1] at h2
      rcases hs0 with hs0 | hs0 <;> rcases hs1 with hs1 | hs1 <;>
        rw [hs0] at hstep0 h1 <;> rw [hs1] at hstep1 h2 <;> omega
  · exact interlaceHeights_of_alternating P

theorem interlace_swap_iff (P : Parameters) : P.swap.Interlace ↔ P.Interlace := by
  unfold Interlace
  rw [P.swap_α, P.swap_β]
  exact (interlaceMultisets_swap P.β P.α).symm

private theorem countingFunction_eq_zero_of_not_mem_Ioc (P : Parameters) {x : ℚ}
    (hx : ¬(0 < x ∧ x ≤ 1)) : P.countingFunction x = 0 := by
  have hx' : x ≤ 0 ∨ 1 < x := by
    by_cases h : x ≤ 0
    · exact Or.inl h
    · right
      have h0 : 0 < x := lt_of_not_ge h
      by_contra h1
      exact hx ⟨h0, le_of_not_gt h1⟩
  rcases hx' with hx' | hx'
  · exact P.countingFunction_of_nonpos hx'
  · exact P.countingFunction_of_one_le (le_of_lt hx')

private theorem countingFunction_vadd_eq_of_mem_Ioc (P : Parameters)
    (μ : AddCircle (1 : ℚ)) {x : ℚ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (μ +ᵥ P).countingFunction x =
      P.countingFunction (rep ((x : AddCircle (1 : ℚ)) - μ)) -
        P.countingFunction (1 - rep μ) := by
  have h := P.countingFunction_vadd_rep_add μ ((x : AddCircle (1 : ℚ)) - μ)
  have hx : rep (x : AddCircle (1 : ℚ)) = x := rep_coe_of_mem ⟨hx0, hx1⟩
  have hμ : μ + ((x : AddCircle (1 : ℚ)) - μ) = (x : AddCircle (1 : ℚ)) := by
    rw [add_sub_cancel]
  rw [hμ, hx] at h
  exact h

private theorem interlace_vadd_of (P : Parameters) (μ : AddCircle (1 : ℚ))
    (hP : P.Interlace) : (μ +ᵥ P).Interlace := by
  rw [interlace_iff_countingFunction] at hP ⊢
  have hout : ∀ x : ℚ, ¬(0 < x ∧ x ≤ 1) → (μ +ᵥ P).countingFunction x = 0 :=
    fun x hx ↦ countingFunction_eq_zero_of_not_mem_Ioc (μ +ᵥ P) hx
  rcases hP with hS | hS
  · have hc := hS (1 - rep μ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with hc0 | hc1
    · left
      intro x
      by_cases hx : 0 < x ∧ x ≤ 1
      · rw [countingFunction_vadd_eq_of_mem_Ioc P μ hx.1 hx.2, hc0, sub_zero]
        exact hS _
      · rw [hout x hx]
        simp
    · right
      intro x
      by_cases hx : 0 < x ∧ x ≤ 1
      · rw [countingFunction_vadd_eq_of_mem_Ioc P μ hx.1 hx.2, hc1]
        have h := hS (rep ((x : AddCircle (1 : ℚ)) - μ))
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
        omega
      · rw [hout x hx]
        simp
  · have hc := hS (1 - rep μ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with hc0 | hcneg
    · right
      intro x
      by_cases hx : 0 < x ∧ x ≤ 1
      · rw [countingFunction_vadd_eq_of_mem_Ioc P μ hx.1 hx.2, hc0, sub_zero]
        exact hS _
      · rw [hout x hx]
        simp
    · left
      intro x
      by_cases hx : 0 < x ∧ x ≤ 1
      · rw [countingFunction_vadd_eq_of_mem_Ioc P μ hx.1 hx.2, hcneg]
        have h := hS (rep ((x : AddCircle (1 : ℚ)) - μ))
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
        omega
      · rw [hout x hx]
        simp

theorem interlace_vadd_iff (P : Parameters) (μ : AddCircle (1 : ℚ)) :
    (μ +ᵥ P).Interlace ↔ P.Interlace := by
  constructor
  · intro h
    have hv : (-μ) +ᵥ (μ +ᵥ P) = P := by
      ext a
      · simp only [vadd_α, Multiset.map_map, Function.comp_def]
        congr 1
        ext b
        simp
      · simp only [vadd_β, Multiset.map_map, Function.comp_def]
        congr 1
        ext b
        simp
    have h' := interlace_vadd_of (μ +ᵥ P) (-μ) h
    rw [hv] at h'
    exact h'
  · exact interlace_vadd_of P μ

private theorem height_blockStart_zero_eq (P : Parameters) :
    P.height (P.blockStart 0) = P.β.count 0 - P.α.count 0 := by
  rw [P.height_blockStart, rep_zero, P.countingFunction_of_one_le le_rfl]
  ring

private theorem countingFunction_neg_eq_of_mem_Ioc (P : Parameters) {x : ℚ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (-P).countingFunction x =
      (P.β.count 0 - P.α.count 0) -
        P.height (P.blockStart (-(x : AddCircle (1 : ℚ)))) := by
  set a : AddCircle (1 : ℚ) := -((x : AddCircle (1 : ℚ)))
  have hform := P.countingFunction_neg_rep_neg a
  have hrep : rep (-a) = x := by
    have hx' : rep (x : AddCircle (1 : ℚ)) = x := rep_coe_of_mem ⟨hx0, hx1⟩
    have hneg : -a = (x : AddCircle (1 : ℚ)) := by simp [a]
    rw [hneg, hx']
  rw [hrep] at hform
  have hL := P.height_blockStart a
  rw [hform, hL]
  ring

private theorem interlace_neg_of_heights_one (P : Parameters)
    (hH : ∀ i : ℕ, P.height i ∈ ({0, 1} : Set ℤ)) : (-P).Interlace := by
  rw [interlace_iff_countingFunction]
  let k : ℤ := P.β.count 0 - P.α.count 0
  have hk : P.height (P.blockStart 0) = k := height_blockStart_zero_eq P
  have hout : ∀ x : ℚ, ¬(0 < x ∧ x ≤ 1) → (-P).countingFunction x = 0 :=
    fun x hx ↦ countingFunction_eq_zero_of_not_mem_Ioc (-P) hx
  have hkm : k ∈ ({0, 1} : Set ℤ) := by simpa [hk] using hH (P.blockStart 0)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hkm
  rcases hkm with hk0 | hk1
  · have hk0' : (P.β.count 0 : ℤ) - (P.α.count 0 : ℤ) = 0 := by simpa [k] using hk0
    right
    intro x
    by_cases hx : 0 < x ∧ x ≤ 1
    · rw [countingFunction_neg_eq_of_mem_Ioc P hx.1 hx.2, hk0']
      have hL := hH (P.blockStart (-(x : AddCircle (1 : ℚ))))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL ⊢
      omega
    · rw [hout x hx]
      simp
  · have hk1' : (P.β.count 0 : ℤ) - (P.α.count 0 : ℤ) = 1 := by simpa [k] using hk1
    left
    intro x
    by_cases hx : 0 < x ∧ x ≤ 1
    · rw [countingFunction_neg_eq_of_mem_Ioc P hx.1 hx.2, hk1']
      have hL := hH (P.blockStart (-(x : AddCircle (1 : ℚ))))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL ⊢
      omega
    · rw [hout x hx]
      simp

private theorem interlace_neg_of_heights_neg (P : Parameters)
    (hH : ∀ i : ℕ, P.height i ∈ ({0, -1} : Set ℤ)) : (-P).Interlace := by
  rw [interlace_iff_countingFunction]
  let k : ℤ := P.β.count 0 - P.α.count 0
  have hk : P.height (P.blockStart 0) = k := height_blockStart_zero_eq P
  have hout : ∀ x : ℚ, ¬(0 < x ∧ x ≤ 1) → (-P).countingFunction x = 0 :=
    fun x hx ↦ countingFunction_eq_zero_of_not_mem_Ioc (-P) hx
  have hkm : k ∈ ({0, -1} : Set ℤ) := by simpa [hk] using hH (P.blockStart 0)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hkm
  rcases hkm with hk0 | hkneg
  · have hk0' : (P.β.count 0 : ℤ) - (P.α.count 0 : ℤ) = 0 := by simpa [k] using hk0
    left
    intro x
    by_cases hx : 0 < x ∧ x ≤ 1
    · rw [countingFunction_neg_eq_of_mem_Ioc P hx.1 hx.2, hk0']
      have hL := hH (P.blockStart (-(x : AddCircle (1 : ℚ))))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL ⊢
      omega
    · rw [hout x hx]
      simp
  · have hkneg' : (P.β.count 0 : ℤ) - (P.α.count 0 : ℤ) = -1 := by simpa [k] using hkneg
    right
    intro x
    by_cases hx : 0 < x ∧ x ≤ 1
    · rw [countingFunction_neg_eq_of_mem_Ioc P hx.1 hx.2, hkneg']
      have hL := hH (P.blockStart (-(x : AddCircle (1 : ℚ))))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL ⊢
      omega
    · rw [hout x hx]
      simp

private theorem interlace_neg_of (P : Parameters) (hP : P.Interlace) :
    (-P).Interlace := by
  have hH := (P.interlace_iff_heights).1 hP
  rcases hH with hH | hH
  · exact interlace_neg_of_heights_one P hH
  · exact interlace_neg_of_heights_neg P hH

theorem interlace_neg_iff (P : Parameters) : (-P).Interlace ↔ P.Interlace := by
  constructor
  · intro h
    have hv : -(-P) = P := by simp
    have h' := interlace_neg_of (-P) h
    rwa [hv] at h'
  · exact interlace_neg_of P

end Parameters

namespace CyclotomicData

variable (D : CyclotomicData)

/-- **1.10, interlacing of a cyclotomic datum.** -/
noncomputable def Interlace : Prop := D.toParameters.Interlace

theorem interlace_iff_toParameters : D.Interlace ↔ D.toParameters.Interlace := Iff.rfl

/-- Scaling by a unit fixes a cyclotomic datum, so it preserves interlacing. -/
theorem interlace_scale_iff {u : ℤ} (hu : IsCoprime u D.toParameters.denominator) :
    (D.toParameters.scale hu).Interlace ↔ D.Interlace := by
  rw [D.isGaloisStable_toParameters.scale_eq hu]
  change D.toParameters.Interlace ↔ D.toParameters.Interlace
  exact Iff.rfl

/-- Swapping the colours preserves interlacing. -/
theorem interlace_swap_iff : D.swap.Interlace ↔ D.Interlace := by
  rw [Interlace, Interlace, toParameters_swap]
  exact Parameters.interlace_swap_iff D.toParameters

end CyclotomicData

end TauCeti.Hypergeometric
