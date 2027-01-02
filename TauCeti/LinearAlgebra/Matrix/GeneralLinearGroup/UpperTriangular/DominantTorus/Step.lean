/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.WithZero
public import Mathlib.Order.Cover
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Data.Fin.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Notation.Indicator
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Step cocharacters and adjacent-gap peeling for dominant diagonal tori

For an index `j : m`, the **step cocharacter** `TauCeti.stepTorus u j : m → G` has entry `u` at
`a < j` and `1` elsewhere. Over a ring `R` with a valuation `v : Valuation R Γ₀`, `stepTorus u j`
belongs to `TauCeti.dominantTorus m v` whenever `v u ≤ 1` (`Valuation.stepTorus_mem_dominantTorus`),
and over a field `K` its `v.valuationSubring.valuation` is monotone
(`Valuation.monotone_valuationSubring_valuation_stepTorus`). On `Fin n`, `stepTorus u j` is constant
on the two blocks of `TauCeti.twoBlockPartition n j`
(`TauCeti.stepTorus_eq_comp_twoBlockPartition`). For an antitone `b : Fin (n + 1) → ℤ`, the tuple
`u ^ b k` is a product of natural powers of step cocharacters and a constant tuple
(`TauCeti.prod_stepTorus_pow_toNat_apply_mul_zpow_last`).

On a linear order `m`, the adjacent-pair ratios of `stepTorus u j` are dual to the simple roots:
for `a ⋖ b`, `stepTorus u j b / stepTorus u j a` is `u⁻¹` when `b = j` and `1` otherwise
(`TauCeti.stepTorus_div_of_covBy`). Dividing `t ∈ dominantTorus m v` by `stepTorus u j` along
`i ⋖ j` preserves dominance whenever `v (t i) ≤ v u * v (t j)`
(`Valuation.div_stepTorus_mem_dominantTorus`). Over a `ℤᵐ⁰`-valued valuation with uniformizer `ϖ`,
every `t ∈ dominantTorus m v` factors across `i ⋖ j` as `t = t' * stepTorus ϖ j ^ k` with
`t' ∈ dominantTorus m v` and `v (t' i) = v (t' j)`
(`Valuation.exists_eq_mul_stepTorus_pow_of_covBy`).

On a finite partially ordered index type, the dominant tuples generate `m → Rˣ` as a group
(`Valuation.closure_dominantTorus_eq_top`): for `v u ≤ 1`, `Pi.mulSingle i u` is the indicator of
`Set.Iic i` with value `u` divided by `stepTorus u i`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
  Anthropic PBC), `src/Lib/LocalGL/Iwahori/SortedExponents.lean` (`New.stepTorus`,
  `New.stepTorus_mem_dominantTorus`, `New.div_stepTorus_mem_dominantTorus`, and the adjacent-gap
  peeling step of `New.IsExponent.swap_compactMean_apply_diagGL_of_apply_eq_zero`), generalized to
  arbitrary preorders, linear orders, rings, and valuations.
-/

public section

namespace TauCeti

section Basic

variable {m G : Type*} [Preorder m]

/-- The step torus tuple with entry `u` at all indices strictly below `j` and `1` elsewhere. -/
noncomputable def stepTorus [One G] (u : G) (j : m) : m → G :=
  (Set.Iio j).mulIndicator (Function.const m u)

/-- Evaluating `stepTorus u j` at `a` yields `u` if `a < j` and `1` otherwise. -/
theorem stepTorus_apply [One G] (u : G) (j a : m) [Decidable (a < j)] :
    stepTorus u j a = if a < j then u else 1 := by
  split_ifs with h
  · exact Set.mulIndicator_of_mem h (Function.const m u)
  · exact Set.mulIndicator_of_notMem h (Function.const m u)

/-- Evaluating `stepTorus u j` at an index `a < j` gives `u`. -/
@[simp]
theorem stepTorus_of_lt [One G] (u : G) {j a : m} (h : a < j) :
    stepTorus u j a = u :=
  Set.mulIndicator_of_mem h (Function.const m u)

/-- Evaluating `stepTorus u j` at an index `¬ a < j` gives `1`. -/
@[simp]
theorem stepTorus_of_not_lt [One G] (u : G) {j a : m} (h : ¬ a < j) :
    stepTorus u j a = 1 :=
  Set.mulIndicator_of_notMem h (Function.const m u)

/-- The step torus tuple for `1` is the constant `1` tuple. -/
@[simp]
theorem stepTorus_one [One G] (j : m) : stepTorus (1 : G) j = 1 := by
  ext a
  by_cases h : a < j <;> simp [h]

/-- The step torus tuple is multiplicative in its entry `u`. -/
theorem stepTorus_mul [MulOneClass G] (u v : G) (j : m) :
    stepTorus (u * v) j = stepTorus u j * stepTorus v j := by
  ext a
  by_cases h : a < j <;> simp [h]

/-- Inverting the entry `u` inverts the step torus tuple pointwise. -/
theorem stepTorus_inv [InvOneClass G] (u : G) (j : m) :
    stepTorus u⁻¹ j = (stepTorus u j)⁻¹ := by
  ext a
  by_cases h : a < j <;> simp [h]

/-- Raising a step torus tuple to a natural power raises its entry `u` to that power. -/
theorem stepTorus_pow [Monoid G] (u : G) (j : m) (k : ℕ) :
    stepTorus (u ^ k) j = stepTorus u j ^ k := by
  ext a
  by_cases h : a < j <;> simp [h]

end Basic

/-- On `Fin n`, the step torus tuple is constant on the two blocks `{k < j}` and `{j ≤ k}`. -/
theorem stepTorus_eq_comp_twoBlockPartition {n : ℕ} {G : Type*} [One G] (u : G) (j : Fin n) :
    stepTorus u j = ![u, 1] ∘ twoBlockPartition n j := by
  ext k
  rw [Function.comp_apply, twoBlockPartition_apply]
  by_cases h : k < j
  · simp [h]
  · simp [h]

/-- **Antitone cocharacters are products of step cocharacters and a constant.** For an antitone
`b : Fin (n + 1) → ℤ`, the tuple `u ^ b k` is the product of the powers of `stepTorus u (j + 1)`
with exponents `b j - b (j + 1)` and the constant tuple `u ^ b n`. -/
theorem prod_stepTorus_pow_toNat_apply_mul_zpow_last {n : ℕ} {G : Type*} [CommGroup G] (u : G)
    {b : Fin (n + 1) → ℤ} (hb : Antitone b) (k : Fin (n + 1)) :
    (∏ j : Fin n, stepTorus u j.succ ^ (b j.castSucc - b j.succ).toNat) k * u ^ b (Fin.last n) =
      u ^ b k := by
  -- The differences of consecutive values of `b` from `k` onwards add up to `b k - b n`.
  have hsum : ∑ j : Fin n, (if k ≤ j.castSucc then b j.castSucc - b j.succ else 0) =
      b k - b (Fin.last n) := by
    have h := Fin.sum_univ_castSucc_sub_succ fun i ↦ b (max k i)
    rw [max_eq_left (Fin.zero_le k), max_eq_right (Fin.le_last k)] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [max_eq_right hj, max_eq_right (hj.trans (Fin.castSucc_le_succ j))]
    · rw [max_eq_left (not_le.1 hj).le, max_eq_left (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hj)),
        sub_self]
  simp only [Finset.prod_apply, Pi.pow_apply, stepTorus_apply, ← Fin.le_castSucc_iff]
  rw [← sub_add_cancel (b k) (b (Fin.last n)), zpow_add, ← hsum, ← Finset.prod_zpow_eq_zpow_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (hb (Fin.castSucc_le_succ j)))]
  · rw [one_pow, zpow_zero]

/-- The adjacent-pair ratios of `stepTorus u j` are dual to the simple roots: for `a ⋖ b`,
`stepTorus u j b / stepTorus u j a` equals `u⁻¹` when `b = j` and `1` otherwise. -/
theorem stepTorus_div_of_covBy {m G : Type*} [LinearOrder m] [Group G] (u : G) (j : m)
    {a b : m} (hab : a ⋖ b) :
    stepTorus u j b / stepTorus u j a = if b = j then u⁻¹ else 1 := by
  rcases lt_trichotomy b j with hlt | rfl | hgt
  · simp [hlt.ne, hlt, hab.lt.trans hlt]
  · simp [hab.lt]
  · simp [hgt.ne', hgt.not_gt, (hab.le_of_lt hgt).not_gt]

end TauCeti

namespace Valuation

open TauCeti

section DominantTorus

variable {m R : Type*} [Ring R]

/-- For any valuation `v` and any unit `u` with `v u ≤ 1`, the step tuple `stepTorus u j` lies in
the dominant diagonal torus `dominantTorus m v`. -/
theorem stepTorus_mem_dominantTorus {Γ₀ : Type*} [Preorder m]
    [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation R Γ₀) {u : Rˣ} (hu : v (u : R) ≤ 1) (j : m) :
    stepTorus u j ∈ dominantTorus m v := by
  rw [mem_dominantTorus_iff]
  intro a b hab
  by_cases hb : b < j
  · simp [lt_of_le_of_lt hab hb, hb]
  · by_cases ha : a < j <;> simp [ha, hb, hu]

/-- For a valuation `v` on a field `K` and a unit `u` with `v u ≤ 1`, the valuation-subring
valuation of `stepTorus u j` is monotone. -/
theorem monotone_valuationSubring_valuation_stepTorus {K Γ₀ : Type*} [Field K] [Preorder m]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {u : Kˣ} (hu : v (u : K) ≤ 1)
    (j : m) :
    Monotone fun i ↦ v.valuationSubring.valuation ((stepTorus u j i : Kˣ) : K) :=
  (Valuation.monotone_iff_valuationSubring v (fun i ↦ ((stepTorus u j i : Kˣ) : K))).mp
    ((mem_dominantTorus_iff m v).mp (v.stepTorus_mem_dominantTorus hu j))

/-- Evaluating a valuation at an entry of `t / stepTorus u j` multiplies by `v u⁻¹` below `j` and
leaves entries at or above `j` unchanged. -/
theorem map_div_stepTorus_apply {Γ₀ : Type*} [Preorder m]
    [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation R Γ₀) (u : Rˣ) (j : m) (t : m → Rˣ) (x : m) [Decidable (x < j)] :
    v ((t / stepTorus u j) x : R) =
      if x < j then v (t x : R) * v ((u⁻¹ : Rˣ) : R) else v (t x : R) := by
  by_cases hx : x < j <;> simp [div_eq_mul_inv, hx, map_mul]

/-- Peeling a step cocharacter along an adjacent pair `i ⋖ j`: if `t ∈ dominantTorus m v` and
`v (t i) ≤ v u * v (t j)`, then `t / stepTorus u j` remains in `dominantTorus m v`. -/
theorem div_stepTorus_mem_dominantTorus {Γ₀ : Type*} [LinearOrder m]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) {i j : m} (hij : i ⋖ j)
    {u : Rˣ} {t : m → Rˣ} (ht : t ∈ dominantTorus m v) (h : v (t i : R) ≤ v (u : R) * v (t j : R)) :
    t / stepTorus u j ∈ dominantTorus m v := by
  rw [mem_dominantTorus_iff] at ht ⊢
  intro a b hab
  dsimp only
  rw [v.map_div_stepTorus_apply, v.map_div_stepTorus_apply]
  by_cases hb : b < j
  · simp only [hab.trans_lt hb, hb, ↓reduceIte]
    exact mul_le_mul_left (ht hab) (v ((u⁻¹ : Rˣ) : R))
  · by_cases ha : a < j
    · simp only [ha, hb, ↓reduceIte]
      have hle : v (t a : R) ≤ v (u : R) * v (t b : R) :=
        (ht (hij.le_of_lt ha)).trans (h.trans (mul_le_mul_right (ht (not_lt.mp hb)) (v (u : R))))
      calc v (t a : R) * v ((u⁻¹ : Rˣ) : R)
          ≤ v (u : R) * v (t b : R) * v ((u⁻¹ : Rˣ) : R) := mul_le_mul_left hle _
        _ = v (t b : R) := by
          rw [mul_comm (v (u : R)), mul_assoc, map_mul_eq_one v (Units.mul_inv _), mul_one]
    · simp only [ha, hb, ↓reduceIte]; exact ht hab

/-- Peeling a power of a step cocharacter along `i ⋖ j`: if `t ∈ dominantTorus m v` and
`v (t i) ≤ v u ^ k * v (t j)`, then `t / stepTorus u j ^ k` remains in `dominantTorus m v`. -/
theorem div_stepTorus_pow_mem_dominantTorus {Γ₀ : Type*} [LinearOrder m]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) {i j : m} (hij : i ⋖ j)
    {u : Rˣ} {t : m → Rˣ} (k : ℕ) (ht : t ∈ dominantTorus m v)
    (h : v (t i : R) ≤ v (u : R) ^ k * v (t j : R)) :
    t / stepTorus u j ^ k ∈ dominantTorus m v := by
  rw [← stepTorus_pow]
  exact v.div_stepTorus_mem_dominantTorus hij ht (by simpa [Units.val_pow_eq_pow_val] using h)

/-- When `i < j` and `v (t i) = v u ^ k * v (t j)`, dividing `t` by `stepTorus u j ^ k` equalizes
the valuations at `i` and `j`. -/
theorem map_div_stepTorus_pow_apply_eq_of_lt {Γ₀ : Type*} [Preorder m]
    [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation R Γ₀) {i j : m} (hij : i < j)
    {u : Rˣ} {t : m → Rˣ} (k : ℕ) (h : v (t i : R) = v (u : R) ^ k * v (t j : R)) :
    v ((t / stepTorus u j ^ k) i : R) = v ((t / stepTorus u j ^ k) j : R) := by
  classical
  rw [← stepTorus_pow, v.map_div_stepTorus_apply, v.map_div_stepTorus_apply]
  simp only [hij, lt_irrefl, ↓reduceIte, h, ← map_pow, ← Units.val_pow_eq_pow_val]
  rw [mul_comm (v ((u ^ k : Rˣ) : R)), mul_assoc, map_mul_eq_one v (Units.mul_inv _), mul_one]

/-- Over a `ℤᵐ⁰`-valued valuation with uniformizer `ϖ` (`v ϖ = exp (-1)`), every element
`t ∈ dominantTorus m v` factors across an adjacent pair `i ⋖ j` as `t = t' * stepTorus ϖ j ^ k`
with `t' ∈ dominantTorus m v` and `v (t' i) = v (t' j)`. -/
theorem exists_eq_mul_stepTorus_pow_of_covBy [LinearOrder m]
    (v : Valuation R (WithZero (Multiplicative ℤ))) {i j : m} (hij : i ⋖ j) {ϖ : Rˣ}
    (hϖ : v (ϖ : R) = WithZero.exp (-1)) {t : m → Rˣ} (ht : t ∈ dominantTorus m v) :
    ∃ (t' : m → Rˣ) (k : ℕ),
      t' ∈ dominantTorus m v ∧ t = t' * stepTorus ϖ j ^ k ∧ v (t' i : R) = v (t' j : R) := by
  set a : ℤ := WithZero.log (v (t i : R))
  set b : ℤ := WithZero.log (v (t j : R))
  have ha : WithZero.exp a = v (t i : R) := WithZero.exp_log ((t i).isUnit.map v).ne_zero
  have hb : WithZero.exp b = v (t j : R) := WithZero.exp_log ((t j).isUnit.map v).ne_zero
  have hab : a ≤ b :=
    WithZero.exp_le_exp.mp (by rw [ha, hb]; exact (mem_dominantTorus_iff m v).mp ht hij.le)
  have heq : v (t i : R) = v (ϖ : R) ^ (b - a).toNat * v (t j : R) := by
    rw [← ha, ← hb, hϖ, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    exact congrArg WithZero.exp (by simp only [nsmul_eq_mul]; omega)
  exact ⟨t / stepTorus ϖ j ^ (b - a).toNat, (b - a).toNat,
    v.div_stepTorus_pow_mem_dominantTorus hij _ ht heq.le, (div_mul_cancel _ _).symm,
    v.map_div_stepTorus_pow_apply_eq_of_lt hij.lt _ heq⟩

end DominantTorus

section Closure

variable {m R Γ₀ : Type*} [Finite m] [PartialOrder m] [Ring R]
  [LinearOrderedCommMonoidWithZero Γ₀]

/-- For any valuation `v` and any finite partially ordered index type `m`, the dominant tuples
generate the whole diagonal torus `m → Rˣ` as a group. -/
theorem closure_dominantTorus_eq_top (v : Valuation R Γ₀) :
    Subgroup.closure (dominantTorus m v : Set (m → Rˣ)) = ⊤ := by
  classical
  -- For `v u ≤ 1`, `Pi.mulSingle i u` is the dominant indicator of `Set.Iic i` with value `u`
  -- divided by the dominant step tuple `stepTorus u i`.
  have hsingle (i : m) {u : Rˣ} (hu : v (u : R) ≤ 1) :
      Pi.mulSingle i u ∈ Subgroup.closure (dominantTorus m v : Set (m → Rˣ)) := by
    have hIic : (Set.Iic i).mulIndicator (Function.const m u) ∈ dominantTorus m v :=
      (mem_dominantTorus_iff m v).2 fun j j' hjj' ↦ by
        by_cases hj' : j' ≤ i
        · simp [hj', hjj'.trans hj']
        · by_cases hj : j ≤ i <;> simp [hj, hj', hu]
    have heq : Pi.mulSingle i u =
        (Set.Iic i).mulIndicator (Function.const m u) * (stepTorus u i)⁻¹ := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp
      · by_cases hj : j ≤ i
        · simp [hji, hj, lt_of_le_of_ne hj hji]
        · simp [hji, hj, stepTorus_of_not_lt u fun h : j < i ↦ hj h.le]
    rw [heq]
    exact mul_mem (Subgroup.subset_closure hIic)
      (inv_mem (Subgroup.subset_closure (v.stepTorus_mem_dominantTorus hu i)))
  refine (Subgroup.eq_top_iff' _).2 fun t ↦ Subgroup.pi_mem_of_mulSingle_mem t fun i ↦ ?_
  rcases le_total (v (t i : R)) 1 with h | h
  · exact hsingle i h
  · -- Otherwise `(t i)⁻¹` has valuation at most `1`.
    have hinv : v (((t i)⁻¹ : Rˣ) : R) ≤ 1 :=
      (le_mul_of_one_le_left' h).trans (map_mul_eq_one v (Units.mul_inv _)).le
    simpa [Pi.mulSingle_inv] using inv_mem (hsingle i hinv)

end Closure

end Valuation
