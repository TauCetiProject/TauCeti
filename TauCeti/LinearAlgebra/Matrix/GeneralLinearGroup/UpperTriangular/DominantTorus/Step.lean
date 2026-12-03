/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.WithZero
public import Mathlib.Order.Cover
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Basic

/-!
# Step cocharacters and adjacent-gap peeling for dominant diagonal tori

For an index `j : m`, the **step cocharacter** `TauCeti.stepTorus u j : m → G` has entry `u` at
`a < j` and `1` elsewhere. Over a ring `R` with a valuation `v : Valuation R Γ₀`, `stepTorus u j`
belongs to `TauCeti.dominantTorus m v` whenever `v u ≤ 1` (`TauCeti.stepTorus_mem_dominantTorus`).

On a linear order `m`, the adjacent-pair ratios of `stepTorus u j` are dual to the simple roots:
for `a ⋖ b`, `stepTorus u j b / stepTorus u j a` is `u⁻¹` when `b = j` and `1` otherwise
(`TauCeti.stepTorus_div_of_covBy`). Dividing `t ∈ dominantTorus m v` by `stepTorus u j` along
`i ⋖ j` preserves dominance whenever `v (t i) ≤ v u * v (t j)`
(`TauCeti.div_stepTorus_mem_dominantTorus`). Over a `ℤᵐ⁰`-valued valuation with uniformizer `ϖ`,
every `t ∈ dominantTorus m v` factors across `i ⋖ j` as `t = t' * stepTorus ϖ j ^ k` with
`t' ∈ dominantTorus m v` and `v (t' i) = v (t' j)` (`TauCeti.exists_eq_mul_stepTorus_pow_of_covBy`).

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

variable {m G : Type*} [LT m] [DecidableRel ((· < ·) : m → m → Prop)]

/-- The step torus tuple with entry `u` at all indices strictly below `j` and `1` elsewhere. -/
def stepTorus [One G] (u : G) (j : m) : m → G := fun a ↦ if a < j then u else 1

@[simp]
theorem stepTorus_apply_of_lt [One G] (u : G) {a j : m} (h : a < j) : stepTorus u j a = u := by
  simp [stepTorus, h]

@[simp]
theorem stepTorus_apply_of_not_lt [One G] (u : G) {a j : m} (h : ¬ a < j) :
    stepTorus u j a = 1 := by simp [stepTorus, h]

@[simp]
theorem stepTorus_one [One G] (j : m) : stepTorus (1 : G) j = 1 := by ext a; simp [stepTorus]

theorem stepTorus_mul [MulOneClass G] (u w : G) (j : m) :
    stepTorus (u * w) j = stepTorus u j * stepTorus w j := by
  ext a; by_cases h : a < j <;> simp [stepTorus, h]

theorem stepTorus_pow [Monoid G] (u : G) (j : m) (k : ℕ) :
    stepTorus (u ^ k) j = stepTorus u j ^ k := by
  ext a; by_cases h : a < j <;> simp [stepTorus, h]

theorem stepTorus_inv [Group G] (u : G) (j : m) : stepTorus u⁻¹ j = (stepTorus u j)⁻¹ := by
  ext a; by_cases h : a < j <;> simp [stepTorus, h]

end Basic

/-- The adjacent-pair ratios of `stepTorus u j` are dual to the simple roots: for `a ⋖ b`,
`stepTorus u j b / stepTorus u j a` equals `u⁻¹` when `b = j` and `1` otherwise. -/
theorem stepTorus_div_of_covBy {m G : Type*} [LinearOrder m] [Group G] (u : G) (j : m)
    {a b : m} (hab : a ⋖ b) :
    stepTorus u j b / stepTorus u j a = if b = j then u⁻¹ else 1 := by
  rcases lt_trichotomy b j with hlt | rfl | hgt
  · simp [hlt.ne, hlt, hab.lt.trans hlt]
  · simp [hab.lt]
  · simp [hgt.ne', hgt.not_gt, (hab.le_of_lt hgt).not_gt]

/-- For any valuation `v` and unit `u : Rˣ`, `v u * v u⁻¹ = 1`. -/
theorem valuation_unit_mul_valuation_inv {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) (u : Rˣ) :
    v (u : R) * v ((u⁻¹ : Rˣ) : R) = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

section DominantTorus

variable {m R : Type*} [Ring R]

/-- For any valuation `v` and any unit `u` with `v u ≤ 1`, the step tuple `stepTorus u j` lies in
the dominant diagonal torus `dominantTorus m v`. -/
theorem stepTorus_mem_dominantTorus {Γ₀ : Type*} [Preorder m]
    [DecidableRel ((· < ·) : m → m → Prop)] [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation R Γ₀) {u : Rˣ} (hu : v (u : R) ≤ 1) (j : m) :
    stepTorus u j ∈ dominantTorus m v := by
  rw [mem_dominantTorus_iff]
  intro a b hab
  by_cases hb : b < j
  · simp [lt_of_le_of_lt hab hb, hb]
  · by_cases ha : a < j <;> simp [ha, hb, hu]

/-- Evaluating a valuation at an entry of `t / stepTorus u j` multiplies by `v u⁻¹` below `j` and
leaves entries at or above `j` unchanged. -/
theorem valuation_div_stepTorus_apply {Γ₀ : Type*} [LT m]
    [DecidableRel ((· < ·) : m → m → Prop)] [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation R Γ₀) (u : Rˣ) (j : m) (t : m → Rˣ) (x : m) :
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
  rw [valuation_div_stepTorus_apply, valuation_div_stepTorus_apply]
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
          rw [mul_comm (v (u : R)), mul_assoc, valuation_unit_mul_valuation_inv, mul_one]
    · simp only [ha, hb, ↓reduceIte]; exact ht hab

/-- Peeling a power of a step cocharacter along `i ⋖ j`: if `t ∈ dominantTorus m v` and
`v (t i) ≤ v u ^ k * v (t j)`, then `t / stepTorus u j ^ k` remains in `dominantTorus m v`. -/
theorem div_stepTorus_pow_mem_dominantTorus {Γ₀ : Type*} [LinearOrder m]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) {i j : m} (hij : i ⋖ j)
    {u : Rˣ} {t : m → Rˣ} (k : ℕ) (ht : t ∈ dominantTorus m v)
    (h : v (t i : R) ≤ v (u : R) ^ k * v (t j : R)) :
    t / stepTorus u j ^ k ∈ dominantTorus m v := by
  rw [← stepTorus_pow]
  exact div_stepTorus_mem_dominantTorus v hij ht (by simpa [Units.val_pow_eq_pow_val] using h)

/-- When `i < j` and `v (t i) = v u ^ k * v (t j)`, dividing `t` by `stepTorus u j ^ k` equalizes
the valuations at `i` and `j`. -/
theorem valuation_div_stepTorus_pow_eq {Γ₀ : Type*} [Preorder m]
    [DecidableRel ((· < ·) : m → m → Prop)] [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation R Γ₀) {i j : m} (hij : i < j)
    {u : Rˣ} {t : m → Rˣ} (k : ℕ) (h : v (t i : R) = v (u : R) ^ k * v (t j : R)) :
    v ((t / stepTorus u j ^ k) i : R) = v ((t / stepTorus u j ^ k) j : R) := by
  rw [← stepTorus_pow, valuation_div_stepTorus_apply, valuation_div_stepTorus_apply]
  simp only [hij, lt_irrefl, ↓reduceIte, h, ← map_pow, ← Units.val_pow_eq_pow_val]
  rw [mul_comm (v ((u ^ k : Rˣ) : R)), mul_assoc, valuation_unit_mul_valuation_inv, mul_one]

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
    div_stepTorus_pow_mem_dominantTorus v hij _ ht heq.le, (div_mul_cancel _ _).symm,
    valuation_div_stepTorus_pow_eq v hij.lt _ heq⟩

end DominantTorus

end TauCeti
