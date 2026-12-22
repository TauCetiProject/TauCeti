/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Matrix and integer-lift transport of fixed vector expansions

A `TauCeti.FixedVectorExpansion F wave` records, for every component `i` of a vector-valued function
`F`, an exponent `exponent i` and coefficients `coeff i n` with
`F x i = ∑ n, coeff i n * wave (exponent i + n) x`, summed over all `n : ℤ`. Such expansions are the
cusp expansions `F_i(τ) = exp(2πi r_i τ/w) ∑ a_i(n) exp(2πi n τ/w)` of vector-valued modular forms.

Two transports of these expansions are used when comparing coefficients of vector-valued forms
after a change of basis or a change of exponent normalization:

* `FixedVectorExpansion.matrixTransport`: left multiplication of the coefficient matrix by a matrix
  `A` whose nonzero entries join components of equal exponent, an expansion of `A *ᵥ F x`;
* `FixedVectorExpansion.lift`: reindexing the components by `e : κ ≃ ι` and shifting the exponent of
  component `j` by an integer `q j`, which moves the coefficient index by `q j`.

The coefficient predicates (agreement on a set of degrees, integrality, natural-number or
nonnegative coefficients) transport through the first by `Matrix.eqOn_mul_apply` and
`Matrix.mul_apply_mem` with a subsemiring such as `(Int.castRingHom ℂ).rangeS`,
`(Nat.castRingHom ℂ).rangeS` or `Subsemiring.nonneg ℂ`, and through the second by
`FixedVectorExpansion.forall_apply_add_iff`.
-/

public section

open scoped BigOperators Matrix

namespace TauCeti

/-- An expansion of a vector-valued function `F` in a fixed family of functions `wave`: every
component `F x i` is the sum over `n : ℤ` of `coeff i n * wave (exponent i + n) x`. -/
structure FixedVectorExpansion {X ι : Type*} (F : X → ι → ℂ) (wave : ℂ → X → ℂ) where
  /-- The exponent of each component. -/
  exponent : ι → ℂ
  /-- The coefficient of each component at each integer index. -/
  coeff : ι → ℤ → ℂ
  /-- Each component of `F` is the sum of its expansion at every point. -/
  fullSum : ∀ x i, HasSum (fun n : ℤ ↦ coeff i n * wave (exponent i + (n : ℂ)) x) (F x i)

namespace FixedVectorExpansion

variable {X ι κ : Type*} {F : X → ι → ℂ} {wave : ℂ → X → ℂ}

/-- The expansion of `A *ᵥ F x` with exponents `beta` and coefficient matrix `A * Matrix.of
s.coeff` (rows the components, columns the integer indices), for a matrix `A` whose nonzero
entries `A j i` join components with `s.exponent i = beta j`. -/
def matrixTransport [Fintype ι] (s : FixedVectorExpansion F wave) (A : Matrix κ ι ℂ)
    (beta : κ → ℂ) (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j) :
    FixedVectorExpansion (fun x ↦ A *ᵥ F x) wave where
  exponent := beta
  coeff := A * Matrix.of s.coeff
  fullSum x j := by
    have hs := hasSum_sum (s := Finset.univ) fun i _ ↦ (s.fullSum x i).mul_left (A j i)
    have he : (fun n : ℤ ↦ (A * Matrix.of s.coeff) j n * wave (beta j + (n : ℂ)) x) =
        fun n : ℤ ↦ ∑ i, A j i * (s.coeff i n * wave (s.exponent i + (n : ℂ)) x) := by
      funext n
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hz : A j i = 0
      · simp [hz]
      · rw [Matrix.of_apply, hcompat j i hz, mul_assoc]
    rw [he]
    simpa only [Matrix.mulVec, dotProduct] using hs

/-- The exponents of the matrix transport are `beta`. -/
@[simp]
theorem matrixTransport_exponent [Fintype ι] (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ) (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j) :
    (s.matrixTransport A beta hcompat).exponent = beta :=
  (rfl)

/-- The coefficient matrix of the matrix transport is `A * Matrix.of s.coeff`. -/
theorem matrixTransport_coeff_eq_mul [Fintype ι] (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ) (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j) :
    (s.matrixTransport A beta hcompat).coeff = A * Matrix.of s.coeff :=
  (rfl)

/-- The coefficient of the matrix transport at `(j, n)` is `∑ i, A j i * s.coeff i n`. -/
@[simp]
theorem matrixTransport_coeff [Fintype ι] (s : FixedVectorExpansion F wave) (A : Matrix κ ι ℂ)
    (beta : κ → ℂ) (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j) (j : κ) (n : ℤ) :
    (s.matrixTransport A beta hcompat).coeff j n = ∑ i, A j i * s.coeff i n := by
  simp only [matrixTransport_coeff_eq_mul, Matrix.mul_apply, Matrix.of_apply]

/-- The coefficient at `(j, n)` is `c (e j) (n + q j)`. -/
def liftedCoefficients {α : Type*} (e : κ ≃ ι) (q : κ → ℤ) (c : ι → ℤ → α) : κ → ℤ → α :=
  fun j n ↦ c (e j) (n + q j)

/-- The lifted coefficient at `(j, n)` is `c (e j) (n + q j)`. -/
@[simp]
theorem liftedCoefficients_apply {α : Type*} (e : κ ≃ ι) (q : κ → ℤ) (c : ι → ℤ → α) (j : κ)
    (n : ℤ) : liftedCoefficients e q c j n = c (e j) (n + q j) :=
  (rfl)

/-- The expansion of `x j ↦ F x (e j)` with exponent `s.exponent (e j) + q j` and coefficients
`liftedCoefficients e q s.coeff`. -/
def lift (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ) :
    FixedVectorExpansion (fun x j ↦ F x (e j)) wave where
  exponent j := s.exponent (e j) + (q j : ℂ)
  coeff := liftedCoefficients e q s.coeff
  fullSum x j := by
    have hf := (Equiv.addRight (q j)).hasSum_iff.mpr (s.fullSum x (e j))
    have he : (fun n : ℤ ↦ liftedCoefficients e q s.coeff j n *
        wave ((s.exponent (e j) + (q j : ℂ)) + (n : ℂ)) x) =
        (fun n : ℤ ↦ s.coeff (e j) n * wave (s.exponent (e j) + (n : ℂ)) x) ∘
          Equiv.addRight (q j) := by
      funext n
      rw [liftedCoefficients_apply, Function.comp_apply, Equiv.coe_addRight,
        show (s.exponent (e j) + (q j : ℂ)) + (n : ℂ) = s.exponent (e j) + ((n + q j : ℤ) : ℂ) by
          push_cast; ring]
    rw [he]
    exact hf

/-- The exponent of component `j` of the lift is `s.exponent (e j) + q j`. -/
@[simp]
theorem lift_exponent (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ) (j : κ) :
    (s.lift e q).exponent j = s.exponent (e j) + (q j : ℂ) :=
  (rfl)

/-- The coefficients of the lift are `liftedCoefficients e q s.coeff`. -/
theorem lift_coeff_eq (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ) :
    (s.lift e q).coeff = liftedCoefficients e q s.coeff :=
  (rfl)

/-- The coefficient of the lift at `(j, n)` is `s.coeff (e j) (n + q j)`. -/
@[simp]
theorem lift_coeff (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ) (j : κ) (n : ℤ) :
    (s.lift e q).coeff j n = s.coeff (e j) (n + q j) :=
  (rfl)

/-- A property holds at `(e j, n + q j)` for all `j, n` exactly when it holds everywhere, since
`(j, n) ↦ (e j, n + q j)` is a bijection. -/
theorem forall_apply_add_iff (e : κ ≃ ι) (q : κ → ℤ) (Q : ι → ℤ → Prop) :
    (∀ j n, Q (e j) (n + q j)) ↔ ∀ i m, Q i m :=
  (forall_congr' fun j ↦ (Equiv.addRight (q j)).forall_congr_right).trans
    (e.forall_congr_right (q := fun i ↦ ∀ m, Q i m))

/-- A property holds for all lifted coefficients exactly when it holds for all coefficients. -/
theorem forall_liftedCoefficients_iff {α : Type*} (e : κ ≃ ι) (q : κ → ℤ) (c : ι → ℤ → α)
    (P : α → Prop) : (∀ j n, P (liftedCoefficients e q c j n)) ↔ ∀ i n, P (c i n) :=
  forall_apply_add_iff e q fun i m ↦ P (c i m)

/-- The lower support bound `L` of the coefficients becomes `L (e j) - q j` after lifting. -/
theorem liftedCoefficients_eq_zero_of_lt_iff {α : Type*} [Zero α] (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → α) (L : ι → ℤ) :
    (∀ j n, n < L (e j) - q j → liftedCoefficients e q c j n = 0) ↔
      ∀ i n, n < L i → c i n = 0 := by
  rw [← forall_apply_add_iff e q fun i m ↦ m < L i → c i m = 0]
  simp only [liftedCoefficients_apply, lt_sub_iff_add_lt]

/-- Agreement of coefficients on the intervals `[L i, B i]` becomes agreement on
`[L (e j) - q j, B (e j) - q j]` after lifting. -/
theorem eqOn_liftedCoefficients_iff {α : Type*} (e : κ ≃ ι) (q : κ → ℤ) (c d : ι → ℤ → α)
    (L B : ι → ℤ) :
    (∀ j, Set.EqOn (liftedCoefficients e q c j) (liftedCoefficients e q d j)
        (Set.Icc (L (e j) - q j) (B (e j) - q j))) ↔
      ∀ i, Set.EqOn (c i) (d i) (Set.Icc (L i) (B i)) := by
  simp only [Set.EqOn, Set.mem_Icc]
  rw [← forall_apply_add_iff e q fun i m ↦ L i ≤ m ∧ m ≤ B i → c i m = d i m]
  simp only [liftedCoefficients_apply, sub_le_iff_le_add, le_sub_iff_add_le]

end FixedVectorExpansion

end TauCeti
