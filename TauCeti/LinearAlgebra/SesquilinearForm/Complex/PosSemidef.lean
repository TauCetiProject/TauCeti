/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Nonnegative sesquilinear forms twisted by a positive semidefinite matrix

Let `H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ` be a sesquilinear form, conjugate-linear in its first argument, with
`0 ≤ H x x` for every `x` (`LinearMap.IsNonneg`, for the order of the `ComplexOrder` scope). A
square matrix `C` indexed by a finite type `P` and a family `y : P → M` give the Hermitian
expression `∑_{p, p'} conj (C p p') H (y p', y p)`, the form `H` tensored with the Hermitian
form of `C`. If `C - a 1` is positive semidefinite, write it as `∑ᵢ vᵢ vᵢᴴ`
(`Matrix.posSemidef_iff_eq_sum_vecMulVec`): its part of the expression is `∑ᵢ H (zᵢ, zᵢ) ≥ 0` with
`zᵢ = ∑_p conj (vᵢ p) y p`, so the expression is at least `a ∑_p H (y p, y p)`. This is the
linear-algebra step of positivity arguments in the sense of Nakano for vector-bundle-valued forms.

## Main statements

* `LinearMap.IsNonneg.mul_sum_le_sum_sum_of_posSemidef`: if `C - a 1` is positive semidefinite
  and `H` is nonnegative, then `a ∑_p H (y p, y p) ≤ ∑_{p, p'} conj (C p p') H (y p', y p)`.
-/

public section

open scoped ComplexOrder

namespace LinearMap

variable {M : Type*} [AddCommMonoid M] [Module ℂ M]

/-- **A Hermitian matrix bounded below by `a` twists a nonnegative form into one bounded below by
`a`**: if `H` is a nonnegative sesquilinear form and `C - a 1` is positive semidefinite, then
`a ∑_p H (y p, y p) ≤ ∑_{p, p'} conj (C p p') H (y p', y p)` for every family `y`, in the order of
`ℂ`. -/
theorem IsNonneg.mul_sum_le_sum_sum_of_posSemidef {H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ} (hH : H.IsNonneg)
    {P : Type*} [Fintype P] [DecidableEq P] {C : Matrix P P ℂ} {a : ℝ}
    (hC : (C - (a : ℂ) • 1).PosSemidef) (y : P → M) :
    (a : ℂ) * ∑ p, H (y p) (y p) ≤ ∑ p, ∑ p', starRingEnd ℂ (C p p') * H (y p') (y p) := by
  -- `C - a 1 = ∑ᵢ vᵢ vᵢᴴ`, so its part of the form is `∑ᵢ H (zᵢ, zᵢ) ≥ 0` with
  -- `zᵢ = ∑_p conj (vᵢ p) y p`.
  obtain ⟨n, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hC
  have hCv (p p' : P) : starRingEnd ℂ (C p p') =
      ∑ i, starRingEnd ℂ (v i p) * v i p' + if p = p' then (a : ℂ) else 0 := by
    have h₁ := congrFun (congrFun hv p) p'
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] at h₁
    rw [eq_add_of_sub_eq h₁, map_add, map_sum]
    congr 1
    · simp [Matrix.vecMulVec_apply, mul_comm]
    · by_cases hp : p = p' <;> simp [Matrix.one_apply, hp]
  have hz : ∑ p, ∑ p', ∑ i, starRingEnd ℂ (v i p) * v i p' * H (y p') (y p) =
      ∑ i, H (∑ p, starRingEnd ℂ (v i p) • y p) (∑ p, starRingEnd ℂ (v i p) • y p) := by
    rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      map_smul, smul_eq_mul, Complex.conj_conj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
    ring
  simp only [hCv, add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hz, ← Finset.mul_sum]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hH.nonneg _)

end LinearMap
