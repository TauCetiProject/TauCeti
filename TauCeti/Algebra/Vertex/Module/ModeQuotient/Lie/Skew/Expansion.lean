/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Basic
import TauCeti.Algebra.Vertex.SkewSymmetry
import TauCeti.Algebra.Vertex.Module.Identities
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Module

/-!
# State skew symmetry on mode generators

The derivative quotient collapses translation powers in the state-skew sum to a
signed generalized binomial. The quotient action transports the formula to weak modules.

The formulas adapt Fedor K. Popov and Leonardo Rastelli, *Vertex Operator Algebras in Lean*,
v1.1, Theorems 4.19 and 4.33 and §12.7, and the maintained Lean_VOA declarations
`mode_Lneg1_pow` and `mode_skew_gbinom` at revision
72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. Popov supplied the formalization; Rastelli
supplied the informal mathematics, with Claude. The weak-module formula here follows
directly from Jacobi over a commutative ring, without rational scalars or grading.
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V] [Module ℚ V]

/-- The generator of the state product at any integer mode `i` is the finite sum of swapped
products with coefficient (−1)ⁱ⁺¹ times the generalized binomial and loop index `d - j`. -/
theorem generator_ncoeff_field_apply_eq_sum (A : FormalVertexAxioms 𝕜 V) (a b : V)
    (i d : ℤ) {N : ℕ}
    (hN : ∀ j : ℕ, N ≤ j → ((A.field b)[[i + j]]) a = 0) :
    generator A (((A.field a)[[i]]) b) d =
      ∑ j ∈ Finset.range N, ((Int.negOnePow (i + 1) : ℤ) * Ring.choose (R := ℤ) d j) •
        generator A (((A.field b)[[i + j]]) a) (d - j) := by
  classical
  rw [← generatorₗ_apply A d,
    A.ncoeff_field_apply_eq_sum_translation_pow a b i hN, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Units.smul_def, map_zsmul, ← map_rat_smul (A.translation ^ j), generatorₗ_apply,
    generator_translation_pow_zsmul]
  simp only [← generatorₗ_apply A (d - j)]
  let f := (generatorₗ A (d - j)).toAddMonoidHom
  change (Int.negOnePow (i + j + 1) : ℤ) •
    (((-1 : ℤ) ^ j * (j.factorial : ℤ) * Ring.choose d j) •
      f ((j.factorial : ℚ)⁻¹ • (((A.field b)[[i + j]]) a))) =
    ((Int.negOnePow (i + 1) : ℤ) * Ring.choose d j) • f (((A.field b)[[i + j]]) a)
  rw [← map_zsmul, ← map_zsmul, ← map_zsmul]
  congr 1
  simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  congr 1
  push_cast
  have h := TauCeti.Ring.negOnePow_mul_inv_factorial_mul_choose (R := ℚ) i j d
  simpa [mul_assoc, mul_left_comm, mul_comm] using h

end TauCeti.FormalVertexAxioms.ModeQuotient

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {𝕜 V M : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup M] [Module 𝕜 M] {A : FormalVertexAxioms 𝕜 V}

/-- Evaluated state skew symmetry follows from the full weak-module Jacobi identity,
without rational scalars. -/
theorem ncoeff_field_skew_apply_eq_finsum (B : A.WeakModule M) (u v : V) (s k : ℤ) (x : M) :
    ((B.field (((A.field v)[[s]]) u))[[k]]) x =
      ∑ᶠ j : ℕ, ((Int.negOnePow (s + 1) : ℤ) * Ring.choose k j) •
        ((B.field (((A.field u)[[s + j]]) v))[[k - j]]) x := by
  have h := B.jacobi u v x k s 0
  simp only [add_zero, zero_add] at h
  rw [B.ncoeff_field_ncoeff_apply_apply_eq_finsum v u x s k]
  calc
    _ = (Int.negOnePow (s + 1) : ℤ) • _ := by
      rw [(Int.negOnePow (s + 1)).isUnit.smul_finsum]
      refine finsum_congr fun j ↦ ?_
      simp only [Int.negOnePow_succ, Units.val_neg, smul_sub, smul_smul]
      have hs : (Int.negOnePow s : ℤ) * (Int.negOnePow s : ℤ) = 1 := by
        rw [← Units.val_mul, ← Int.negOnePow_add, show s + s = 2 * s by ring,
          Int.negOnePow_two_mul, Units.val_one]
      rw [show s + k - (j : ℤ) = k + s - j by omega]
      match_scalars <;> first | ring1 | (ring_nf; simp only [pow_two, hs, mul_one])
    _ = (Int.negOnePow (s + 1) : ℤ) • _ := congrArg _ h.symm
    _ = _ := by
      rw [(Int.negOnePow (s + 1)).isUnit.smul_finsum]
      exact finsum_congr fun j ↦ by rw [smul_smul]

/-- State skew symmetry on a weak module, truncated at a bound for the swapped state products. -/
theorem ncoeff_field_skew_eq_sum (B : A.WeakModule M) (u v : V) (s k : ℤ) {K : ℕ}
    (hK : ∀ j : ℕ, K ≤ j → ((A.field u)[[s + j]]) v = 0) :
    (B.field (((A.field v)[[s]]) u))[[k]] =
      ∑ j ∈ Finset.range K, ((Int.negOnePow (s + 1) : ℤ) * Ring.choose k j) •
        (B.field (((A.field u)[[s + j]]) v))[[k - j]] := by
  apply LinearMap.ext
  intro x
  rw [B.ncoeff_field_skew_apply_eq_finsum]
  simpa only [LinearMap.sum_apply, ← Int.cast_smul_eq_zsmul 𝕜, LinearMap.smul_apply] using
    TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := K) (fun j hj ↦ by simp [hK j hj])

end TauCeti.FormalVertexAxioms.WeakModule
