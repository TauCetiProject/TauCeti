/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Basic
import TauCeti.Algebra.Vertex.SkewSymmetry
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Algebra.Rat

/-!
# State skew symmetry on mode generators

Mapping the finite state-skew sum into the derivative quotient collapses
translation powers to factorial and binomial coefficients.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup V] [Module 𝕜 V]

private theorem skew_translation_coefficient (i j : ℕ) (d : ℤ) :
    ((Int.negOnePow ((i : ℤ) + j + 1) : ℤ) : 𝕜) *
      (((j.factorial : ℚ)⁻¹ : ℚ) : 𝕜) *
        ((-1 : 𝕜) ^ j * (j.factorial : 𝕜) * Ring.choose (d : 𝕜) j) =
      -(-1 : 𝕜) ^ i * Ring.choose (d : 𝕜) j := by
  have hs : ((Int.negOnePow ((i : ℤ) + j + 1) : ℤ) : 𝕜) =
      -(-1 : 𝕜) ^ i * (-1 : 𝕜) ^ j := by
    -- Write the exponent as a natural-number cast to match cast_negOnePow_natCast.
    -- This equality exposes the required cast shape without changing the exponent.
    rw [show (i : ℤ) + j + 1 = ((i + j + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.cast_negOnePow_natCast, pow_succ, pow_add]
    ring
  have hf : (j.factorial : 𝕜) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [hs]
  push_cast
  field_simp
  -- Exchange the nested powers to expose (-1)^2 for neg_one_sq and then one_pow.
  -- The explicit equality supplies the power shape required by those rewrites.
  rw [show ((-1 : 𝕜) ^ j) ^ 2 = ((-1 : 𝕜) ^ 2) ^ j by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm], neg_one_sq, one_pow]
  ring

/-- The mode of a_(i) b is the finite sum of modes of b_(i+j) a with coefficient
-(-1)^i choose(d,j) and shifted loop index d-j. -/
theorem generator_ncoeff_field_apply_eq_sum (A : FormalVertexAxioms 𝕜 V) (a b : V)
    (i : ℕ) (d : ℤ) {N : ℕ}
    (hN : ∀ j : ℕ, N ≤ j → ((A.field b)[[(i : ℤ) + j]]) a = 0) :
    generator A (((A.field a)[[(i : ℤ)]]) b) d =
      ∑ j ∈ Finset.range N, (-(-1 : 𝕜) ^ i * Ring.choose (d : 𝕜) j) •
        generator A (((A.field b)[[(i : ℤ) + j]]) a) (d - j) := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ 𝕜)
  classical
  rw [← generatorₗ_apply A d]
  rw [A.ncoeff_field_apply_eq_sum_translation_pow a b i hN, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Units.smul_def, map_zsmul]
  have hrat := map_ratCast_smul (generatorₗ A d) ℚ 𝕜 ((j.factorial : ℚ)⁻¹)
    ((A.translation ^ j) (((A.field b)[[(i : ℤ) + j]]) a))
  simp only [Rat.cast_id] at hrat
  rw [hrat, ← Int.cast_smul_eq_zsmul 𝕜]
  rw [generatorₗ_apply]
  rw [generator_translation_pow, smul_smul, smul_smul]
  congr 1
  exact skew_translation_coefficient i j d

end TauCeti.FormalVertexAxioms.ModeQuotient
