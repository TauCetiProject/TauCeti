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

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The local ℚ≥0-action on the coefficient ring, inherited through ℚ. -/
local instance skewExpansionModuleNNRat : Module ℚ≥0 𝕜 :=
  Module.compHom 𝕜 (algebraMap ℚ≥0 ℚ)

private theorem skew_translation_coefficient (i j : ℕ) (d : ℤ) :
    ((Int.negOnePow ((i : ℤ) + j + 1) : ℤ) : 𝕜) *
      algebraMap ℚ 𝕜 (j.factorial : ℚ)⁻¹ *
        ((-1 : 𝕜) ^ j * (j.factorial : 𝕜) * Ring.choose (d : 𝕜) j) =
      -(-1 : 𝕜) ^ i * Ring.choose (d : 𝕜) j := by
  have hs : ((Int.negOnePow ((i : ℤ) + j + 1) : ℤ) : 𝕜) =
      -(-1 : 𝕜) ^ i * (-1 : 𝕜) ^ j := by
    -- Write the exponent as a natural-number cast to match cast_negOnePow_natCast.
    -- This equality exposes the required cast shape without changing the exponent.
    rw [show (i : ℤ) + j + 1 = ((i + j + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.cast_negOnePow_natCast, pow_succ, pow_add]
    ring
  have hfq : (j.factorial : ℚ)⁻¹ * (j.factorial : ℚ) = 1 := by
    exact inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero j)
  have hf : algebraMap ℚ 𝕜 (j.factorial : ℚ)⁻¹ * (j.factorial : 𝕜) = 1 := by
    simpa using congrArg (algebraMap ℚ 𝕜) hfq
  rw [hs]
  calc
    (-(-1 : 𝕜) ^ i * (-1 : 𝕜) ^ j) * algebraMap ℚ 𝕜 (j.factorial : ℚ)⁻¹ *
        ((-1 : 𝕜) ^ j * (j.factorial : 𝕜) * Ring.choose (d : 𝕜) j) =
      -(-1 : 𝕜) ^ i * (((-1 : 𝕜) ^ j) ^ 2) *
        (algebraMap ℚ 𝕜 (j.factorial : ℚ)⁻¹ * (j.factorial : 𝕜)) *
          Ring.choose (d : 𝕜) j := by ring
    _ = -(-1 : 𝕜) ^ i * Ring.choose (d : 𝕜) j := by
      rw [show ((-1 : 𝕜) ^ j) ^ 2 = 1 by
        rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow], hf]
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
  let : Module ℚ (ModeQuotient A) := Module.compHom _ (algebraMap ℚ 𝕜)
  classical
  rw [← generatorₗ_apply A d]
  rw [A.ncoeff_field_apply_eq_sum_translation_pow a b i hN, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Units.smul_def, map_zsmul]
  rw [LinearMap.map_smul_of_tower, ← Int.cast_smul_eq_zsmul 𝕜]
  -- The local Module.compHom instances restrict scalars along algebraMap ℚ 𝕜.
  -- Their rational scalar action is definitionally the displayed 𝕜-action,
  -- so change exposes the coefficient before generator_translation_pow applies.
  change ((Int.negOnePow ((i : ℤ) + j + 1) : ℤ) : 𝕜) •
    (algebraMap ℚ 𝕜 (j.factorial : ℚ)⁻¹ • generatorₗ A d
      ((A.translation ^ j) (((A.field b)[[(i : ℤ) + j]]) a))) = _
  rw [generatorₗ_apply]
  rw [generator_translation_pow, smul_smul, smul_smul]
  congr 1
  exact skew_translation_coefficient i j d

end TauCeti.FormalVertexAxioms.ModeQuotient
