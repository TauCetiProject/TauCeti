/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.LoopBracket
import TauCeti.Algebra.Vertex.Module.Identities
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Algebra.Rat

/-!
# The vector commutator on mode generators

The state Borcherds commutator identity is transported through the linear
generator map to a finite sum in the derivative quotient.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Apply the actual state Borcherds commutator to one common-degree quotient generator. -/
theorem generator_commutator (A : FormalVertexAxioms 𝕜 V)
    (a b c : V) (m n d : ℤ) :
    generator A (((A.field a)[[m]]) (((A.field b)[[n]]) c)) d -
      generator A (((A.field b)[[n]]) (((A.field a)[[m]]) c)) d =
        ∑ᶠ i : ℕ, Ring.choose (m : 𝕜) i •
          generator A (((A.field (((A.field a)[[(i : ℤ)]]) b))[[m + n - i]]) c) d := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ 𝕜)
  let : HasUniqueDiv V := HasUniqueDiv.of_module_rat V
  classical
  have h := congrArg (generatorₗ A d)
    (A.adjointWeakModule.ncoeff_field_comp_apply_sub_eq_finsum a b c m n)
  simp only [adjointWeakModule_field] at h
  have hf : (Function.support fun i : ℕ ↦ Ring.choose m i •
      ((A.field (((A.field a)[[(i : ℤ)]]) b))[[m + n - i]]) c).Finite := by
    obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
    refine (Set.finite_Iio N).subset (Function.support_subset_iff'.mpr ?_)
    intro i hi
    rw [Set.mem_Iio, not_lt] at hi
    simp [hN i (by exact_mod_cast hi)]
  rw [map_sub, map_finsum (generatorₗ A d) hf] at h
  simp only [generatorₗ_apply] at h
  rw [h]
  refine finsum_congr fun i ↦ ?_
  rw [← Int.cast_smul_eq_zsmul 𝕜, generator_smul]
  congr 1
  exact Ring.map_choose (Int.castRingHom 𝕜) m i

end TauCeti.FormalVertexAxioms.ModeQuotient
