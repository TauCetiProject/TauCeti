/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.LoopBracket
import TauCeti.Algebra.Vertex.Borcherds.Basic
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

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The local ℚ≥0-action on the coefficient ring, inherited through ℚ. -/
local instance commutatorModuleNNRat : Module ℚ≥0 𝕜 :=
  Module.compHom 𝕜 (algebraMap ℚ≥0 ℚ)

/-- Apply the actual state Borcherds commutator to one common-degree quotient generator. -/
theorem generator_commutator (A : FormalVertexAxioms 𝕜 V)
    (a b c : V) (m n d : ℤ) {N : ℕ}
    (hN : ∀ i : ℕ, N ≤ i → ((A.field a)[[(i : ℤ)]]) b = 0) :
    generator A (((A.field a)[[m]]) (((A.field b)[[n]]) c)) d -
      generator A (((A.field b)[[n]]) (((A.field a)[[m]]) c)) d =
        ∑ i ∈ Finset.range N, Ring.choose (m : 𝕜) i •
          generator A (((A.field (((A.field a)[[(i : ℤ)]]) b))[[m + n - i]]) c) d := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ 𝕜)
  let : HasUniqueDiv V := HasUniqueDiv.of_module_rat V
  have h := LinearMap.congr_fun (A.lie_ncoeff_field_eq_sum a b m n hN) c
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.sum_apply, LinearMap.smul_apply] at h
  have hg := congrArg (generatorₗ A d) h
  rw [map_sub, map_sum] at hg
  simp only [generatorₗ_apply] at hg
  rw [hg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul 𝕜, generator_smul]
  congr 1
  exact Ring.map_choose (Int.castRingHom 𝕜) m i

end TauCeti.FormalVertexAxioms.ModeQuotient
