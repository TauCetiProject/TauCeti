/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Bracket
import TauCeti.Algebra.Vertex.Module.Identities
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Algebra.Rat

/-!
# Weak-module actions preserve the mode bracket

Every weak-module mode action sends the quotient bracket to the commutator of
endomorphisms. The identity extends from mode generators to all quotient classes.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section
noncomputable section

open scoped VertexOperator

attribute [local instance] LieRing.ofAssociativeRing

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V M : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup M] [Module 𝕜 M]

/-- The local ℚ≥0-action on the coefficient ring, inherited through ℚ. -/
local instance actionModuleNNRat : Module ℚ≥0 𝕜 := Module.compHom 𝕜 (algebraMap ℚ≥0 ℚ)

/-- The literal module mode action preserves the descended bracket on mode generators. -/
theorem action_bracket_generator (A : FormalVertexAxioms 𝕜 V) (B : A.WeakModule M)
    (a b : V) (m k : ℤ) :
    action A B (bracket A (generator A a m) (generator A b k)) =
      ⁅action A B (generator A a m), action A B (generator A b k)⁆ := by
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  have hK (i : ℕ) (hi : N ≤ i) : ((A.field a)[[(i : ℤ)]]) b = 0 :=
    hN i (by exact_mod_cast hi)
  rw [bracket_generator_eq_sum A a b m k hK, map_sum]
  simp only [map_smul, action_generator]
  rw [B.lie_ncoeff_field_eq_sum a b m k hK]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul 𝕜]
  congr 1
  exact TauCeti.Ring.choose_intCast m i

/-- Every actual weak-module mode action preserves the quotient bracket on all classes. -/
theorem action_bracket (A : FormalVertexAxioms 𝕜 V) (B : A.WeakModule M)
    (q r : ModeQuotient A) : action A B (bracket A q r) = ⁅action A B q, action A B r⁆ := by
  have h : (bracket A).compr₂ (action A B) =
      ((LieAlgebra.ad 𝕜 (Module.End 𝕜 M)).toLinearMap.comp (action A B)).compl₂
        (action A B) := by
    apply ext A
    intro a m
    apply ext A
    intro b k
    simpa only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      LieHom.coe_toLinearMap, LieAlgebra.ad_apply] using
      action_bracket_generator A B a b m k
  simpa only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LieHom.coe_toLinearMap, LieAlgebra.ad_apply] using LinearMap.congr_fun₂ h q r

end TauCeti.FormalVertexAxioms.ModeQuotient
