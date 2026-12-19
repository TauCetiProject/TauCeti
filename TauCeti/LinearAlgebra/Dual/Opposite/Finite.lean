/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Opposite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite generation of the opposite dual

Over a left Noetherian ring, a projective left module is finitely generated
if its dual is finitely generated as a right module. Evaluation embeds the
module in its mixed bidual before we know that evaluation is surjective.
The corresponding right-module criterion uses right-linear forms valued
in the original ring. In particular, a vector space over a division ring
has finite dimension if its dual does.
-/

public section

namespace TauCeti

/-- A projective left module over a left Noetherian ring is finitely generated
exactly when its dual is finitely generated over the opposite ring. -/
theorem finite_oppositeDual_iff (A P : Type*) [Ring A] [IsNoetherianRing A]
    [AddCommGroup P] [Module A P] [Module.Projective A P] :
    Module.Finite Aᵐᵒᵖ (Module.Dual A P) ↔ Module.Finite A P := by
  -- Separation by linear forms gives injectivity before we know that the module is finite.
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  apply Module.Finite.of_injective (opDualEval A P)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact (Module.forall_dual_apply_eq_zero_iff A x).mp fun φ ↦ by
    simpa using LinearMap.congr_fun hx φ

/-- A projective right module over a right Noetherian ring is finitely generated
exactly when its right-linear dual is finitely generated as a left module. -/
theorem finite_unopDual_iff (A N : Type*) [Ring A] [IsNoetherianRing Aᵐᵒᵖ]
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module.Projective Aᵐᵒᵖ N] :
    Module.Finite A (N →ₗ[Aᵐᵒᵖ] A) ↔ Module.Finite Aᵐᵒᵖ N := by
  let e := opDualCodomainEquiv A N
  rw [LinearMap.finite_iff_of_bijective e.toLinearMap e.bijective]
  exact finite_oppositeDual_iff Aᵐᵒᵖ N

end TauCeti
