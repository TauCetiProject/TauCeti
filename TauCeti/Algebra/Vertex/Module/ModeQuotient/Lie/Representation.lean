/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Basic
public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Action
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Weak-module representations of the mode Lie algebra

Every full weak module gives a Lie homomorphism into its endomorphism algebra.
The underlying linear map is the action by its state modes.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section
noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V M : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup M] [Module 𝕜 M]

/-- The local ℚ≥0-action on the coefficient ring, inherited through ℚ. -/
local instance representationModuleNNRat : Module ℚ≥0 𝕜 :=
  Module.compHom 𝕜 (algebraMap ℚ≥0 ℚ)

/-- The literal weak-module state modes form a representation of the mode Lie algebra. -/
def actionLieHom (A : FormalVertexAxioms 𝕜 V) (B : A.WeakModule M) :
    letI := lieRing A
    letI := lieAlgebra A
    ModeQuotient A →ₗ⁅𝕜⁆ Module.End 𝕜 M :=
  letI := lieRing A
  letI := lieAlgebra A
  { action A B with map_lie' := fun {q r} ↦ action_bracket A B q r }

/-- The underlying linear map of `actionLieHom A B` is `ModeQuotient.action A B`. -/
@[simp]
theorem coe_actionLieHom (A : FormalVertexAxioms 𝕜 V) (B : A.WeakModule M) :
    letI := lieRing A
    letI := lieAlgebra A
    ((actionLieHom A B) : ModeQuotient A →ₗ[𝕜] Module.End 𝕜 M) = action A B := by
  rfl

/-- Applying the Lie representation is applying the weak-module mode action. -/
@[simp]
theorem actionLieHom_apply (A : FormalVertexAxioms 𝕜 V) (B : A.WeakModule M)
    (q : ModeQuotient A) :
    letI := lieRing A
    letI := lieAlgebra A
    actionLieHom A B q = action A B q := (rfl)

end TauCeti.FormalVertexAxioms.ModeQuotient
