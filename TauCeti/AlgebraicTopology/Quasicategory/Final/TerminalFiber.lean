/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Fiber
public import TauCeti.AlgebraicTopology.Quasicategory.Final.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.CategoryTheory.FiberedCategory.Fibered.CostructuredArrow

/-!
# Finality of a terminal fiber for nerves

For a functor `F : E ⥤ B` whose nerve is a coCartesian fibration and a terminal object `b`
of `B`, the inclusion of the strict simplicial fiber over `b` is final
(`CategoryTheory.nerve.isFinal_fiber_ι_of_isTerminal`). The ordinary fiber inclusion is
a right adjoint by `CategoryTheory.Functor.Fiber.isRightAdjoint_fiberInclusion_of_isTerminal`.
The nerve comparison identifies its nerve with the simplicial inclusion up to isomorphism.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 4.1.3.1 (the finality criterion).
* `CategoryTheory.nerve.coCartesianFibration_nerveMap_iff`,
  `CategoryTheory.Functor.isFinal_nerveMap_of_isRightAdjoint` and
  `CategoryTheory.nerve.fiberIso_hom_ι` in Tau Ceti.
* OpenAI Codex assisted with the draft.
-/

public section

open CategoryTheory Limits Simplicial SSet

namespace CategoryTheory.nerve

universe u v

/-- For a functor whose nerve is a coCartesian fibration, the strict simplicial fiber
over a terminal object has final inclusion. -/
theorem isFinal_fiber_ι_of_isTerminal
    {E B : Type u} [Category.{v} E] [Category.{v} B]
    (F : E ⥤ B) {b : B} (hb : IsTerminal b)
    [CoCartesianFibration (nerveMap F)] :
    SSet.IsFinal (fiber (nerveMap F) (nerveEquiv.symm b)).ι := by
  have : (Functor.Fiber.fiberInclusion : F.Fiber b ⥤ E).IsRightAdjoint := by
    apply Functor.Fiber.isRightAdjoint_fiberInclusion_of_isTerminal F hb
    intro x
    obtain ⟨y, φ, hφ⟩ :=
      (coCartesianFibration_nerveMap_iff F).mp inferInstance (hb.from (F.obj x))
    exact ⟨y, φ, inferInstance⟩
  apply (isFinal_precomp_iff_of_rlp_monomorphisms
    ((MorphismProperty.monomorphisms SSet).rlp_of_isIso (fiberIso F b).hom)).mp
  rw [fiberIso_hom_ι]
  exact Functor.isFinal_nerveMap_of_isRightAdjoint _

end CategoryTheory.nerve
