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
import TauCeti.CategoryTheory.FiberedCategory.Fiber

/-!
# Finality of a terminal fiber for nerves

For a functor `F : E ⥤ B` and a terminal object `b` of `B`:

* `CategoryTheory.Functor.Fiber.isRightAdjoint_fiberInclusion_of_isTerminal` gives a right
  adjoint inclusion of the ordinary fiber if each arrow `F.obj x ⟶ b` has a coCartesian
  lift from `x`.
* `CategoryTheory.nerve.isFinal_fiber_ι_of_isTerminal` gives finality of the strict
  simplicial fiber inclusion if `E` and `B` are small and `nerveMap F` is a coCartesian
  fibration.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 4.1.3.1 (the finality criterion).
* `CategoryTheory.isRightAdjoint_iff_hasInitial_structuredArrow` in Mathlib.
* `CategoryTheory.nerve.coCartesianFibration_nerveMap_iff`,
  `CategoryTheory.Functor.isFinal_nerveMap_of_isRightAdjoint` and
  `CategoryTheory.nerve.fiberIso_hom_ι` in Tau Ceti.
* `CategoryTheory.Functor.Fiber.isInitialOfIsCocartesian` in Tau Ceti for the corresponding
  argument in the costructured arrow category.
* OpenAI Codex assisted with the draft.
-/

public section

open CategoryTheory Limits Simplicial SSet

namespace CategoryTheory

universe u v w z

namespace Functor.Fiber

/-- If the maps to a terminal object `b` admit coCartesian lifts from each object of `E`,
the inclusion of the fiber of `F` over `b` is a right adjoint. -/
theorem isRightAdjoint_fiberInclusion_of_isTerminal
    {E : Type u} [Category.{v} E] {B : Type w} [Category.{z} B]
    (F : E ⥤ B) {b : B} (hb : IsTerminal b)
    (h : ∀ x : E, ∃ (y : E) (φ : x ⟶ y), F.IsCocartesian (hb.from (F.obj x)) φ) :
    (fiberInclusion : F.Fiber b ⥤ E).IsRightAdjoint := by
  apply isRightAdjoint_iff_hasInitial_structuredArrow.mpr
  intro x
  suffices ∀ (t : F.Fiber b) (φ : x ⟶ fiberInclusion.obj t),
      F.IsCocartesian (hb.from (F.obj x)) φ →
        HasInitial (StructuredArrow x (fiberInclusion : F.Fiber b ⥤ E)) by
    obtain ⟨y, φ, hφ⟩ := h x
    exact this (mk (IsHomLift.codomain_eq F (hb.from (F.obj x)) φ)) φ hφ
  intro t φ hφ
  let lift (s : StructuredArrow x (fiberInclusion : F.Fiber b ⥤ E)) :
      StructuredArrow.mk (T := fiberInclusion) (Y := t) φ ⟶ s := by
    have : F.IsHomLift (hb.from (F.obj x)) s.hom :=
      IsHomLift.of_fac F _ s.hom rfl s.right.property (hb.hom_ext _ _)
    refine StructuredArrow.homMk (homOfLift (a := t) (b := s.right)
      (IsCocartesian.map F (hb.from (F.obj x)) φ s.hom)
      (hφ := IsCocartesian.map_isHomLift F (hb.from (F.obj x)) φ s.hom)) ?_
    rw [fiberInclusion_map_homOfLift]
    exact IsCocartesian.fac F (hb.from (F.obj x)) φ s.hom
  refine (IsInitial.ofUniqueHom lift ?_).hasInitial
  intro s m
  apply StructuredArrow.hom_ext
  apply hom_ext_of_isCocartesian (b := t) (c := s.right) (hb.from (F.obj x)) φ
  exact (StructuredArrow.w m).trans (StructuredArrow.w (lift s)).symm

end Functor.Fiber

namespace nerve

/-- For a functor between small categories whose nerve is a coCartesian fibration,
the strict simplicial fiber over a terminal object has final inclusion. -/
theorem isFinal_fiber_ι_of_isTerminal
    {E B : Type u} [Category.{u} E] [Category.{u} B]
    (F : E ⥤ B) {b : B} (hb : IsTerminal b)
    (h : CoCartesianFibration (nerveMap F)) :
    SSet.IsFinal (fiber (nerveMap F) (nerveEquiv.symm b)).ι := by
  have : (Functor.Fiber.fiberInclusion : F.Fiber b ⥤ E).IsRightAdjoint := by
    apply Functor.Fiber.isRightAdjoint_fiberInclusion_of_isTerminal F hb
    intro x
    obtain ⟨y, φ, hφ⟩ := (coCartesianFibration_nerveMap_iff F).mp h (hb.from (F.obj x))
    exact ⟨y, φ, inferInstance⟩
  apply (isFinal_precomp_iff_of_rlp_monomorphisms
    ((MorphismProperty.monomorphisms SSet).rlp_of_isIso (fiberIso F b).hom)).mp
  rw [fiberIso_hom_ι]
  exact Functor.isFinal_nerveMap_of_isRightAdjoint _

end nerve
end CategoryTheory
