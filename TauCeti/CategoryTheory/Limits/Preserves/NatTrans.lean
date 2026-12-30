/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Invertibility of natural transformations along colimits

A natural transformation `α : F ⟶ G` between functors preserving a colimit is invertible at the
colimit point once it is invertible on the diagram. In particular, if `F` and `G` preserve
colimits of parallel pairs (hence cokernels) and every object is the cokernel of a morphism
between objects at which `α` is invertible, then `α` is an isomorphism. This is how a natural
transformation between colimit-preserving functors out of a module category is shown to be an
isomorphism from its values on generators.

Conversely, a natural transformation invertible on a diagram and at the point of a colimit cocone
transfers preservation of that colimit between its source and target
(`TauCeti.preservesColimit_iff_of_natTrans`).
Similarly, a functor `G` preserves the colimit of `K ⋙ H` when `H` and `H ⋙ G` preserve the
colimit of `K` (`TauCeti.preservesColimit_comp_of_preservesColimit`). For discrete diagrams,
essential surjectivity of `H` then suffices to descend coproduct preservation to `G`.
-/

public section

namespace TauCeti

open CategoryTheory Limits

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (α : F ⟶ G)

/-- A natural transformation between functors preserving a colimit is invertible at the colimit
point once it is invertible at every object of the diagram. -/
theorem isIso_app_coconePt_of_forall_isIso_app {J : Type*} [Category* J] {K : J ⥤ C}
    {c : Cocone K} (hc : IsColimit c) [PreservesColimit K F] [PreservesColimit K G]
    (h : ∀ j, IsIso (α.app (K.obj j))) : IsIso (α.app c.pt) := by
  have (j : J) : IsIso ((Functor.whiskerLeft K α).app j) := h j
  have : IsIso (Functor.whiskerLeft K α) := NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit K α c hc

/-- A natural transformation `α : F ⟶ G` which is invertible on the objects of a diagram and on
the point of a colimit cocone shows that `F` preserves this colimit if and only if `G` does. -/
theorem preservesColimit_iff_of_natTrans {J : Type*} [Category* J] {K : J ⥤ C}
    {c : Cocone K} (hc : IsColimit c) (hK : ∀ j, IsIso (α.app (K.obj j)))
    (hpt : IsIso (α.app c.pt)) : PreservesColimit K F ↔ PreservesColimit K G := by
  let e : K ⋙ F ≅ K ⋙ G := NatIso.ofComponents (fun j ↦ asIso (α.app (K.obj j)))
    fun f ↦ α.naturality (K.map f)
  let E := IsColimit.equivOfNatIsoOfIso e (F.mapCocone c) (G.mapCocone c)
    (Cocone.ext (asIso (α.app c.pt)) fun j ↦ by simp [e])
  exact ⟨fun _ ↦ preservesColimit_of_preserves_colimit_cocone hc (E (isColimitOfPreserves F hc)),
    fun _ ↦ preservesColimit_of_preserves_colimit_cocone hc
      (E.symm (isColimitOfPreserves G hc))⟩

/-- If `H` preserves the colimit of `K` and `H ⋙ G` does, then `G` preserves the colimit of
`K ⋙ H`. -/
theorem preservesColimit_comp_of_preservesColimit {E J : Type*} [Category* E] [Category* J]
    {K : J ⥤ C} (H : C ⥤ D) (G : D ⥤ E) [HasColimit K] [PreservesColimit K H]
    [PreservesColimit K (H ⋙ G)] : PreservesColimit (K ⋙ H) G :=
  preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves H (colimit.isColimit K))
    (isColimitOfPreserves (H ⋙ G) (colimit.isColimit K))

/-- A natural transformation between functors preserving colimits of shape `WalkingParallelPair`
(hence cokernels) is an isomorphism if every object is the cokernel of a morphism between objects
at which it is invertible. -/
theorem isIso_of_forall_isColimit_cokernelCofork [HasZeroMorphisms C]
    [PreservesColimitsOfShape WalkingParallelPair F]
    [PreservesColimitsOfShape WalkingParallelPair G]
    (h : ∀ M : C, ∃ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ M) (w : f ≫ g = 0),
      IsIso (α.app X) ∧ IsIso (α.app Y) ∧ Nonempty (IsColimit (CokernelCofork.ofπ g w))) :
    IsIso α := by
  have (M : C) : IsIso (α.app M) := by
    obtain ⟨X, Y, f, g, w, hX, hY, ⟨hc⟩⟩ := h M
    exact isIso_app_coconePt_of_forall_isIso_app α hc fun j ↦ by cases j <;> assumption
  exact NatIso.isIso_of_isIso_app α

/-- Preservation of coproducts descends along an essentially surjective functor preserving
them, since each discrete diagram lifts up to isomorphism. -/
theorem preservesColimitsOfShape_discrete_of_essSurj {E J : Type*} [Category* E]
    (H : C ⥤ D) (G : D ⥤ E) [H.EssSurj] [HasColimitsOfShape (Discrete J) C]
    [PreservesColimitsOfShape (Discrete J) H] [PreservesColimitsOfShape (Discrete J) (H ⋙ G)] :
    PreservesColimitsOfShape (Discrete J) G where
  preservesColimit {F} := by
    let K : Discrete J ⥤ C := Discrete.functor fun j ↦ H.objPreimage (F.obj ⟨j⟩)
    let e : K ⋙ H ≅ F := Discrete.natIso fun j ↦ H.objObjPreimageIso (F.obj j)
    have : PreservesColimit (K ⋙ H) G := preservesColimit_comp_of_preservesColimit H G
    exact preservesColimit_of_iso_diagram _ e

end TauCeti
