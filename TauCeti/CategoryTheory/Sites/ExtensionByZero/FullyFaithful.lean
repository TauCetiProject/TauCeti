/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Pullback
public import TauCeti.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Extension by zero along a fully faithful functor with downward closed image

The essential image of `G : C ⥤ D` is downward closed if every arrow `d ⟶ G.obj c` has source
in the essential image. Examples include `Over.forget U` for a subterminal object `U` and the
inclusion of the small étale site of an open subscheme.

For fully faithful `G` with this property, the pointwise left Kan extension along `G.op` of a
presheaf `F : Cᵒᵖ ⥤ A` exists whenever `A` has an initial object. Its value at `op (G.obj c)` is
isomorphic to `F.obj (op c)`, and its value off the essential image is initial. If `A` has a zero
object, this extension by zero preserves limits of any shape computed pointwise in `Cᵒᵖ ⥤ A`.

For continuous `G` between sites, extension by zero followed by sheafification gives the left
adjoint `G.sheafPullback` of restriction. This functor preserves finite limits when `A` has a zero
object and finite limits and the target site admits left exact sheafification. For a lower
interval of a preorder, see `TauCeti.CategoryTheory.SheafExtensionByZero`.

## Main declarations

* `CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.isInitialOfNotEssImage`
  computes the value off the image. On the image, see
  `CategoryTheory.Functor.lanCompEvaluationIsoOfIso`.
* `CategoryTheory.Functor.hasPointwiseLeftKanExtension_op_of_fullyFaithful` gives existence.
* `CategoryTheory.Functor.preservesLimitsOfShape_lan_op_of_fullyFaithful` and
  `CategoryTheory.Functor.preservesFiniteLimits_sheafPullback_of_fullyFaithful` give preservation
  of limits for presheaves and sheaves respectively.

## References

* The Stacks Project, Lemma 18.19.3 (tag 03DJ), and Section 7.25, Localization.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {G : C ⥤ D}
  (hG : G.FullyFaithful) (hclosed : ∀ ⦃d : D⦄ ⦃c : C⦄, (d ⟶ G.obj c) → G.essImage d)
  {A : Type*} [Category* A]

include hclosed

private lemma isEmpty_costructuredArrow_op_of_not_essImage {d : D} (hd : ¬ G.essImage d) :
    IsEmpty (CostructuredArrow G.op (op d)) :=
  ⟨fun f ↦ hd (hclosed f.hom.unop)⟩

/-- Outside the downward closed essential image of `G`, a pointwise left Kan extension along
`G.op` has initial value. This only requires the pointwise property at the given object. -/
noncomputable def LeftExtension.IsPointwiseLeftKanExtensionAt.isInitialOfNotEssImage
    {F : Cᵒᵖ ⥤ A} {E : G.op.LeftExtension F} {d : D}
    (hE : E.IsPointwiseLeftKanExtensionAt (op d)) (hd : ¬ G.essImage d) :
    IsInitial (E.right.obj (op d)) :=
  have := isEmpty_costructuredArrow_op_of_not_essImage hclosed hd
  isColimitEquivIsInitialOfIsEmpty A (E.coconeAt (op d)) hE

include hG

/-- If `G` is fully faithful with downward closed essential image, presheaves with values in a
category with an initial object have pointwise left Kan extensions along `G.op`. -/
lemma hasPointwiseLeftKanExtension_op_of_fullyFaithful [HasInitial A] (F : Cᵒᵖ ⥤ A) :
    G.op.HasPointwiseLeftKanExtension F := by
  intro d
  by_cases hd : G.essImage d.unop
  · obtain ⟨c, ⟨e⟩⟩ := hd
    have := hG.full
    have := hG.faithful
    exact (hasPointwiseLeftKanExtensionAt_iff_of_iso G.op F e.op.symm).mp
      (HasColimit.mk ⟨_, colimitOfDiagramTerminal
        (CostructuredArrow.mkIdTerminal (S := G.op) (Y := op c)) _⟩)
  · have := isEmpty_costructuredArrow_op_of_not_essImage hclosed hd
    have : HasColimitsOfShape (CostructuredArrow G.op d) A :=
      hasColimitsOfShape_of_equivalence (equivalenceOfIsEmpty (Discrete PEmpty.{1}) _)
    infer_instance

variable [HasZeroObject A]

/-- Extension by zero along a fully faithful functor with downward closed essential image
preserves limits of any shape computed pointwise in the source presheaf category. -/
lemma preservesLimitsOfShape_lan_op_of_fullyFaithful (J : Type*) [Category* J]
    [∀ c, PreservesLimitsOfShape J ((evaluation Cᵒᵖ A).obj c)] :
    let := hasPointwiseLeftKanExtension_op_of_fullyFaithful hG hclosed (A := A)
    PreservesLimitsOfShape J (G.op.lan : (Cᵒᵖ ⥤ A) ⥤ Dᵒᵖ ⥤ A) := by
  intro hLan
  refine preservesLimitsOfShape_of_evaluation _ J fun d ↦ ?_
  by_cases hd : G.essImage d.unop
  · obtain ⟨c, ⟨e⟩⟩ := hd
    have := hG.full
    have := hG.faithful
    exact preservesLimitsOfShape_of_natIso (lanCompEvaluationIsoOfIso e).symm
  · let := HasZeroObject.zeroMorphismsOfZeroObject (C := A)
    refine preservesLimitsOfShape_of_isZero _ (Functor.isZero _ fun F ↦ ?_) J
    have h := G.op.isPointwiseLeftKanExtensionLeftKanExtensionUnit F d
    exact (h.isInitialOfNotEssImage hclosed hd).isZero

/-- For a continuous fully faithful functor `G` with downward closed essential image, the left
adjoint `G.sheafPullback` of restriction of sheaves (extension by zero) preserves finite limits. -/
lemma preservesFiniteLimits_sheafPullback_of_fullyFaithful [HasFiniteLimits A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsContinuous J K]
    [HasSheafify K A] :
    let := hasPointwiseLeftKanExtension_op_of_fullyFaithful hG hclosed (A := A)
    PreservesFiniteLimits (G.sheafPullback A J K) := by
  intro hLan
  have : PreservesFiniteLimits (G.op.lan : (Cᵒᵖ ⥤ A) ⥤ Dᵒᵖ ⥤ A) :=
    ⟨fun L _ _ ↦ preservesLimitsOfShape_lan_op_of_fullyFaithful hG hclosed L⟩
  have : PreservesFiniteLimits (sheafPullbackConstruction.sheafPullback G A J K) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (sheafPullbackConstruction.sheafPullbackIso G A J K).symm

end CategoryTheory.Functor
