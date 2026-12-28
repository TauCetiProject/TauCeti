/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Kan extensions along adjoints and along fully faithful functors

For `G : C ⥤ D` fully faithful, if pointwise left Kan extensions along `G.op` exist, the unit
of `G.op.lan ⊣ (whiskeringLeft _ _ _).obj G.op` is an isomorphism. Consequently, evaluating the
left Kan extension along `G.op` at an object `d` isomorphic to `G.obj c` is naturally isomorphic to
evaluation at `c`.

If the essential image is downward closed, every arrow `d ⟶ G.obj c`
has source in the essential image. Then presheaves with values in a category with an initial
object admit pointwise left Kan extensions along `G.op`. Their values outside the image are
initial.

Along a left adjoint `L ⊣ R`, every functor has a left Kan extension, given by precomposition
with `R`, since precomposition with `R` is left adjoint to precomposition with `L`. In particular
the left Kan extension along `L` preserves finite limits. Dually, along the right adjoint `R`, every
functor has a right Kan extension, given by precomposition with `L`.

## Main declarations

* `CategoryTheory.Functor.lanCompEvaluationIsoOfIso`: the isomorphism
  `G.op.lan ⋙ (evaluation Dᵒᵖ A).obj (op d) ≅ (evaluation Cᵒᵖ A).obj (op c)` induced by
  `e : G.obj c ≅ d`, with its components `lanCompEvaluationIsoOfIso_hom_app` and
  `lanCompEvaluationIsoOfIso_inv_app`.
* `CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.isInitialOfNotEssImage`
  computes the value off a downward closed image.
* `CategoryTheory.Functor.hasPointwiseLeftKanExtension_op_of_fullyFaithful` gives existence for
  a fully faithful functor with downward closed essential image.
* `CategoryTheory.Adjunction.hasLeftKanExtension` and
  `CategoryTheory.Adjunction.preservesFiniteLimits_lan`: left Kan extensions along a left adjoint
  exist and preserve finite limits, with the instances
  `CategoryTheory.Functor.hasLeftKanExtension_of_isLeftAdjoint` and
  `CategoryTheory.Functor.preservesFiniteLimits_lan_of_isLeftAdjoint`.
* `CategoryTheory.Adjunction.isRightKanExtension` and
  `CategoryTheory.Adjunction.hasRightKanExtension`: precomposition with the left adjoint is the
  right Kan extension along a right adjoint, so right Kan extensions along it exist, with the
  instance `CategoryTheory.Functor.hasRightKanExtension_of_isRightAdjoint`.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {G : C ⥤ D}

section

variable {A : Type*} [Category* A]

/-- For a fully faithful `G` along which pointwise left Kan extensions exist, evaluating the left
Kan extension along `G.op` at an object isomorphic to `G.obj c` is evaluation at `c`. -/
noncomputable def lanCompEvaluationIsoOfIso [G.Full] [G.Faithful]
    [∀ F : Cᵒᵖ ⥤ A, G.op.HasPointwiseLeftKanExtension F] {c : C} {d : D} (e : G.obj c ≅ d) :
    G.op.lan ⋙ (evaluation Dᵒᵖ A).obj (op d) ≅ (evaluation Cᵒᵖ A).obj (op c) :=
  isoWhiskerLeft G.op.lan ((evaluation Dᵒᵖ A).mapIso e.op) ≪≫
    isoWhiskerRight (asIso G.op.lanUnit).symm ((evaluation Cᵒᵖ A).obj (op c))

/-- The components of `lanCompEvaluationIsoOfIso` are `e` followed by the inverse of the unit. -/
@[simp]
lemma lanCompEvaluationIsoOfIso_hom_app [G.Full] [G.Faithful]
    [∀ F : Cᵒᵖ ⥤ A, G.op.HasPointwiseLeftKanExtension F] {c : C} {d : D} (e : G.obj c ≅ d)
    (F : Cᵒᵖ ⥤ A) :
    (lanCompEvaluationIsoOfIso e).hom.app F =
      (G.op.lan.obj F).map e.hom.op ≫ CategoryTheory.inv ((G.op.lanUnit.app F).app (op c)) := by
  simp [lanCompEvaluationIsoOfIso]

/-- The inverse of `lanCompEvaluationIsoOfIso` is the unit followed by `e.inv`. -/
@[simp]
lemma lanCompEvaluationIsoOfIso_inv_app [G.Full] [G.Faithful]
    [∀ F : Cᵒᵖ ⥤ A, G.op.HasPointwiseLeftKanExtension F] {c : C} {d : D} (e : G.obj c ≅ d)
    (F : Cᵒᵖ ⥤ A) :
    (lanCompEvaluationIsoOfIso e).inv.app F =
      (G.op.lanUnit.app F).app (op c) ≫ (G.op.lan.obj F).map e.inv.op := by
  simp [lanCompEvaluationIsoOfIso]

end

variable (hG : G.FullyFaithful) (hclosed : ∀ ⦃d : D⦄ ⦃c : C⦄, (d ⟶ G.obj c) → G.essImage d)
  {A : Type*} [Category* A]

include hclosed

/-- If the essential image of `G` is downward closed, the costructured arrow category for
`G.op` is empty at any object outside that image. -/
lemma isEmpty_costructuredArrow_op_of_not_essImage {d : D} (hd : ¬ G.essImage d) :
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

end CategoryTheory.Functor

namespace CategoryTheory

variable {C D H : Type*} [Category* C] [Category* D] [Category* H] {L : C ⥤ D} {R : D ⥤ C}

namespace Adjunction

/-- Along a left adjoint `L ⊣ R`, every functor `F : C ⥤ H` has a left Kan extension, namely
`R ⋙ F`: precomposition with `R` is left adjoint to precomposition with `L`. -/
lemma hasLeftKanExtension (adj : L ⊣ R) (F : C ⥤ H) : L.HasLeftKanExtension F :=
  (mkInitialOfLeftAdjoint _ (adj.whiskerLeft H) F).hasInitial

/-- **Right Kan extension along a right adjoint is precomposition with the left adjoint.** For an
adjunction `L ⊣ R` and a functor `F` out of the source of `R`, the functor `L ⋙ F`, with the
natural transformation `R ⋙ L ⋙ F ⟶ F` given by the counit, is the right Kan extension of `F`
along `R`. -/
lemma isRightKanExtension (adj : L ⊣ R) (F : D ⥤ H) :
    (L ⋙ F).IsRightKanExtension
      ((Functor.associator R L F).inv ≫ Functor.whiskerRight adj.counit F ≫
        F.leftUnitor.hom) :=
  ⟨⟨(mkTerminalOfRightAdjoint _ (adj.whiskerLeft H) F).ofIso <|
    CostructuredArrow.isoMk (Iso.refl _) (by ext; simp)⟩⟩

/-- Along a right adjoint `L ⊣ R`, every functor `F : D ⥤ H` has a right Kan extension, namely
`L ⋙ F`. -/
lemma hasRightKanExtension (adj : L ⊣ R) (F : D ⥤ H) : R.HasRightKanExtension F :=
  have := adj.isRightKanExtension F
  .mk (L ⋙ F) ((Functor.associator R L F).inv ≫ Functor.whiskerRight adj.counit F ≫
    F.leftUnitor.hom)

/-- Left Kan extension along a left adjoint `L ⊣ R` preserves finite limits, since it is
precomposition with `R`. -/
theorem preservesFiniteLimits_lan (adj : L ⊣ R) [HasFiniteLimits H]
    [∀ F : C ⥤ H, L.HasLeftKanExtension F] :
    PreservesFiniteLimits (L.lan : (C ⥤ H) ⥤ D ⥤ H) :=
  preservesFiniteLimits_of_natIso ((adj.whiskerLeft H).leftAdjointUniq (L.lanAdjunction H))

end Adjunction

namespace Functor

/-- Every functor has a left Kan extension along a left adjoint. -/
instance hasLeftKanExtension_of_isLeftAdjoint [L.IsLeftAdjoint] (F : C ⥤ H) :
    L.HasLeftKanExtension F :=
  (Adjunction.ofIsLeftAdjoint L).hasLeftKanExtension F

/-- Every functor has a right Kan extension along a right adjoint. -/
instance hasRightKanExtension_of_isRightAdjoint [R.IsRightAdjoint] (F : D ⥤ H) :
    R.HasRightKanExtension F :=
  (Adjunction.ofIsRightAdjoint R).hasRightKanExtension F

/-- Left Kan extension along a left adjoint preserves finite limits. -/
instance preservesFiniteLimits_lan_of_isLeftAdjoint [L.IsLeftAdjoint] [HasFiniteLimits H]
    [∀ F : C ⥤ H, L.HasLeftKanExtension F] :
    PreservesFiniteLimits (L.lan : (C ⥤ H) ⥤ D ⥤ H) :=
  (Adjunction.ofIsLeftAdjoint L).preservesFiniteLimits_lan

end Functor

end CategoryTheory
