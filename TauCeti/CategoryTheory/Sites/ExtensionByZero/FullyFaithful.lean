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

In `TauCeti.CategoryTheory.Functor.KanExtension.Adjunction` we show that for fully faithful
`G` with this property, the pointwise left Kan extension along `G.op` of a
presheaf `F : Cᵒᵖ ⥤ A` exists whenever `A` has an initial object. Its value at `op (G.obj c)` is
isomorphic to `F.obj (op c)`, and its value off the essential image is initial. If `A` has a zero
object, this extension by zero preserves limits of any shape computed pointwise in `Cᵒᵖ ⥤ A`.

For continuous `G` between sites, extension by zero followed by sheafification gives the left
adjoint `G.sheafPullback` of restriction. This functor preserves finite limits when `A` has a zero
object and finite limits and the target site admits left exact sheafification. For a lower
interval of a preorder, see `TauCeti.CategoryTheory.SheafExtensionByZero`.

## Main declarations

* `CategoryTheory.Functor.preservesLimitsOfShape_lan_op_of_fullyFaithful` and
  `CategoryTheory.Functor.preservesFiniteLimits_sheafPullback_of_fullyFaithful` give preservation
  of limits for presheaves and sheaves respectively.
* `CategoryTheory.Functor.mono_lanAdjunction_op_counit_app_of_fullyFaithful` and
  `CategoryTheory.Functor.mono_sheafAdjunctionContinuous_counit_app_of_fullyFaithful` show that the
  counit of extension by zero is a monomorphism, for presheaves and sheaves respectively.

## References

* The Stacks Project, Lemma 18.19.3 (tag 03DJ), and Section 7.25, Localization.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {G : C ⥤ D}
  (hG : G.FullyFaithful) (hclosed : ∀ ⦃d : D⦄ ⦃c : C⦄, (d ⟶ G.obj c) → G.essImage d)
  {A : Type*} [Category* A]

include hG hclosed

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

/-- For a fully faithful functor `G` with downward closed essential image, the counit of extension
by zero of presheaves is a monomorphism: it is an isomorphism on the essential image of `G`, and its
source is zero elsewhere. -/
lemma mono_lanAdjunction_op_counit_app_of_fullyFaithful (F : Dᵒᵖ ⥤ A) :
    let := hasPointwiseLeftKanExtension_op_of_fullyFaithful hG hclosed (A := A)
    Mono ((G.op.lanAdjunction A).counit.app F) := by
  intro hLan
  have := hG.full
  have := hG.faithful
  have (d : Dᵒᵖ) : Mono (((G.op.lanAdjunction A).counit.app F).app d) := by
    by_cases hd : G.essImage d.unop
    · obtain ⟨c, ⟨e⟩⟩ := hd
      have : IsIso (((G.op.lanAdjunction A).counit.app F).app (G.op.obj (op c))) :=
        IsIso.of_isIso_fac_left (G.op.lanUnit_app_app_lanAdjunction_counit_app_app F (op c))
      have := (NatTrans.isIso_app_iff_of_iso ((G.op.lanAdjunction A).counit.app F) e.op).2 this
      exact inferInstance
    · let := HasZeroObject.zeroMorphismsOfZeroObject (C := A)
      have h := G.op.isPointwiseLeftKanExtensionLeftKanExtensionUnit (G.op ⋙ F) d
      exact (h.isInitialOfNotEssImage hclosed hd).isZero.mono _
  exact NatTrans.mono_of_mono_app _

/-- For a continuous fully faithful functor `G` with downward closed essential image and left exact
sheafification on the target site, the counit of extension by zero of sheaves is a monomorphism. -/
lemma mono_sheafAdjunctionContinuous_counit_app_of_fullyFaithful
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsContinuous J K]
    [HasSheafify K A] (F : Sheaf K A) :
    let := hasPointwiseLeftKanExtension_op_of_fullyFaithful hG hclosed (A := A)
    Mono ((G.sheafAdjunctionContinuous A J K).counit.app F) := by
  intro hLan
  let adj := sheafPullbackConstruction.sheafAdjunctionContinuous G A J K
  have h : adj.counit.app F =
      (presheafToSheaf K A).map ((G.op.lanAdjunction A).counit.app F.obj) ≫
        (sheafificationAdjunction K A).counit.app F := by
    refine (Adjunction.map_restrictFullyFaithful_counit_app
      ((G.op.lanAdjunction A).comp (sheafificationAdjunction K A))
      (L := sheafPullbackConstruction.sheafPullback G A J K)
      (R := G.sheafPushforwardContinuous A J K)
      (fullyFaithfulSheafToPresheaf J A) (Functor.FullyFaithful.id _)
      (Iso.refl _) (Iso.refl _) F).trans ?_
    -- both comparison isomorphisms are identities
    exact ((Category.id_comp _).trans (eq_whisker (CategoryTheory.Functor.map_id _ _) _)).trans
      ((Category.id_comp _).trans (Adjunction.comp_counit_app _ _ _))
  have : Mono (adj.counit.app F) := by
    rw [h]
    have := mono_lanAdjunction_op_counit_app_of_fullyFaithful hG hclosed F.obj
    exact mono_comp' ((presheafToSheaf K A).map_mono _) inferInstance
  rw [← Adjunction.leftAdjointUniq_hom_app_counit _ adj]
  infer_instance

end CategoryTheory.Functor
