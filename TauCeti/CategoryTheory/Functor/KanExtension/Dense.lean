/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Left Kan extensions along dense functors

If `F : C ⥤ D` is dense and `G : D ⥤ E` preserves the left Kan extension of `F` along itself
(for instance, when `G` preserves the canonical colimits computing the density of `F`), then `G`
is the left Kan extension of `F ⋙ G` along `F` via `𝟙 (F ⋙ G)`.

If moreover `C` is small and `D` is locally small with small colimits, the restricted Yoneda
functor `D ⥤ Cᵒᵖ ⥤ Type w` of `F` is fully faithful, and the left Kan extension of `F` along
the Yoneda embedding is left adjoint to it. So `D` is a reflective subcategory of the presheaf
category `Cᵒᵖ ⥤ Type w`, and is therefore complete. This is how one sees that a locally
presentable category, which has a small dense subcategory of presentable objects, is complete.

In the same situation, every functor `G : D ⥤ E` to a locally small category that preserves
small colimits is a left adjoint. For `Z : E`, the presheaf `X ↦ (G.obj (F.obj X) ⟶ Z)` on `C`
is sent by the left Kan extension of `F` along the Yoneda embedding to an object `R` of `D`, and
the induced morphism `G.obj R ⟶ Z` is a solution set for `Z`: every morphism `G.obj Y ⟶ Z`
factors through it. The general adjoint functor theorem, applied to `G.op`, concludes.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Math. Soc.
  Lecture Note Series 189, Cambridge Univ. Press (1994), Corollary 1.28 and Theorem 1.66.
-/

public section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.IsDense

open Limits Opposite

section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- If `F : C ⥤ D` is dense and `G : D ⥤ E` preserves the left Kan extension of `F` along itself
(in particular, when `G` preserves colimits of the canonical density diagrams), then `G` is the
left Kan extension of `F ⋙ G` along `F` via `𝟙 (F ⋙ G)`. -/
lemma isLeftKanExtension_id (F : C ⥤ D) [F.IsDense] (G : D ⥤ E)
    [G.PreservesLeftKanExtension F F] :
    G.IsLeftKanExtension (𝟙 (F ⋙ G)) := by
  have := PreservesLeftKanExtension.preserves (G := G) (𝟭 D) (Functor.rightUnitor F).inv
  exact isLeftKanExtension_of_iso (Functor.leftUnitor G)
    (whiskerRight (Functor.rightUnitor F).inv G ≫ (Functor.associator F (𝟭 D) G).hom)
    (𝟙 (F ⋙ G)) (by ext m; simp)

end

section Reflective

variable {C : Type w} [SmallCategory C] {D : Type u₂} [Category.{v₂} D] [LocallySmall.{w} D]
  [HasColimitsOfSize.{w, w} D]

/-- A dense functor `F : C ⥤ D` from a small category to a locally small category with small
colimits exhibits `D` as a reflective subcategory of presheaves on `C`: the restricted Yoneda
functor `D ⥤ Cᵒᵖ ⥤ Type w` is fully faithful, with left adjoint the left Kan extension of `F`
along the Yoneda embedding. -/
noncomputable instance reflectiveRestrictedShrinkYoneda (F : C ⥤ D) [F.IsDense] :
    Reflective (Presheaf.restrictedShrinkYoneda.{w} F) where
  L := shrinkYoneda.{w}.leftKanExtension F
  adj := Presheaf.restrictedShrinkYonedaAdjunction (shrinkYoneda.{w}.leftKanExtensionUnit F)

/-- A locally small category with small colimits and a dense functor from a small category is
complete. -/
theorem hasLimitsOfSize (F : C ⥤ D) [F.IsDense] : HasLimitsOfSize.{w, w} D :=
  hasLimits_of_reflective (Presheaf.restrictedShrinkYoneda.{w} F)

/-- Left adjoint functor theorem: if a locally small category `D` with small colimits has a dense
functor `F` from a small category, then every functor from `D` to a locally small category that
preserves small colimits is a left adjoint. -/
theorem isLeftAdjoint_of_preservesColimitsOfSize (F : C ⥤ D) [F.IsDense] {E : Type u₃}
    [Category.{v₃} E] [LocallySmall.{w} E]
    (G : D ⥤ E) [PreservesColimitsOfSize.{w, w} G] : G.IsLeftAdjoint := by
  let L := shrinkYoneda.{w}.leftKanExtension F
  -- `L` is the reflector of `D` into presheaves on `C`, so its counit is an isomorphism.
  let adjF : L ⊣ Presheaf.restrictedShrinkYoneda.{w} F :=
    Presheaf.restrictedShrinkYonedaAdjunction (shrinkYoneda.{w}.leftKanExtensionUnit F)
  -- Since `G` preserves colimits, `L ⋙ G` is the Yoneda extension of `F ⋙ G`, so it is left
  -- adjoint to the restricted Yoneda functor of `F ⋙ G`.
  let α : F ⋙ G ⟶ shrinkYoneda.{w} ⋙ L ⋙ G :=
    Functor.whiskerRight (shrinkYoneda.{w}.leftKanExtensionUnit F) G
  have : IsIso α := by dsimp [α]; infer_instance
  have hα := Presheaf.isPointwiseLeftKanExtensionAlongShrinkYoneda α
  have := hα.hasPointwiseLeftKanExtension
  have : (L ⋙ G).IsLeftKanExtension α := hα.isLeftKanExtension
  let adjG : L ⋙ G ⊣ Presheaf.restrictedShrinkYoneda.{w} (F ⋙ G) :=
    Presheaf.restrictedShrinkYonedaAdjunction α
  -- The counit of `adjG` at `Z` is a solution set for `Z`: a morphism `G.obj Y ⟶ Z` factors
  -- through it via `Y ≅ L.obj (restrictedShrinkYoneda F Y)` and its transpose under `adjG`.
  have hG : SolutionSetCondition.{w} G.op := fun Z ↦ by
    refine ⟨PUnit, fun _ ↦ op (L.obj ((Presheaf.restrictedShrinkYoneda.{w} (F ⋙ G)).obj Z.unop)),
      fun _ ↦ (adjG.counit.app Z.unop).op, fun Y h ↦ ⟨PUnit.unit,
        (CategoryTheory.inv (adjF.counit.app Y.unop) ≫
          L.map (adjG.homEquiv _ _ (G.map (adjF.counit.app Y.unop) ≫ h.unop))).op, ?_⟩⟩
    apply Quiver.Hom.unop_inj
    dsimp only [unop_comp, Functor.op_map, Quiver.Hom.unop_op]
    rw [Functor.map_comp, Category.assoc, ← Functor.comp_map, ← Adjunction.homEquiv_counit,
      Equiv.symm_apply_apply, Functor.map_inv, IsIso.inv_hom_id_assoc]
  have := preservesLimitsOfSize_op G
  have := isRightAdjoint_of_preservesLimits_of_solutionSetCondition G.op hG
  exact ⟨_, ⟨(Adjunction.ofIsRightAdjoint G.op).unop⟩⟩

end Reflective

end CategoryTheory.Functor.IsDense
