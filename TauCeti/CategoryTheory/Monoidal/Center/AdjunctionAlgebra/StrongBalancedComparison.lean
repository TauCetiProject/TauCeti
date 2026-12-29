/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
import TauCeti.CategoryTheory.Monoidal.Functor.RightMod
import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
import TauCeti.CategoryTheory.Monoidal.Mod.Sides
import TauCeti.CategoryTheory.Monoidal.Mod.Tensor
import TauCeti.CategoryTheory.NatTrans.IsoLocus
import TauCeti.CategoryTheory.Preadditive.Injective.Basic
import TauCeti.CategoryTheory.Preadditive.Projective.Internal

/-!
# Strong balanced comparisons

This file upgrades a lax monoidal functor to modules once its tensorator is invertible on
objects in the image of a functor. The extension to arbitrary objects uses projective
subquotients and a two-projective presentation. It also identifies tensoring on the right in
the module category with relative tensoring by the associated bimodule.

The projective subquotient hypothesis is explicit: the usual dominance hypothesis only speaks
about simple objects and does not by itself provide this datum for every projective.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.StrongBalancedComparison

variable {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] [BraidedCategory D]
  [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : D} [MonObj A] [IsCommMonObj A]

/-- Relative tensoring by the bimodule canonically associated to a left module. -/
noncomputable abbrev rightModTensor (N : Mod D A) :=
  Bimod.rightModTensor (Mod.toBimod.obj N)

/-- The two models for tensoring a module on the right have the same underlying object. -/
theorem tensorRight_toRightMod_obj_X (M N : Mod D A) :
    (M ⊗ N).X =
      unmop ((rightModTensor N).obj ((Mod.toRightMod A).obj M)).X := by
  rfl

/-- The quotient maps for the native and right-module models of right tensoring agree. -/
theorem tensorRight_toRightMod_quotient (M N : Mod D A) :
    Mod.tensorπ M N =
      Bimod.rightModTensorπ (Mod.toBimod.obj N) ((Mod.toRightMod A).obj M) := by
  rfl

private theorem tensorRight_toRightMod_smul (M N : Mod D A) :
    ((Mod.toRightMod A).obj (M ⊗ N)).mod.smul =
      ((rightModTensor N).obj ((Mod.toRightMod A).obj M)).mod.smul := by
  apply Quiver.Hom.unmop_inj
  change (Mod.toBimod.obj (M ⊗ N)).actRight = _
  let P := Mod.toBimod.obj M
  let Q := Mod.toBimod.obj N
  let i := (Mod.toBimodTensorObjIso M N).hom
  apply (cancel_epi (Mod.tensorπ M N ▷ A)).1
  have hi := Mod.tensorπ_toBimodTensorObjIso_hom_hom M N
  have hwi : Mod.tensorπ M N ▷ A = (Bimod.tensorπ P Q ▷ A) ≫ i.hom ▷ A := by
    rw [← comp_whiskerRight]
    exact congrArg (fun f ↦ f ▷ A) hi.symm
  calc
    _ = Bimod.tensorπ P Q ▷ A ≫ (i.hom ▷ A) ≫
        (Mod.toBimod.obj (M ⊗ N)).actRight := by rw [hwi, Category.assoc]
    _ = (Bimod.tensorπ P Q ▷ A ≫ (P ⊗ Q).actRight) ≫ i.hom := by
      rw [Category.assoc]
      exact congrArg (fun f ↦ Bimod.tensorπ P Q ▷ A ≫ f) i.right_act_hom.symm
    _ = (α_ M.X N.X A).hom ≫ M.X ◁ Q.actRight ≫ Mod.tensorπ M N := by
      refine (congrArg (fun f ↦ f ≫ i.hom)
        (Bimod.tensorπ_whiskerRight_actRight P Q)).trans ?_
      rw [Category.assoc, Category.assoc]
      exact congrArg (fun f ↦ (α_ M.X N.X A).hom ≫ M.X ◁ Q.actRight ≫ f) hi
    _ = _ := by
      exact (Bimod.rightModTensorπ_whiskerRight_smul Q
        ((Mod.toRightMod A).obj M)).symm

/-- Tensoring on the right in `Mod D A`, transported by `Mod.toRightMod`, is relative
tensoring by the associated bimodule. Its components are the identity on the common quotient. -/
noncomputable def tensorRightToRightModIso (N : Mod D A) :
    MonoidalCategory.tensorRight N ⋙ Mod.toRightMod A ≅
      Mod.toRightMod A ⋙ rightModTensor N :=
  NatIso.ofComponents
    (fun M ↦ Mod.isoOfSmulEq _ _ (tensorRight_toRightMod_smul M N)) (by
      intro M M' f
      ext
      apply Quiver.Hom.unmop_inj
      change (f ▷ N).hom ≫ 𝟙 _ =
        𝟙 _ ≫ ((rightModTensor N).map
          ((Mod.toRightMod A).map f)).hom.unmop
      have h : (f ▷ N).hom =
          ((rightModTensor N).map
            ((Mod.toRightMod A).map f)).hom.unmop := by
        apply Mod.tensor_hom_ext
        have h₁ := Mod.tensorπ_whiskerRight_hom f N
        have h₂ := Bimod.rightModTensorπ_map_hom
          (Mod.toBimod.obj N) ((Mod.toRightMod A).map f)
        rw [← tensorRight_toRightMod_quotient M N,
          ← tensorRight_toRightMod_quotient M' N] at h₂
        exact h₁.trans h₂.symm
      with_unfolding_all
        simpa only [Category.comp_id, Category.id_comp] using h)

/-- Preservation of coequalizers by the associated right-module tensor product transfers to
native right tensoring in `Mod D A`. -/
theorem tensorRight_preservesCoequalizers_of_rightModTensor (N : Mod D A)
    [PreservesColimitsOfShape WalkingParallelPair (rightModTensor N)] :
    PreservesColimitsOfShape WalkingParallelPair
      (MonoidalCategory.tensorRight N) := by
  have : (Mod.toRightMod A).IsEquivalence := (Mod.rightModEquivalence A).isEquivalence_functor
  have : PreservesColimitsOfShape WalkingParallelPair
      (MonoidalCategory.tensorRight N ⋙ Mod.toRightMod A) :=
    preservesColimitsOfShape_of_natIso (tensorRightToRightModIso N).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (MonoidalCategory.tensorRight N) (Mod.toRightMod A)

end CategoryTheory.StrongBalancedComparison

namespace CategoryTheory.Functor.LaxMonoidal

variable {B : Type u₁} {C : Type u₂} {D : Type u₃}
  [Category.{v₁} B] [Category.{v₂} C] [Abelian C] [EnoughProjectives C]
  [Category.{v₃} D] [MonoidalCategory C] [MonoidalCategory D]

private def tensoratorOnFirst (L : C ⥤ D) [L.LaxMonoidal] (Y : C) :
    L ⋙ tensorRight (L.obj Y) ⟶ tensorRight Y ⋙ L where
  app X := μ L X Y
  naturality _ _ f := μ_natural_left L f Y

/-- If every projective is injective and is a subquotient of an object in the image of `F`,
invertibility of the tensorator on that image extends to all objects. -/
theorem isIso_μ_of_projective_subquotients (F : B ⥤ C) (L : C ⥤ D) [L.LaxMonoidal]
    [PreservesColimitsOfShape WalkingParallelPair L]
    [∀ Y : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight Y)]
    [∀ Y : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.obj Y))]
    (hPI : ∀ P : C, Projective P → Injective P)
    (hDom : ∀ P : C, Projective P →
      ∃ (Z : B) (S : C) (i : S ⟶ F.obj Z) (p : S ⟶ P), Mono i ∧ Epi p)
    (hFree : ∀ Z Y, IsIso (μ L (F.obj Z) Y)) (X Y : C) :
    IsIso (μ L X Y) := by
  let τ := tensoratorOnFirst L Y
  have hProj (P : C) (hP : Projective P) : IsIso (τ.app P) := by
    obtain ⟨Z, S, i, p, hi, hp⟩ := hDom P hP
    have := hPI P hP
    let j := Projective.factorThru (𝟙 P) p ≫ i
    let r := Injective.factorThru p i
    have hjr : j ≫ r = 𝟙 P := by
      simp [j, r, Projective.factorThru_comp]
    exact (τ.isoLocus).prop_of_retract
      (⟨j, r, hjr⟩ : Retract P (F.obj Z)) (hFree Z Y)
  have : IsIso τ := TauCeti.isIso_of_forall_isColimit_cokernelCofork τ (by
    intro W
    obtain ⟨p⟩ := EnoughProjectives.presentation W
    obtain ⟨r⟩ := EnoughProjectives.presentation (Limits.kernel p.f)
    let k := r.f ≫ Limits.kernel.ι p.f
    have hk : k ≫ p.f = 0 := by simp [k]
    exact ⟨r.p, p.p, k, p.f, hk, hProj _ inferInstance, hProj _ inferInstance,
      ⟨isCokernelEpiComp
        (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel p.f)) r.f rfl⟩⟩)
  exact inferInstanceAs (IsIso (τ.app X))

section Modules

variable [BraidedCategory D] [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : D} [MonObj A] [IsCommMonObj A]

/-- Upgrade the given lax monoidal lift to modules without changing its functor or comparison
maps. The free-image comparison and the fixed right-bimodule preservation are inputs. -/
@[instance_reducible]
noncomputable def monoidalOfProjectiveSubquotients
    (F : B ⥤ C) (L : C ⥤ Mod D A) [L.LaxMonoidal]
    [PreservesColimitsOfShape WalkingParallelPair L]
    [∀ Y : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight Y)]
    [∀ Y : C, PreservesColimitsOfShape WalkingParallelPair
      (StrongBalancedComparison.rightModTensor (L.obj Y))]
    [IsIso (ε L)]
    (hPI : ∀ P : C, Projective P → Injective P)
    (hDom : ∀ P : C, Projective P →
      ∃ (Z : B) (S : C) (i : S ⟶ F.obj Z) (p : S ⟶ P), Mono i ∧ Epi p)
    (hFree : ∀ Z Y, IsIso (μ L (F.obj Z) Y)) : L.Monoidal := by
  letI (Y : C) : PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (L.obj Y)) :=
    StrongBalancedComparison.tensorRight_preservesCoequalizers_of_rightModTensor (L.obj Y)
  letI (X Y : C) : IsIso (μ L X Y) :=
    isIso_μ_of_projective_subquotients F L hPI hDom hFree X Y
  exact Functor.Monoidal.ofLaxMonoidal (F := L)

end Modules

end CategoryTheory.Functor.LaxMonoidal
