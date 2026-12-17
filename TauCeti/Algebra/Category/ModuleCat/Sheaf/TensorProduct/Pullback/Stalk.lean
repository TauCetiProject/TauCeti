/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk

/-!
# Strong symmetric monoidal pullback

For an arbitrary morphism of ringed spaces, the canonical oplax tensor comparison for pullback
of sheaves of modules is an isomorphism (Stacks Project, Tag 01CD, the ringed-space form of
Tag 03EL for ringed topoi). On stalks the comparison is the standard equivalence distributing
extension of scalars over tensor products.

The inverse tensor and unit comparisons make pullback strong symmetric monoidal. Composition
coherence for these structures is developed in `Pullback/Composition.lean`.

* `SheafOfModules.pullback_δ_stalk` computes the linear stalk map of the tensor comparison.
* `SheafOfModules.isIso_pullback_δ` and `SheafOfModules.pullbackBraided` give invertibility
  of the comparison and the strong symmetric monoidal structure.
-/

public section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open TopCat.Presheaf (stalk germ exists_germ_eq exists_le_germ_eq germ_res_apply)
open TauCeti.SheafOfModules (ringCatSheaf stalkAlgebra pullbackUnitApp pullbackStalkEquiv
  pullbackStalkEquiv_tmul_germ tensorStalkEquivMonoidal
  tensorStalkEquivMonoidal_symm_tmul_germ)
open scoped TensorProduct

universe u

noncomputable section

namespace SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))
  [(pushforward.{u} φ).IsRightAdjoint]

section TensorComparison

variable (M N : SheafOfModules.{u} (ringCatSheaf 𝒪X))

/-- On two germs represented over the same open, the stalk map of the tensor comparison
sends the pullback of their tensor to the tensor of their pullbacks. -/
private lemma pullback_δ_stalk_one_tmul_germ (y : Y) (U : Opens X) (hy : f y ∈ U)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    letI := stalkAlgebra φ y
    let x := germ M.val.presheaf U (f y) hy m
    let z := germ N.val.presheaf U (f y) hy n
    PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
      (Functor.OplaxMonoidal.δ (pullback φ) M N).val
      (pullbackStalkEquiv φ (M ⊗ N) y
        (1 ⊗ₜ (tensorStalkEquivMonoidal 𝒪X M N (f y)).symm (x ⊗ₜ z))) =
      (tensorStalkEquivMonoidal 𝒪Y ((pullback φ).obj M) ((pullback φ).obj N) y).symm
        (pullbackStalkEquiv φ M y (1 ⊗ₜ x) ⊗ₜ pullbackStalkEquiv φ N y (1 ⊗ₜ z)) := by
  let := stalkAlgebra φ y
  let B : Type u := ↑(stalk 𝒪Y.obj y)
  let V := (Opens.map f).obj U
  let d := Functor.OplaxMonoidal.δ (pullback φ) M N
  let t := (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf 𝒪X)) M N).app
    (op U) (m ⊗ₜ[𝒪X.obj.obj (op U)] n)
  have h (G : SheafOfModules.{u} (ringCatSheaf 𝒪X)) (g : G.val.obj (op U)) :=
    (pullbackStalkEquiv_tmul_germ φ G y 1 U hy g).trans (one_smul B _)
  -- First pull back the germ of the tensor of sections.
  have ht := congrArg (fun z ↦ pullbackStalkEquiv φ (M ⊗ N) y (1 ⊗ₜ z))
    (tensorStalkEquivMonoidal_symm_tmul_germ 𝒪X M N (f y) U hy m n)
  refine (congrArg (PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y d.val)
    (ht.trans (h (M ⊗ N) t))).trans ?_
  -- Apply the comparison on sections, then separate the two germs.
  refine (PresheafOfModules.stalkMapCommRing_germ (S := 𝒪Y.obj) y d.val V hy
    (pullbackUnitApp φ (M ⊗ N) U t)).trans ?_
  let P := (pullback φ).obj M
  let Q := (pullback φ).obj N
  refine (congrArg (germ (P ⊗ Q).val.presheaf V y hy)
    (pullback_δ_app_unit_tmul φ M N (op U) m n)).trans ?_
  refine (tensorStalkEquivMonoidal_symm_tmul_germ 𝒪Y P Q y V hy
    (pullbackUnitApp φ M U m) (pullbackUnitApp φ N U n)).symm.trans ?_
  exact congrArg (tensorStalkEquivMonoidal 𝒪Y P Q y).symm
    (congrArg₂ (TensorProduct.tmul B) (h M m) (h N n)).symm

/-- On stalks, the tensor comparison for pullback acts by distributing scalar extension
over the tensor product, using the canonical pullback and tensor stalk equivalences. -/
theorem pullback_δ_stalk (y : Y) :
    letI := stalkAlgebra φ y
    (PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
      (Functor.OplaxMonoidal.δ (pullback φ) M N).val).comp
        ((tensorStalkEquivMonoidal 𝒪X M N (f y)).symm.baseChange _ _ ≪≫ₗ
          pullbackStalkEquiv φ (M ⊗ N) y).toLinearMap =
      (TensorProduct.AlgebraTensorModule.distribBaseChange _ _ _ _ ≪≫ₗ
        TensorProduct.congr (pullbackStalkEquiv φ M y) (pullbackStalkEquiv φ N y) ≪≫ₗ
          (tensorStalkEquivMonoidal 𝒪Y ((pullback φ).obj M)
            ((pullback φ).obj N) y).symm).toLinearMap := by
  let := stalkAlgebra φ y
  let A : Type u := ↑(stalk 𝒪X.obj (f y))
  let B : Type u := ↑(stalk 𝒪Y.obj y)
  let T : Type u := ↑(stalk ((pullback φ).obj M ⊗ (pullback φ).obj N).val.presheaf y)
  -- Restriction of scalars acts through the ring map by definition.
  let : Module A T := Module.compHom T (algebraMap A B)
  let : IsScalarTower A B T := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  -- Scalar extension is generated by tensors with coefficient one.
  apply (LinearMap.liftBaseChangeEquiv B).symm.injective
  apply TensorProduct.ext'
  intro m n
  -- Represent both germs on a common open.
  obtain ⟨U, hy, m, rfl⟩ := exists_germ_eq M.val.presheaf m
  obtain ⟨V, hVU, hyV, n, rfl⟩ := exists_le_germ_eq N.val.presheaf n hy
  rw [← germ_res_apply M.val.presheaf (homOfLE hVU) (f y) hyV m]
  let x := germ M.val.presheaf V (f y) hyV (M.val.map (homOfLE hVU).op m)
  let z := germ N.val.presheaf V (f y) hyV n
  let e := (tensorStalkEquivMonoidal 𝒪X M N (f y)).symm
  let d := PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
    (Functor.OplaxMonoidal.δ (pullback φ) M N).val
  let β := (tensorStalkEquivMonoidal 𝒪Y ((pullback φ).obj M) ((pullback φ).obj N) y).symm
  -- Evaluate both sides at the generator and use the pure tensor formulas for the
  -- two scalar extension maps.
  refine (LinearMap.liftBaseChangeEquiv_symm_apply B _ (x ⊗ₜ[A] z)).trans ?_
  refine Eq.trans ?_ (LinearMap.liftBaseChangeEquiv_symm_apply B _ (x ⊗ₜ[A] z)).symm
  refine (congrArg (fun v ↦ d (pullbackStalkEquiv φ (M ⊗ N) y v))
    (LinearEquiv.baseChange_tmul A B _ _ (e := e) 1 (x ⊗ₜ[A] z))).trans ?_
  refine (pullback_δ_stalk_one_tmul_germ φ M N y V hyV (M.val.map (homOfLE hVU).op m) n).trans ?_
  let p := pullbackStalkEquiv φ M y
  let q := pullbackStalkEquiv φ N y
  have h := TensorProduct.AlgebraTensorModule.distribBaseChange_tmul A B x z 1
  exact congrArg β ((congrArg (TensorProduct.congr p q) h).trans
    (TensorProduct.congr_tmul p q _ _)).symm

/-- The canonical tensor comparison for pullback of arbitrary sheaves of modules along a
morphism of ringed spaces is an isomorphism. -/
instance isIso_pullback_δ :
    IsIso (Functor.OplaxMonoidal.δ (pullback φ) M N) := by
  apply (isIso_iff_forall_bijective_stalkMap (R := ringCatSheaf 𝒪Y) _).mpr
  intro y
  let := stalkAlgebra φ y
  let e := (tensorStalkEquivMonoidal 𝒪X M N (f y)).symm.baseChange _ _ ≪≫ₗ
    pullbackStalkEquiv φ (M ⊗ N) y
  let d := PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
    (Functor.OplaxMonoidal.δ (pullback φ) M N).val
  have hb : Function.Bijective d := by
    apply (EquivLike.bijective_comp e d).mp
    have h := congrArg DFunLike.coe (pullback_δ_stalk φ M N y)
    dsimp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap] at h
    rw [h]
    exact LinearEquiv.bijective _
  rw [PresheafOfModules.coe_stalkMapCommRing] at hb
  exact hb

end TensorComparison

/-- Pullback along a morphism of ringed spaces is strong symmetric monoidal, with its tensor
and unit maps inverse to the canonical oplax comparisons. -/
instance pullbackBraided : (pullback.{u} φ).Braided := by
  have : IsIso (Functor.OplaxMonoidal.η (pullback.{u} φ)) := by
    rw [pullback_η φ]
    infer_instance
  letI : (pullback.{u} φ).Monoidal := Functor.Monoidal.ofOplaxMonoidal _
  exact (pullbackPushforwardAdjunction φ).leftAdjointBraided

/-- The unit comparison for strong monoidal pullback is the inverse of the canonical map
from the pullback of the structure sheaf to the structure sheaf. -/
@[simp]
theorem pullback_ε :
    Functor.LaxMonoidal.ε (pullback.{u} φ) = inv (pullbackObjUnitToUnit φ) := by
  simp only [← Functor.Monoidal.inv_η, pullback_η]

end SheafOfModules
