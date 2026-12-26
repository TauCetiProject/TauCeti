/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.HomCongr
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic

/-!
# Tensor products of rational difference connections

The tensor connection on the tensor product of bundles acts by the tensor of the
connection isomorphisms in generic fibres. The generic fibre comparison with the
tensor of Frobenius modules uses monoidality of pullback to the generic point.
It carries the componentwise semilinear action to the action of the tensor connection.
Regular and rational horizontal maps both give monoidal categories. Forgetting the
connection, passing to rational maps and taking the generic difference module are
monoidal functors. For the natural tensor comparison use `Functor.Monoidal.μNatIso`
on `genericFiberFunctor σ`.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5 for the q-connection convention.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    (E F : RationalDifferenceConnection σ)

/-- Tensor the bundle models and their rational connection isomorphisms. -/
-- Exposed so that the underlying bundle reduces in the dependent comparison maps.
@[expose]
def tensor : RationalDifferenceConnection σ :=
  mk (E.bundle ⊗ F.bundle) ((μIso (genericFiber X) E.bundle F.bundle).symm ≪≫
    (E.connectionIso ⊗ᵢ F.connectionIso) ≪≫
    μIso (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X) E.bundle F.bundle)

@[simp] theorem tensor_bundle : (E.tensor F).bundle = E.bundle ⊗ F.bundle := rfl

/-- The rational isomorphism in the tensor model, in generic fiber coordinates. -/
@[simp]
theorem tensor_connectionIso :
    (E.tensor F).connectionIso = (μIso (genericFiber X) E.bundle F.bundle).symm ≪≫
      (E.connectionIso ⊗ᵢ F.connectionIso) ≪≫
      μIso (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X) E.bundle F.bundle :=
  mk_connectionIso _ _

variable {E F} {E' F' : RationalDifferenceConnection σ}

/-- The tensor of two regular horizontal maps. -/
def tensorHom (f : E ⟶ E') (g : F ⟶ F') : E.tensor F ⟶ E'.tensor F' :=
  homMk ((forgetBundle σ).map f ⊗ₘ (forgetBundle σ).map g) (by
    let P := FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X
    simp only [tensor_connectionIso, Iso.trans_hom, Iso.symm_hom, μIso_inv, tensorIso_hom,
      μIso_hom]
    -- Identify the bundles of the tensor models with the tensors in the forgetful functor.
    erw [Category.assoc, Category.assoc, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc,
      comm, comm, ← tensorHom_comp_tensorHom_assoc]
    exact congrArg (fun h ↦ δ (genericFiber X) E.bundle F.bundle ≫
      (E.connectionIso.hom ⊗ₘ F.connectionIso.hom) ≫ h)
      (μ_natural P ((forgetBundle σ).map f) ((forgetBundle σ).map g)))

variable (E F)

/-- The tensor comparison on generic fibers intertwines the semilinear operators. -/
def tensorFrobeniusIso :
    E.toFrobeniusModule.obj ⊗ F.toFrobeniusModule.obj ≅ (E.tensor F).toFrobeniusModule.obj :=
  FrobeniusModuleCat.isoMk
    ((finiteProjectiveModules _).ι.mapIso (μIso (genericFiber X) E.bundle F.bundle)) (by
      rw [FrobeniusModuleCat.tensor_linearization_hom, Functor.mapIso_hom, μIso_hom,
        ObjectProperty.ι_map]
      apply (cancel_epi (μ (ModuleCat.extendScalars σ.hom.functionFieldMap.hom)
        ((genericFiber X).obj E.bundle).obj ((genericFiber X).obj F.bundle).obj)).mp
      -- The linearizations of toFrobeniusModule reduce to genericLinearization.
      -- Their carriers are definitionally the underlying generic fibers.
      change _ ≫ _ ≫ (E.tensor F).genericLinearization.hom =
        _ ≫ (_ ≫ (E.genericLinearization.hom ⊗ₘ F.genericLinearization.hom)) ≫ _
      simp only [genericLinearization_hom, tensor_connectionIso, Iso.trans_inv, Iso.symm_inv,
        tensorIso_inv, μIso_inv, μIso_hom, ObjectProperty.FullSubcategory.comp_hom,
        Category.assoc]
      -- Work in ModuleCat, unfolding the carriers of the finite projective modules.
      conv_rhs => erw [Category.assoc, μ_δ_assoc]
      erw [genericFiberPullbackIso_tensor_assoc]
      let P := FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X
      have h := congrArg (fun f ↦ f.hom) (μ_δ P E.bundle F.bundle)
      simp only [ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.FullSubcategory.id_hom] at h
      erw [← Category.assoc (μ P E.bundle F.bundle).hom, h, Category.id_comp]
      exact tensorHom_comp_tensorHom_assoc (genericFiberPullbackIso σ.hom E.bundle).hom
        (genericFiberPullbackIso σ.hom F.bundle).hom E.connectionIso.inv.hom
        F.connectionIso.inv.hom (μ (genericFiber X) E.bundle F.bundle).hom)

@[simp] theorem tensorFrobeniusIso_hom_hom_f :
    (E.tensorFrobeniusIso F).hom.hom.f = (μ (genericFiber X) E.bundle F.bundle).hom := by
  unfold tensorFrobeniusIso
  exact FrobeniusModuleCat.isoMk_hom_hom_f _ _

@[simp] theorem tensorFrobeniusIso_inv_hom_f :
    (E.tensorFrobeniusIso F).inv.hom.f = (δ (genericFiber X) E.bundle F.bundle).hom := by
  unfold tensorFrobeniusIso
  exact FrobeniusModuleCat.isoMk_inv_hom_f _ _

/-- Frobenius acts componentwise on pure tensors in the generic fiber. -/
theorem tensor_frobenius_tmul (v : ((genericFiber X).obj E.bundle).obj)
    (w : ((genericFiber X).obj F.bundle).obj) :
    (E.tensor F).toFrobeniusModule.obj.frobenius
      ((μ (genericFiber X) E.bundle F.bundle).hom.hom (v ⊗ₜ[X.functionField] w)) =
    (μ (genericFiber X) E.bundle F.bundle).hom.hom
      (E.toFrobeniusModule.obj.frobenius v ⊗ₜ[X.functionField]
        F.toFrobeniusModule.obj.frobenius w) := by
  have h := FrobeniusModuleCat.map_frobenius (E.tensorFrobeniusIso F).hom
    (v ⊗ₜ[X.functionField] w)
  -- Unfold the carriers of the tensor and individual Frobenius modules to generic fibers.
  erw [FrobeniusModuleCat.tensor_frobenius_tmul, tensorFrobeniusIso_hom_hom_f] at h
  exact h.symm

variable {E F}

variable (σ) in
/-- The unit connection identifies the two generic fibers of the trivial line. -/
@[expose]
def tensorUnit : RationalDifferenceConnection σ :=
  mk (𝟙_ _) ((εIso (genericFiber X)).symm ≪≫
    εIso (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X))

@[simp] theorem tensorUnit_connectionIso :
    (tensorUnit σ).connectionIso = (εIso (genericFiber X)).symm ≪≫
      εIso (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X) :=
  mk_connectionIso _ _

variable (E F)

section Coherence

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (P Q : C ⥤ D) [P.Monoidal] [Q.Monoidal] {U V W : C}
    (a : P.obj U ≅ Q.obj U) (b : P.obj V ≅ Q.obj V) (c : P.obj W ≅ Q.obj W)

private def pairIso : P.obj (U ⊗ V) ≅ Q.obj (U ⊗ V) :=
  (μIso P U V).symm ≪≫ (a ⊗ᵢ b) ≪≫ μIso Q U V

private theorem assoc_comm :
    P.map (α_ U V W).hom ≫ (pairIso P Q a (pairIso P Q b c)).hom =
      (pairIso P Q (pairIso P Q a b) c).hom ≫ Q.map (α_ U V W).hom := by
  simp only [pairIso, Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom,
    tensorIso_hom, map_associator, Category.assoc, μ_δ_assoc]
  rw [whiskerLeft_comp_tensorHom_assoc, μ_δ_assoc, tensorHom_comp_whiskerRight_assoc,
    Category.assoc, Category.assoc, μ_δ, Category.comp_id,
    ← whiskerRight_comp_tensorHom_assoc, ← tensorHom_comp_whiskerLeft_assoc,
    associator_naturality_assoc]

private theorem left_comm :
    P.map (λ_ U).hom ≫ a.hom =
      (pairIso P Q ((εIso P).symm ≪≫ εIso Q) a).hom ≫ Q.map (λ_ U).hom := by
  simp only [pairIso, Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom, εIso_inv, εIso_hom,
    tensorIso_hom, map_leftUnitor, Category.assoc, μ_δ_assoc]
  rw [tensorHom_comp_whiskerRight_assoc, Category.assoc, ε_η, Category.comp_id,
    tensorHom_def, Category.assoc, leftUnitor_naturality]

private theorem right_comm :
    P.map (ρ_ U).hom ≫ a.hom =
      (pairIso P Q a ((εIso P).symm ≪≫ εIso Q)).hom ≫ Q.map (ρ_ U).hom := by
  simp only [pairIso, Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom, εIso_inv, εIso_hom,
    tensorIso_hom, map_rightUnitor, Category.assoc, μ_δ_assoc]
  rw [tensorHom_comp_whiskerLeft_assoc, Category.assoc, ε_η, Category.comp_id,
    tensorHom_def', Category.assoc, rightUnitor_naturality]

end Coherence

instance : MonoidalCategoryStruct (RationalDifferenceConnection σ) where
  tensorObj := tensor
  tensorHom := tensorHom
  whiskerLeft E _ _ g := tensorHom (𝟙 E) g
  whiskerRight f F := tensorHom f (𝟙 F)
  tensorUnit := tensorUnit σ
  associator E F G := isoMk (α_ E.bundle F.bundle G.bundle) (by
    simp only [tensor_connectionIso]
    exact assoc_comm (genericFiber X) (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)
      E.connectionIso F.connectionIso G.connectionIso)
  leftUnitor E := isoMk (λ_ E.bundle) (by
    simp only [tensor_connectionIso, tensorUnit_connectionIso]
    exact left_comm (genericFiber X) (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)
      E.connectionIso)
  rightUnitor E := isoMk (ρ_ E.bundle) (by
    simp only [tensor_connectionIso, tensorUnit_connectionIso]
    exact right_comm (genericFiber X) (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)
      E.connectionIso)

@[simp] theorem tensorObj_bundle : (E ⊗ F).bundle = E.bundle ⊗ F.bundle := rfl
@[simp] theorem unit_bundle : (𝟙_ (RationalDifferenceConnection σ)).bundle = 𝟙_ _ := rfl

variable {E F}

@[simp] theorem tensorHom_hom_hom (f : E ⟶ E') (g : F ⟶ F') :
    (f ⊗ₘ g).hom.hom = f.hom.hom ⊗ₘ g.hom.hom := by
  change (tensorHom f g).hom.hom = _
  unfold tensorHom
  exact homMk_hom_hom _ _

variable (σ) in
/-- The bundle functor preserves tensor, unit and coherence maps on the nose. -/
def forgetData : Monoidal.InducingFunctorData (forgetBundle σ) where
  -- The identity comparisons here have endpoints that coincide after reducing
  -- forgetBundle on tensor products and the unit, hence the use of erw.
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  tensorHom_eq f g := by
    erw [Category.id_comp, Category.comp_id]
    exact tensorHom_hom_hom f g
  whiskerLeft_eq E _ _ g := by
    change (forgetBundle σ).map (𝟙 E ⊗ₘ g) = _
    erw [Category.id_comp, Category.comp_id, ← id_tensorHom, ← CategoryTheory.Functor.map_id]
    exact tensorHom_hom_hom _ _
  whiskerRight_eq f F := by
    change (forgetBundle σ).map (f ⊗ₘ 𝟙 F) = _
    erw [Category.id_comp, Category.comp_id, ← tensorHom_id, ← CategoryTheory.Functor.map_id]
    exact tensorHom_hom_hom _ _
  associator_eq E F G := by
    erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
      Iso.symm_hom, tensorIso_hom, id_tensorHom_id, id_tensorHom_id, Category.id_comp,
      Category.comp_id]
    exact isoMk_hom_hom_hom _ _
  leftUnitor_eq E := by
    erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.symm_hom,
      id_tensorHom_id, Category.id_comp]
    exact isoMk_hom_hom_hom _ _
  rightUnitor_eq E := by
    erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.symm_hom,
      id_tensorHom_id, Category.id_comp]
    exact isoMk_hom_hom_hom _ _

/-- The monoidal structure on connections with regular horizontal maps. -/
instance : MonoidalCategory (RationalDifferenceConnection σ) :=
  Monoidal.induced (forgetBundle σ) (forgetData σ)

instance : (forgetBundle σ).Monoidal :=
  Monoidal.fromInducedMonoidal (forgetBundle σ) (forgetData σ)

variable (σ) in
/-- The generic fiber of the unit connection has the standard semilinear action. -/
def unitFrobeniusIso :
    𝟙_ (FrobeniusModuleCat σ.hom.functionFieldMap.hom) ≅
      (tensorUnit σ).toFrobeniusModule.obj :=
  FrobeniusModuleCat.isoMk
    ((finiteProjectiveModules _).ι.mapIso (εIso (genericFiber X))) (by
      rw [FrobeniusModuleCat.tensorUnit_linearization_hom, Functor.mapIso_hom,
        εIso_hom, ObjectProperty.ι_map]
      apply (cancel_epi (ε (ModuleCat.extendScalars σ.hom.functionFieldMap.hom))).mp
      -- The unit linearization reduces to genericLinearization on the generic fiber.
      change _ ≫ _ ≫ (tensorUnit σ).genericLinearization.hom = _
      simp only [genericLinearization_hom, tensorUnit_connectionIso, Iso.trans_inv,
        Iso.symm_inv, εIso_inv, εIso_hom, ObjectProperty.FullSubcategory.comp_hom]
      erw [ε_η_assoc, genericFiberPullbackIso_unit_assoc]
      let P := FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X
      have h := congrArg (fun f ↦ f.hom) (ε_η P)
      simp only [ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.FullSubcategory.id_hom] at h
      erw [← Category.assoc, h, Category.id_comp])

namespace WithRationalHom

variable (σ) in
/-- The unit comparison in finite projective Frobenius modules. -/
def unitComparison :
    𝟙_ _ ≅ (genericFiberFunctor σ).obj ((toWithRationalHom σ).obj (tensorUnit σ)) :=
  (FrobeniusModuleCat.isFiniteProjective _).isoMk (unitFrobeniusIso σ)

/-- The tensor comparison in the target category of the generic fiber equivalence. -/
def tensorComparison (A B : WithRationalHom σ) :
    (genericFiberFunctor σ).obj A ⊗ (genericFiberFunctor σ).obj B ≅
      (genericFiberFunctor σ).obj ((toWithRationalHom σ).obj (A.tensor B)) :=
  (FrobeniusModuleCat.isFiniteProjective _).isoMk (A.tensorFrobeniusIso B)

instance : MonoidalCategoryStruct (WithRationalHom σ) where
  tensorObj A B := (toWithRationalHom σ).obj (A.tensor B)
  tensorUnit := (toWithRationalHom σ).obj (tensorUnit σ)
  tensorHom f g := InducedCategory.homMk
    ((tensorComparison _ _).homCongr (tensorComparison _ _) (f.hom ⊗ₘ g.hom))
  whiskerLeft A _ _ g := InducedCategory.homMk
    ((tensorComparison _ _).homCongr (tensorComparison _ _) (A.toFrobeniusModule ◁ g.hom))
  whiskerRight f B := InducedCategory.homMk
    ((tensorComparison _ _).homCongr (tensorComparison _ _) (f.hom ▷ B.toFrobeniusModule))
  associator A B C := InducedCategory.isoMk <|
    (tensorComparison ((toWithRationalHom σ).obj (A.tensor B)) C).symm ≪≫
      ((tensorComparison A B).symm ⊗ᵢ .refl _) ≪≫
      α_ A.toFrobeniusModule B.toFrobeniusModule C.toFrobeniusModule ≪≫
      (.refl _ ⊗ᵢ tensorComparison B C) ≪≫
        tensorComparison A ((toWithRationalHom σ).obj (B.tensor C))
  leftUnitor A := InducedCategory.isoMk <|
    (tensorComparison ((toWithRationalHom σ).obj (tensorUnit σ)) A).symm ≪≫
      ((unitComparison σ).symm ⊗ᵢ .refl _) ≪≫ λ_ A.toFrobeniusModule
  rightUnitor A := InducedCategory.isoMk <|
    (tensorComparison A ((toWithRationalHom σ).obj (tensorUnit σ))).symm ≪≫
      (.refl _ ⊗ᵢ (unitComparison σ).symm) ≪≫ ρ_ A.toFrobeniusModule

variable (σ) in
/-- Tensor rational maps by conjugation through the generic fiber comparison. -/
def genericFiberData : Monoidal.InducingFunctorData (genericFiberFunctor σ) where
  μIso := tensorComparison
  εIso := unitComparison σ
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  associator_eq _ _ _ := by simp only [Iso.trans_hom, Category.assoc]; rfl
  leftUnitor_eq _ := by simp only [Iso.trans_hom, Category.assoc]; rfl
  rightUnitor_eq _ := by simp only [Iso.trans_hom, Category.assoc]; rfl

/-- The monoidal structure on connections with rational horizontal maps. -/
instance : MonoidalCategory (WithRationalHom σ) :=
  Monoidal.induced (genericFiberFunctor σ) (genericFiberData σ)

/-- Generic fiber preserves tensor products and the unit of rational connections. -/
instance : (genericFiberFunctor σ).Monoidal :=
  Monoidal.fromInducedMonoidal (genericFiberFunctor σ) (genericFiberData σ)

variable {A B C D : WithRationalHom σ}

@[simp] theorem μ_genericFiberFunctor (A B : WithRationalHom σ) :
    μ (genericFiberFunctor σ) A B = (tensorComparison A B).hom := (rfl)

@[simp] theorem δ_genericFiberFunctor (A B : WithRationalHom σ) :
    δ (genericFiberFunctor σ) A B = (tensorComparison A B).inv := (rfl)

@[simp] theorem ε_genericFiberFunctor :
    ε (genericFiberFunctor σ) = (unitComparison σ).hom := (rfl)

@[simp] theorem η_genericFiberFunctor :
    η (genericFiberFunctor σ) = (unitComparison σ).inv := (rfl)

variable (σ) in
-- Forget finite projectivity and the Frobenius. The underlying map is fiberMap.hom.
private abbrev underlying :=
  genericFiberFunctor σ ⋙ (FrobeniusModuleCat.isFiniteProjective _).ι ⋙
    FrobeniusModuleCat.forget σ.hom.functionFieldMap.hom

private theorem underlying_μ (A B : WithRationalHom σ) :
    μ (underlying σ) A B = (μ (genericFiber X) A.bundle B.bundle).hom := by
  simp only [underlying, comp_μ, ObjectProperty.ι_μ, FrobeniusModuleCat.forget_μ,
    μ_genericFiberFunctor, Functor.comp_map, ObjectProperty.ι_map, FrobeniusModuleCat.forget_map]
  -- Both forgetful functors have identity comparisons after unfolding the carriers.
  erw [FrobeniusModuleCat.id_hom_f, Category.id_comp]
  unfold tensorComparison
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, tensorFrobeniusIso_hom_hom_f]

private theorem underlying_δ (A B : WithRationalHom σ) :
    δ (underlying σ) A B = (δ (genericFiber X) A.bundle B.bundle).hom := by
  apply (cancel_epi (μ (underlying σ) A B)).mp
  rw [μ_δ, underlying_μ]
  exact (congrArg (fun u ↦ u.hom) (μ_δ (genericFiber X) A.bundle B.bundle)).symm

@[simp] theorem fiberMap_associator_hom (A B C : WithRationalHom σ) :
    fiberMap (α_ A B C).hom = (genericFiber X).map (α_ A.bundle B.bundle C.bundle).hom := by
  apply ObjectProperty.hom_ext
  rw [fiberMap_hom, map_associator]
  change (underlying σ).map (α_ A B C).hom = _
  rw [map_associator, underlying_δ, underlying_δ, underlying_μ, underlying_μ]
  rfl

private theorem underlying_η :
    η (underlying σ) = (η (genericFiber X)).hom := by
  simp only [underlying, comp_η, ObjectProperty.ι_η, FrobeniusModuleCat.forget_η,
    η_genericFiberFunctor, Functor.comp_map, ObjectProperty.ι_map, FrobeniusModuleCat.forget_map]
  -- Both forgetful functors have identity comparisons after unfolding the carriers.
  erw [FrobeniusModuleCat.id_hom_f, Category.comp_id]
  unfold unitComparison
  erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]
  unfold unitFrobeniusIso
  exact FrobeniusModuleCat.isoMk_inv_hom_f _ _

@[simp] theorem fiberMap_leftUnitor_hom (A : WithRationalHom σ) :
    fiberMap (λ_ A).hom = (genericFiber X).map (λ_ A.bundle).hom := by
  apply ObjectProperty.hom_ext
  rw [fiberMap_hom, map_leftUnitor]
  change (underlying σ).map (λ_ A).hom = _
  rw [map_leftUnitor, underlying_δ, underlying_η]
  rfl

@[simp] theorem fiberMap_rightUnitor_hom (A : WithRationalHom σ) :
    fiberMap (ρ_ A).hom = (genericFiber X).map (ρ_ A.bundle).hom := by
  apply ObjectProperty.hom_ext
  rw [fiberMap_hom, map_rightUnitor]
  change (underlying σ).map (ρ_ A).hom = _
  rw [map_rightUnitor, underlying_δ, underlying_η]
  rfl

/-- On generic fibers, tensoring maps is conjugation by the generic fiber comparisons. -/
@[simp] theorem fiberMap_tensorHom (f : A ⟶ C) (g : B ⟶ D) :
    fiberMap (f ⊗ₘ g) = δ (genericFiber X) A.bundle B.bundle ≫
      (fiberMap f ⊗ₘ fiberMap g) ≫ μ (genericFiber X) C.bundle D.bundle := by
  apply ObjectProperty.hom_ext
  rw [fiberMap_hom]
  change (underlying σ).map (f ⊗ₘ g) = _
  rw [map_tensor, underlying_δ, underlying_μ]
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  rw [show (underlying σ).map f = (fiberMap f).hom from (fiberMap_hom f).symm,
    show (underlying σ).map g = (fiberMap g).hom from (fiberMap_hom g).symm]
  rfl

end WithRationalHom

@[simp] theorem toWithRationalHom_map_tensorHom (f : E ⟶ E') (g : F ⟶ F') :
    (toWithRationalHom σ).map (f ⊗ₘ g) =
      (toWithRationalHom σ).map f ⊗ₘ (toWithRationalHom σ).map g := by
  apply WithRationalHom.hom_ext
  -- The two tensor models have definitionally equal underlying bundles.
  erw [WithRationalHom.fiberMap_tensorHom, toWithRationalHom_map_fiberMap,
    toWithRationalHom_map_fiberMap, toWithRationalHom_map_fiberMap, tensorHom_hom_hom]
  exact map_tensor (genericFiber X) f.hom.hom g.hom.hom

open WithRationalHom in
/-- Passing to rational maps is strictly monoidal. The comparison maps are identities
after reducing the tensor and unit on the two categories, so the rewrites below
unfold these object projections. -/
instance : (toWithRationalHom σ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left f F := by
      erw [Category.comp_id, Category.id_comp, ← tensorHom_id, ← tensorHom_id,
        ← CategoryTheory.Functor.map_id, toWithRationalHom_map_tensorHom]
    μIso_hom_natural_right E f := by
      erw [Category.comp_id, Category.id_comp, ← id_tensorHom, ← id_tensorHom,
        ← CategoryTheory.Functor.map_id, toWithRationalHom_map_tensorHom]
    associativity E F G := by
      erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
        Category.comp_id]
      apply WithRationalHom.hom_ext
      erw [fiberMap_associator_hom, toWithRationalHom_map_fiberMap]
      apply congrArg (genericFiber X).map
      exact isoMk_hom_hom_hom _ _
    left_unitality E := by
      erw [id_whiskerRight, Category.id_comp, Category.id_comp]
      apply WithRationalHom.hom_ext
      erw [fiberMap_leftUnitor_hom, toWithRationalHom_map_fiberMap]
      apply congrArg (genericFiber X).map
      symm
      exact isoMk_hom_hom_hom _ _
    right_unitality E := by
      erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
      apply WithRationalHom.hom_ext
      erw [fiberMap_rightUnitor_hom, toWithRationalHom_map_fiberMap]
      apply congrArg (genericFiber X).map
      symm
      exact isoMk_hom_hom_hom _ _ }

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
