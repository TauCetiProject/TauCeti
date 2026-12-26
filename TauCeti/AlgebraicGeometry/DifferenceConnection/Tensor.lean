/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.HomCongr
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Monoidal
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

open scoped CategoryTheory.Limits.CategoricalPullback

-- A connection determines a diagonal object of the categorical pullback. Its
-- monoidal structure supplies the horizontal squares for all the coherence maps.
private def diagonal (E : RationalDifferenceConnection σ) :
    (genericFiber X) ⊡ (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X) :=
  ⟨E.bundle, E.bundle, E.connectionIso⟩

private def diagonalMap (f : E ⟶ E') : diagonal E ⟶ diagonal E' :=
  ⟨(forgetBundle σ).map f, (forgetBundle σ).map f, comm f⟩

/-- The tensor of two regular horizontal maps. -/
def tensorHom (f : E ⟶ E') (g : F ⟶ F') : E.tensor F ⟶ E'.tensor F' :=
  homMk ((forgetBundle σ).map f ⊗ₘ (forgetBundle σ).map g) (by
    simp only [tensor_connectionIso]
    exact (diagonalMap f ⊗ₘ diagonalMap g).w)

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

instance : MonoidalCategoryStruct (RationalDifferenceConnection σ) where
  tensorObj := tensor
  tensorHom := tensorHom
  whiskerLeft E _ _ g := tensorHom (𝟙 E) g
  whiskerRight f F := tensorHom f (𝟙 F)
  tensorUnit := tensorUnit σ
  associator E F G := isoMk (α_ E.bundle F.bundle G.bundle) (by
    simp only [tensor_connectionIso]
    exact (α_ (diagonal E) (diagonal F) (diagonal G)).hom.w)
  leftUnitor E := isoMk (λ_ E.bundle) (by
    simp only [tensor_connectionIso, tensorUnit_connectionIso]
    exact (λ_ (diagonal E)).hom.w)
  rightUnitor E := isoMk (ρ_ E.bundle) (by
    simp only [tensor_connectionIso, tensorUnit_connectionIso]
    exact (ρ_ (diagonal E)).hom.w)

@[simp] theorem tensorObj_bundle : (E ⊗ F).bundle = E.bundle ⊗ F.bundle := rfl
@[simp] theorem tensorUnit_bundle : (𝟙_ (RationalDifferenceConnection σ)).bundle = 𝟙_ _ := rfl

@[simp]
theorem tensorObj_connectionIso :
    (E ⊗ F).connectionIso = (μIso (genericFiber X) E.bundle F.bundle).symm ≪≫
      (E.connectionIso ⊗ᵢ F.connectionIso) ≪≫
      μIso (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X) E.bundle F.bundle :=
  tensor_connectionIso E F

@[simp] theorem unit_connectionIso :
    (𝟙_ (RationalDifferenceConnection σ)).connectionIso = (εIso (genericFiber X)).symm ≪≫
      εIso (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X) :=
  tensorUnit_connectionIso

/-- Frobenius acts componentwise on pure tensors in the generic fiber. -/
theorem tensor_frobenius_tmul (v : ((genericFiber X).obj E.bundle).obj)
    (w : ((genericFiber X).obj F.bundle).obj) :
    (E ⊗ F).toFrobeniusModule.obj.frobenius
      ((μ (genericFiber X) E.bundle F.bundle).hom.hom (v ⊗ₜ[X.functionField] w)) =
    (μ (genericFiber X) E.bundle F.bundle).hom.hom
      (E.toFrobeniusModule.obj.frobenius v ⊗ₜ[X.functionField]
        F.toFrobeniusModule.obj.frobenius w) := by
  have h := FrobeniusModuleCat.map_frobenius (E.tensorFrobeniusIso F).hom
    (v ⊗ₜ[X.functionField] w)
  -- Unfold the carriers of the tensor and individual Frobenius modules to generic fibers.
  erw [FrobeniusModuleCat.tensor_frobenius_tmul, tensorFrobeniusIso_hom_hom_f] at h
  exact h.symm

@[simp] theorem associator_hom_hom_hom (E F G : RationalDifferenceConnection σ) :
    (α_ E F G).hom.hom.hom = (α_ E.bundle F.bundle G.bundle).hom := by
  exact isoMk_hom_hom_hom _ _

@[simp] theorem associator_inv_hom_hom (E F G : RationalDifferenceConnection σ) :
    (α_ E F G).inv.hom.hom = (α_ E.bundle F.bundle G.bundle).inv := by
  exact isoMk_inv_hom_hom _ _

@[simp] theorem leftUnitor_hom_hom_hom (E : RationalDifferenceConnection σ) :
    (λ_ E).hom.hom.hom = (λ_ E.bundle).hom := by
  exact isoMk_hom_hom_hom _ _

@[simp] theorem leftUnitor_inv_hom_hom (E : RationalDifferenceConnection σ) :
    (λ_ E).inv.hom.hom = (λ_ E.bundle).inv := by
  exact isoMk_inv_hom_hom _ _

@[simp] theorem rightUnitor_hom_hom_hom (E : RationalDifferenceConnection σ) :
    (ρ_ E).hom.hom.hom = (ρ_ E.bundle).hom := by
  exact isoMk_hom_hom_hom _ _

@[simp] theorem rightUnitor_inv_hom_hom (E : RationalDifferenceConnection σ) :
    (ρ_ E).inv.hom.hom = (ρ_ E.bundle).inv := by
  exact isoMk_inv_hom_hom _ _

variable {E F}

theorem tensorHom_eq (f : E ⟶ E') (g : F ⟶ F') : tensorHom f g = f ⊗ₘ g := rfl

@[simp] theorem tensorHom_hom_hom (f : E ⟶ E') (g : F ⟶ F') :
    (f ⊗ₘ g).hom.hom = f.hom.hom ⊗ₘ g.hom.hom := by
  rw [← tensorHom_eq, tensorHom]
  exact homMk_hom_hom _ _

variable (σ) in
/-- The bundle functor preserves tensor, unit and coherence maps on the nose. -/
def forgetBundleInducingFunctorData : Monoidal.InducingFunctorData (forgetBundle σ) where
  -- The identity comparisons here have endpoints that coincide after reducing
  -- forgetBundle on tensor products and the unit, hence the use of erw.
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  tensorHom_eq f g := by
    erw [Category.id_comp, Category.comp_id]
    exact tensorHom_hom_hom f g
  -- Both whiskerings are defined as tensoring with the corresponding identity.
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
    exact associator_hom_hom_hom E F G
  leftUnitor_eq E := by
    erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.symm_hom,
      id_tensorHom_id, Category.id_comp]
    exact leftUnitor_hom_hom_hom E
  rightUnitor_eq E := by
    erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.symm_hom,
      id_tensorHom_id, Category.id_comp]
    exact rightUnitor_hom_hom_hom E

/-- The monoidal structure on connections with regular horizontal maps. -/
instance : MonoidalCategory (RationalDifferenceConnection σ) :=
  Monoidal.induced (forgetBundle σ) (forgetBundleInducingFunctorData σ)

@[simp] theorem whiskerLeft_hom_hom (E : RationalDifferenceConnection σ) (g : F ⟶ F') :
    (E ◁ g).hom.hom = E.bundle ◁ g.hom.hom := by
  rw [← id_tensorHom, tensorHom_hom_hom]
  exact id_tensorHom _ _

@[simp] theorem whiskerRight_hom_hom (f : E ⟶ E') (F : RationalDifferenceConnection σ) :
    (f ▷ F).hom.hom = f.hom.hom ▷ F.bundle := by
  rw [← tensorHom_id, tensorHom_hom_hom]
  exact tensorHom_id _ _

instance : (forgetBundle σ).Monoidal :=
  Monoidal.fromInducedMonoidal (forgetBundle σ) (forgetBundleInducingFunctorData σ)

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

@[simp] theorem unitFrobeniusIso_hom_hom_f :
    (unitFrobeniusIso σ).hom.hom.f = (ε (genericFiber X)).hom := by
  unfold unitFrobeniusIso
  exact FrobeniusModuleCat.isoMk_hom_hom_f _ _

@[simp] theorem unitFrobeniusIso_inv_hom_f :
    (unitFrobeniusIso σ).inv.hom.f = (η (genericFiber X)).hom := by
  unfold unitFrobeniusIso
  exact FrobeniusModuleCat.isoMk_inv_hom_f _ _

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

@[simp] theorem tensorComparison_hom_hom (A B : WithRationalHom σ) :
    (tensorComparison A B).hom.hom = (A.tensorFrobeniusIso B).hom := by
  unfold tensorComparison
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]

@[simp] theorem tensorComparison_inv_hom (A B : WithRationalHom σ) :
    (tensorComparison A B).inv.hom = (A.tensorFrobeniusIso B).inv := by
  unfold tensorComparison
  erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]

@[simp] theorem unitComparison_hom_hom :
    (unitComparison σ).hom.hom = (unitFrobeniusIso σ).hom := by
  unfold unitComparison
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]

@[simp] theorem unitComparison_inv_hom :
    (unitComparison σ).inv.hom = (unitFrobeniusIso σ).inv := by
  unfold unitComparison
  erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]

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
def genericFiberFunctorInducingFunctorData :
    Monoidal.InducingFunctorData (genericFiberFunctor σ) where
  μIso := tensorComparison
  εIso := unitComparison σ
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  -- The generic fiber of each InducedCategory.isoMk is its defining composite.
  associator_eq _ _ _ := by simp only [Iso.trans_hom, Category.assoc]; rfl
  leftUnitor_eq _ := by simp only [Iso.trans_hom, Category.assoc]; rfl
  rightUnitor_eq _ := by simp only [Iso.trans_hom, Category.assoc]; rfl

/-- The monoidal structure on connections with rational horizontal maps. -/
instance : MonoidalCategory (WithRationalHom σ) :=
  Monoidal.induced (genericFiberFunctor σ) (genericFiberFunctorInducingFunctorData σ)

/-- Generic fiber preserves tensor products and the unit of rational connections. -/
instance : (genericFiberFunctor σ).Monoidal :=
  Monoidal.fromInducedMonoidal (genericFiberFunctor σ) (genericFiberFunctorInducingFunctorData σ)

variable {A B C D : WithRationalHom σ}

/-- Tensor comparison on generic fibers. -/
@[simp] theorem genericFiberFunctor_μ (A B : WithRationalHom σ) :
    μ (genericFiberFunctor σ) A B = (tensorComparison A B).hom := (rfl)

/-- Inverse tensor comparison on generic fibers. -/
@[simp] theorem genericFiberFunctor_δ (A B : WithRationalHom σ) :
    δ (genericFiberFunctor σ) A B = (tensorComparison A B).inv := (rfl)

/-- Unit comparison on generic fibers. -/
@[simp] theorem genericFiberFunctor_ε :
    ε (genericFiberFunctor σ) = (unitComparison σ).hom := (rfl)

/-- Inverse unit comparison on generic fibers. -/
@[simp] theorem genericFiberFunctor_η :
    η (genericFiberFunctor σ) = (unitComparison σ).inv := (rfl)

variable (σ) in
private abbrev underlying :=
  genericFiberFunctor σ ⋙ FrobeniusModuleCat.forgetFiniteProjective σ.hom.functionFieldMap.hom

private theorem underlying_map (f : A ⟶ B) :
    (underlying σ).map f = fiberMap f := by
  apply ObjectProperty.hom_ext
  exact (fiberMap_hom f).symm

-- Forgetting projectivity and Frobenius exposes the linear map in each comparison.
private theorem underlying_μ (A B : WithRationalHom σ) :
    μ (underlying σ) A B = μ (genericFiber X) A.bundle B.bundle := by
  apply ObjectProperty.hom_ext
  unfold underlying
  rw [comp_μ, genericFiberFunctor_μ, ObjectProperty.FullSubcategory.comp_hom]
  erw [ObjectProperty.lift_ι_comp_μ_hom, FrobeniusModuleCat.forget_μ, Category.id_comp]
  change (A.tensorComparison B).hom.hom.hom.f = _
  rw [tensorComparison_hom_hom, tensorFrobeniusIso_hom_hom_f]

private theorem underlying_δ (A B : WithRationalHom σ) :
    δ (underlying σ) A B = δ (genericFiber X) A.bundle B.bundle := by
  apply ObjectProperty.hom_ext
  unfold underlying
  rw [comp_δ, genericFiberFunctor_δ, ObjectProperty.FullSubcategory.comp_hom]
  erw [ObjectProperty.lift_ι_comp_δ_hom, FrobeniusModuleCat.forget_δ, Category.comp_id]
  change (A.tensorComparison B).inv.hom.hom.f = _
  rw [tensorComparison_inv_hom, tensorFrobeniusIso_inv_hom_f]

private theorem underlying_ε :
    ε (underlying σ) = ε (genericFiber X) := by
  apply ObjectProperty.hom_ext
  unfold underlying
  rw [comp_ε, genericFiberFunctor_ε, ObjectProperty.FullSubcategory.comp_hom]
  erw [ObjectProperty.lift_ι_comp_ε_hom, FrobeniusModuleCat.forget_ε, Category.id_comp]
  change (unitComparison σ).hom.hom.hom.f = _
  rw [unitComparison_hom_hom, unitFrobeniusIso_hom_hom_f]

private theorem underlying_η :
    η (underlying σ) = η (genericFiber X) := by
  apply ObjectProperty.hom_ext
  unfold underlying
  rw [comp_η, genericFiberFunctor_η, ObjectProperty.FullSubcategory.comp_hom]
  erw [ObjectProperty.lift_ι_comp_η_hom, FrobeniusModuleCat.forget_η, Category.comp_id]
  change (unitComparison σ).inv.hom.hom.f = _
  rw [unitComparison_inv_hom, unitFrobeniusIso_inv_hom_f]

/-- The associator acts on fibers by the corresponding bundle map. -/
@[simp] theorem fiberMap_associator_hom (A B C : WithRationalHom σ) :
    fiberMap (α_ A B C).hom = (genericFiber X).map (α_ A.bundle B.bundle C.bundle).hom := by
  rw [← underlying_map, map_associator, map_associator]
  simp only [underlying_μ, underlying_δ]
  -- The underlying functor and genericFiber agree on the bundles by definition.
  rfl

/-- The inverse associator acts on fibers by the corresponding bundle map. -/
@[simp] theorem fiberMap_associator_inv (A B C : WithRationalHom σ) :
    fiberMap (α_ A B C).inv = (genericFiber X).map (α_ A.bundle B.bundle C.bundle).inv := by
  rw [← underlying_map, map_associator_inv, map_associator_inv]
  simp only [underlying_μ, underlying_δ]
  -- The underlying functor and genericFiber agree on the bundles by definition.
  rfl

/-- The left unitor acts on fibers by the corresponding bundle map. -/
@[simp] theorem fiberMap_leftUnitor_hom (A : WithRationalHom σ) :
    fiberMap (λ_ A).hom = (genericFiber X).map (λ_ A.bundle).hom := by
  rw [← underlying_map, map_leftUnitor, map_leftUnitor]
  simp only [underlying_δ, underlying_η]
  -- The underlying functor and genericFiber agree on the bundles by definition.
  rfl

/-- The inverse left unitor acts on fibers by the corresponding bundle map. -/
@[simp] theorem fiberMap_leftUnitor_inv (A : WithRationalHom σ) :
    fiberMap (λ_ A).inv = (genericFiber X).map (λ_ A.bundle).inv := by
  rw [← underlying_map, map_leftUnitor_inv, map_leftUnitor_inv]
  simp only [underlying_ε, underlying_μ]
  -- The underlying functor and genericFiber agree on the bundles by definition.
  rfl

/-- The right unitor acts on fibers by the corresponding bundle map. -/
@[simp] theorem fiberMap_rightUnitor_hom (A : WithRationalHom σ) :
    fiberMap (ρ_ A).hom = (genericFiber X).map (ρ_ A.bundle).hom := by
  rw [← underlying_map, map_rightUnitor, map_rightUnitor]
  simp only [underlying_δ, underlying_η]
  -- The underlying functor and genericFiber agree on the bundles by definition.
  rfl

/-- The inverse right unitor acts on fibers by the corresponding bundle map. -/
@[simp] theorem fiberMap_rightUnitor_inv (A : WithRationalHom σ) :
    fiberMap (ρ_ A).inv = (genericFiber X).map (ρ_ A.bundle).inv := by
  rw [← underlying_map, map_rightUnitor_inv, map_rightUnitor_inv]
  simp only [underlying_ε, underlying_μ]
  -- The underlying functor and genericFiber agree on the bundles by definition.
  rfl

/-- Tensoring maps on generic fibers uses the generic fiber comparison at each end. -/
@[simp] theorem fiberMap_tensorHom (f : A ⟶ C) (g : B ⟶ D) :
    fiberMap (f ⊗ₘ g) = δ (genericFiber X) A.bundle B.bundle ≫
      (fiberMap f ⊗ₘ fiberMap g) ≫ μ (genericFiber X) C.bundle D.bundle := by
  rw [← underlying_map, map_tensor, underlying_δ, underlying_μ, underlying_map, underlying_map]
  -- The tensor of module maps reduces to the tensor of their underlying linear maps.
  rfl

@[simp] theorem fiberMap_whiskerLeft (A : WithRationalHom σ) (g : B ⟶ D) :
    fiberMap (A ◁ g) = δ (genericFiber X) A.bundle B.bundle ≫
      ((genericFiber X).obj A.bundle ◁ fiberMap g) ≫ μ (genericFiber X) A.bundle D.bundle := by
  rw [← id_tensorHom, fiberMap_tensorHom, fiberMap_id, id_tensorHom]

@[simp] theorem fiberMap_whiskerRight (f : A ⟶ C) (B : WithRationalHom σ) :
    fiberMap (f ▷ B) = δ (genericFiber X) A.bundle B.bundle ≫
      (fiberMap f ▷ (genericFiber X).obj B.bundle) ≫ μ (genericFiber X) C.bundle B.bundle := by
  rw [← tensorHom_id, fiberMap_tensorHom, fiberMap_id, tensorHom_id]

end WithRationalHom

/-- Tensoring regular maps commutes with passing to rational horizontal maps. -/
@[simp] theorem toWithRationalHom_map_tensorHom (f : E ⟶ E') (g : F ⟶ F') :
    (toWithRationalHom σ).map (f ⊗ₘ g) =
      (toWithRationalHom σ).map f ⊗ₘ (toWithRationalHom σ).map g := by
  apply WithRationalHom.hom_ext
  -- The two tensor models have definitionally equal underlying bundles.
  erw [WithRationalHom.fiberMap_tensorHom, toWithRationalHom_map_fiberMap,
    toWithRationalHom_map_fiberMap, toWithRationalHom_map_fiberMap, tensorHom_hom_hom]
  exact map_tensor (genericFiber X) f.hom.hom g.hom.hom

open WithRationalHom in
/-- Passing to rational maps is strictly monoidal. Both comparisons are identities. -/
instance : (toWithRationalHom σ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    -- The identity comparisons require unfolding tensor and unit object projections.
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
      exact associator_hom_hom_hom E F G
    left_unitality E := by
      erw [id_whiskerRight, Category.id_comp, Category.id_comp]
      apply WithRationalHom.hom_ext
      erw [fiberMap_leftUnitor_hom, toWithRationalHom_map_fiberMap]
      apply congrArg (genericFiber X).map
      symm
      exact leftUnitor_hom_hom_hom E
    right_unitality E := by
      erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
      apply WithRationalHom.hom_ext
      erw [fiberMap_rightUnitor_hom, toWithRationalHom_map_fiberMap]
      apply congrArg (genericFiber X).map
      symm
      exact rightUnitor_hom_hom_hom E }

@[simp] theorem forgetBundle_μ (E F : RationalDifferenceConnection σ) :
    μ (forgetBundle σ) E F = 𝟙 (E.bundle ⊗ F.bundle) := (rfl)

@[simp] theorem forgetBundle_δ (E F : RationalDifferenceConnection σ) :
    δ (forgetBundle σ) E F = 𝟙 (E.bundle ⊗ F.bundle) := (rfl)

@[simp] theorem forgetBundle_ε :
    ε (forgetBundle σ) = 𝟙 (𝟙_ _) := (rfl)

@[simp] theorem forgetBundle_η :
    η (forgetBundle σ) = 𝟙 (𝟙_ _) := (rfl)

@[simp] theorem toWithRationalHom_μ (E F : RationalDifferenceConnection σ) :
    μ (toWithRationalHom σ) E F = 𝟙 ((toWithRationalHom σ).obj (E ⊗ F)) := (rfl)

@[simp] theorem toWithRationalHom_δ (E F : RationalDifferenceConnection σ) :
    δ (toWithRationalHom σ) E F = 𝟙 ((toWithRationalHom σ).obj (E ⊗ F)) := (rfl)

@[simp] theorem toWithRationalHom_ε :
    ε (toWithRationalHom σ) = 𝟙 ((toWithRationalHom σ).obj (𝟙_ _)) := (rfl)

@[simp] theorem toWithRationalHom_η :
    η (toWithRationalHom σ) = 𝟙 ((toWithRationalHom σ).obj (𝟙_ _)) := (rfl)

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
