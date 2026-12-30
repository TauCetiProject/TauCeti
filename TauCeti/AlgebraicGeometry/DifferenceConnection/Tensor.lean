/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.HomCongr
public import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful
public import TauCeti.CategoryTheory.Inserter.Monoidal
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

variable {E F} {E' F' : RationalDifferenceConnection σ}

open CategoryTheory.Inserter.IsoInserter

variable (E F)

@[simp] theorem tensorObj_bundle : (E ⊗ F).bundle = E.bundle ⊗ F.bundle := rfl
@[simp] theorem tensorUnit_bundle : (𝟙_ (RationalDifferenceConnection σ)).bundle = 𝟙_ _ := rfl

@[simp]
theorem tensorObj_connectionIso :
    (E ⊗ F).connectionIso = (μIso (genericFiber X) E.bundle F.bundle).symm ≪≫
      (E.connectionIso ⊗ᵢ F.connectionIso) ≪≫
      μIso (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X) E.bundle F.bundle := by
  apply Iso.ext
  simp only [connectionIso_hom, tensorObj_obj_hom, Iso.trans_hom, Iso.symm_hom, μIso_inv,
    tensorIso_hom, μIso_hom]

@[simp] theorem tensorUnit_connectionIso :
    (𝟙_ (RationalDifferenceConnection σ)).connectionIso = (εIso (genericFiber X)).symm ≪≫
      εIso (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X) := by
  apply Iso.ext
  simp only [connectionIso_hom, tensorUnit_obj_hom, Iso.trans_hom, Iso.symm_hom, εIso_inv,
    εIso_hom]

/-- The tensor comparison on generic fibers intertwines the semilinear operators. -/
def tensorFrobeniusIso :
    E.toFrobeniusModule.obj ⊗ F.toFrobeniusModule.obj ≅ (E ⊗ F).toFrobeniusModule.obj :=
  FrobeniusModuleCat.isoMk
    ((finiteProjectiveModules _).ι.mapIso (μIso (genericFiber X) E.bundle F.bundle)) (by
      rw [FrobeniusModuleCat.tensor_linearization_hom, Functor.mapIso_hom, μIso_hom,
        ObjectProperty.ι_map]
      apply (cancel_epi (μ (ModuleCat.extendScalars σ.hom.functionFieldMap.hom)
        ((genericFiber X).obj E.bundle).obj ((genericFiber X).obj F.bundle).obj)).mp
      -- The linearizations of toFrobeniusModule reduce to genericLinearization.
      -- Their carriers are definitionally the underlying generic fibers.
      change _ ≫ _ ≫ (E ⊗ F).genericLinearization.hom =
        _ ≫ (_ ≫ (E.genericLinearization.hom ⊗ₘ F.genericLinearization.hom)) ≫ _
      simp only [genericLinearization_hom, tensorObj_connectionIso, Iso.trans_inv, Iso.symm_inv,
        tensorIso_inv, μIso_inv, μIso_hom, ObjectProperty.FullSubcategory.comp_hom,
        Category.assoc]
      -- Work in ModuleCat, unfolding the carriers of the finite projective modules.
      conv_rhs => erw [μ_δ_assoc]
      erw [genericFiberPullbackIso_tensor_assoc]
      let P := FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X
      erw [← Category.assoc (μ P E.bundle F.bundle).hom,
        ← ObjectProperty.FullSubcategory.comp_hom _ (μ P E.bundle F.bundle) (δ P E.bundle F.bundle),
        μ_δ, ObjectProperty.FullSubcategory.id_hom, Category.id_comp]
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
@[simp↓] theorem tensor_frobenius_tmul (v : ((genericFiber X).obj E.bundle).obj)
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

variable {E F}

variable (σ) in
/-- The generic fiber of the unit connection has the standard semilinear action. -/
def unitFrobeniusIso :
    𝟙_ (FrobeniusModuleCat σ.hom.functionFieldMap.hom) ≅
      (𝟙_ (RationalDifferenceConnection σ)).toFrobeniusModule.obj :=
  FrobeniusModuleCat.isoMk
    ((finiteProjectiveModules _).ι.mapIso (εIso (genericFiber X))) (by
      rw [FrobeniusModuleCat.tensorUnit_linearization_hom, Functor.mapIso_hom,
        εIso_hom, ObjectProperty.ι_map]
      apply (cancel_epi (ε (ModuleCat.extendScalars σ.hom.functionFieldMap.hom))).mp
      -- The unit linearization reduces to genericLinearization on the generic fiber.
      change _ ≫ _ ≫ (𝟙_ (RationalDifferenceConnection σ)).genericLinearization.hom = _
      simp only [genericLinearization_hom, tensorUnit_connectionIso, Iso.trans_inv,
        Iso.symm_inv, εIso_inv, εIso_hom, ObjectProperty.FullSubcategory.comp_hom]
      -- These rewrites in ModuleCat unfold the carriers of the finite projective
      -- modules and the underlying Frobenius modules.
      erw [ε_η_assoc, genericFiberPullbackIso_unit_assoc]
      erw [← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
        ε_η, ObjectProperty.FullSubcategory.id_hom, Category.id_comp])

@[simp] theorem unitFrobeniusIso_hom_hom_f :
    (unitFrobeniusIso σ).hom.hom.f = (ε (genericFiber X)).hom := by
  unfold unitFrobeniusIso
  exact FrobeniusModuleCat.isoMk_hom_hom_f _ _

@[simp] theorem unitFrobeniusIso_inv_hom_f :
    (unitFrobeniusIso σ).inv.hom.f = (η (genericFiber X)).hom := by
  unfold unitFrobeniusIso
  exact FrobeniusModuleCat.isoMk_inv_hom_f _ _

/-- On the unit connection the semilinear action is the automorphism of the function field. -/
@[simp↓] theorem tensorUnit_frobenius_apply (r : X.functionField) :
    (𝟙_ (RationalDifferenceConnection σ)).toFrobeniusModule.obj.frobenius
      ((ε (genericFiber X)).hom.hom r) =
    (ε (genericFiber X)).hom.hom (σ.hom.functionFieldMap.hom r) := by
  have h := FrobeniusModuleCat.map_frobenius (unitFrobeniusIso σ).hom r
  -- Identify the carrier of the unit Frobenius module with the function field.
  erw [FrobeniusModuleCat.tensorUnit_frobenius_apply, unitFrobeniusIso_hom_hom_f] at h
  exact h.symm

namespace WithRationalHom

variable (σ) in
/-- The unit comparison in finite projective Frobenius modules. -/
def unitComparison :
    𝟙_ _ ≅ (genericFiberFunctor σ).obj ((toWithRationalHom σ).obj (𝟙_ _)) :=
  (FrobeniusModuleCat.isFiniteProjective _).isoMk (unitFrobeniusIso σ)

/-- The tensor comparison in the target category of the generic fiber equivalence. -/
def tensorComparison (A B : WithRationalHom σ) :
    (genericFiberFunctor σ).obj A ⊗ (genericFiberFunctor σ).obj B ≅
      (genericFiberFunctor σ).obj ((toWithRationalHom σ).obj (A ⊗ B)) :=
  (FrobeniusModuleCat.isFiniteProjective _).isoMk (A.tensorFrobeniusIso B)

@[simp] theorem tensorComparison_hom_hom (A B : WithRationalHom σ) :
    (tensorComparison A B).hom.hom = (A.tensorFrobeniusIso B).hom := (rfl)

@[simp] theorem tensorComparison_inv_hom (A B : WithRationalHom σ) :
    (tensorComparison A B).inv.hom = (A.tensorFrobeniusIso B).inv := (rfl)

@[simp] theorem unitComparison_hom_hom :
    (unitComparison σ).hom.hom = (unitFrobeniusIso σ).hom := (rfl)

@[simp] theorem unitComparison_inv_hom :
    (unitComparison σ).inv.hom = (unitFrobeniusIso σ).inv := (rfl)

/-- Tensor rational maps by conjugating the tensor of their generic maps through
the generic fiber comparison. The associator and unitors are transported from
finite projective Frobenius modules. -/
instance : MonoidalCategoryStruct (WithRationalHom σ) where
  tensorObj A B := (toWithRationalHom σ).obj (A ⊗ B)
  tensorUnit := (toWithRationalHom σ).obj (𝟙_ _)
  tensorHom f g := InducedCategory.homMk
    ((tensorComparison _ _).homCongr (tensorComparison _ _) (f.hom ⊗ₘ g.hom))
  whiskerLeft A _ _ g := InducedCategory.homMk
    ((tensorComparison _ _).homCongr (tensorComparison _ _) (A.toFrobeniusModule ◁ g.hom))
  whiskerRight f B := InducedCategory.homMk
    ((tensorComparison _ _).homCongr (tensorComparison _ _) (f.hom ▷ B.toFrobeniusModule))
  associator A B C := InducedCategory.isoMk <|
    (tensorComparison ((toWithRationalHom σ).obj (A ⊗ B)) C).symm ≪≫
      ((tensorComparison A B).symm ⊗ᵢ .refl _) ≪≫
      α_ A.toFrobeniusModule B.toFrobeniusModule C.toFrobeniusModule ≪≫
      (.refl _ ⊗ᵢ tensorComparison B C) ≪≫
        tensorComparison A ((toWithRationalHom σ).obj (B ⊗ C))
  leftUnitor A := InducedCategory.isoMk <|
    (tensorComparison ((toWithRationalHom σ).obj (𝟙_ _)) A).symm ≪≫
      ((unitComparison σ).symm ⊗ᵢ .refl _) ≪≫ λ_ A.toFrobeniusModule
  rightUnitor A := InducedCategory.isoMk <|
    (tensorComparison A ((toWithRationalHom σ).obj (𝟙_ _))).symm ≪≫
      (.refl _ ⊗ᵢ (unitComparison σ).symm) ≪≫ ρ_ A.toFrobeniusModule

@[simp] theorem tensorObj_bundle (A B : WithRationalHom σ) :
    (A ⊗ B).bundle = A.bundle ⊗ B.bundle := (rfl)

@[simp] theorem tensorUnit_bundle : (𝟙_ (WithRationalHom σ)).bundle = 𝟙_ _ := (rfl)

@[simp] theorem tensorObj_connectionIso (A B : WithRationalHom σ) :
    (A ⊗ B).connectionIso = (μIso (genericFiber X) A.bundle B.bundle).symm ≪≫
      (A.connectionIso ⊗ᵢ B.connectionIso) ≪≫
      μIso (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X) A.bundle B.bundle :=
  RationalDifferenceConnection.tensorObj_connectionIso A B

@[simp] theorem tensorUnit_connectionIso :
    (𝟙_ (WithRationalHom σ)).connectionIso = (εIso (genericFiber X)).symm ≪≫
      εIso (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X) :=
  RationalDifferenceConnection.tensorUnit_connectionIso

end WithRationalHom

section GenericFiber

open WithRationalHom

variable (σ) in
/-- The tensor and unit comparisons identify the generic fibers of the rational
coherence maps with those in finite projective Frobenius modules. -/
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

/-- The generic fiber equivalence preserves tensor products in the forward direction. -/
instance : (genericFiberEquivalence σ).functor.Monoidal :=
  inferInstanceAs (genericFiberFunctor σ).Monoidal

/-- The quasi-inverse carries the monoidal structure induced by the equivalence. -/
instance : (genericFiberEquivalence σ).inverse.Monoidal :=
  (genericFiberEquivalence σ).inverseMonoidal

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

end GenericFiber

namespace WithRationalHom

variable {A B C D : WithRationalHom σ}

variable (σ) in
private abbrev underlying :=
  genericFiberFunctor σ ⋙ FrobeniusModuleCat.forgetFiniteProjective σ.hom.functionFieldMap.hom

private theorem underlying_map (f : A ⟶ B) :
    (underlying σ).map f = fiberMap f := by
  apply ObjectProperty.hom_ext
  exact (fiberMap_hom f).symm

-- In the four comparisons below, the tensor and unit carriers of finite
-- projective Frobenius modules and the carriers of the genericFiberFunctor
-- objects reduce to the corresponding generic fibers when cancelling identities.
private theorem underlying_μ (A B : WithRationalHom σ) :
    μ (underlying σ) A B = μ (genericFiber X) A.bundle B.bundle := by
  apply ObjectProperty.hom_ext
  unfold underlying
  rw [comp_μ, genericFiberFunctor_μ, ObjectProperty.FullSubcategory.comp_hom]
  erw [FrobeniusModuleCat.forgetFiniteProjective_μ_hom, Category.id_comp]
  rw [FrobeniusModuleCat.forgetFiniteProjective_map_hom,
    tensorComparison_hom_hom, tensorFrobeniusIso_hom_hom_f]

private theorem underlying_δ (A B : WithRationalHom σ) :
    δ (underlying σ) A B = δ (genericFiber X) A.bundle B.bundle := by
  apply ObjectProperty.hom_ext
  unfold underlying
  rw [comp_δ, genericFiberFunctor_δ, ObjectProperty.FullSubcategory.comp_hom]
  erw [FrobeniusModuleCat.forgetFiniteProjective_δ_hom, Category.comp_id]
  rw [FrobeniusModuleCat.forgetFiniteProjective_map_hom,
    tensorComparison_inv_hom, tensorFrobeniusIso_inv_hom_f]

private theorem underlying_ε :
    ε (underlying σ) = ε (genericFiber X) := by
  apply ObjectProperty.hom_ext
  unfold underlying
  rw [comp_ε, genericFiberFunctor_ε, ObjectProperty.FullSubcategory.comp_hom]
  erw [FrobeniusModuleCat.forgetFiniteProjective_ε_hom, Category.id_comp]
  rw [FrobeniusModuleCat.forgetFiniteProjective_map_hom,
    unitComparison_hom_hom, unitFrobeniusIso_hom_hom_f]

private theorem underlying_η :
    η (underlying σ) = η (genericFiber X) := by
  apply ObjectProperty.hom_ext
  unfold underlying
  rw [comp_η, genericFiberFunctor_η, ObjectProperty.FullSubcategory.comp_hom]
  erw [FrobeniusModuleCat.forgetFiniteProjective_η_hom, Category.comp_id]
  rw [FrobeniusModuleCat.forgetFiniteProjective_map_hom,
    unitComparison_inv_hom, unitFrobeniusIso_inv_hom_f]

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

-- Resolve the composite before specializing the source and target categories.
private abbrev compositeLax {A : Type _} {B : Type _} [Category.{_} A] [Category.{_} B]
    [MonoidalCategory A] [MonoidalCategory B] (L R : A ⥤ B) [L.Monoidal] [R.Monoidal] :
    (Inserter.IsoInserter.forget L R ⋙ L).LaxMonoidal := inferInstance

open WithRationalHom in
/-- Passing to rational maps is strictly monoidal. Both comparisons are identities. -/
instance instMonoidalToWithRationalHom : (toWithRationalHom σ).Monoidal := by
  -- Compute the comparisons at abstract functors before specializing to generic fibers.
  let composite {A : Type _} {B : Type _} [Category.{_} A] [Category.{_} B]
    [MonoidalCategory A] [MonoidalCategory B] (L R : A ⥤ B) [L.Monoidal] [R.Monoidal] :
      (Inserter.IsoInserter.forget L R ⋙ L).LaxMonoidal := inferInstance
  have forgetCompLeft_ε {A : Type _} {B : Type _} [Category.{_} A] [Category.{_} B]
      [MonoidalCategory A] [MonoidalCategory B] (L R : A ⥤ B) [L.Monoidal] [R.Monoidal] :
      ε (Inserter.IsoInserter.forget L R ⋙ L) = ε L := by
    rw [comp_ε, Inserter.IsoInserter.forget_ε,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have forgetCompLeft_μ {A : Type _} {B : Type _} [Category.{_} A] [Category.{_} B]
      [MonoidalCategory A] [MonoidalCategory B] (L R : A ⥤ B) [L.Monoidal] [R.Monoidal]
      (E F : Inserter.IsoInserter L R) :
      μ (Inserter.IsoInserter.forget L R ⋙ L) E F = μ L E.obj.obj F.obj.obj := by
    rw [comp_μ, Inserter.IsoInserter.forget_μ]
    -- The projection of an object is its underlying bundle.
    exact (congrArg (fun f ↦ μ L E.obj.obj F.obj.obj ≫ f)
      (CategoryTheory.Functor.map_id L (E.obj.obj ⊗ F.obj.obj))).trans (Category.comp_id _)
  letI : (forgetBundle σ ⋙ genericFiber X).LaxMonoidal := composite (genericFiber X)
    (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)
  have hε := forgetCompLeft_ε (genericFiber X)
    (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)
  have hμ := forgetCompLeft_μ (genericFiber X)
    (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)
  let i : toWithRationalHom σ ⋙ genericFiberFunctor σ ⋙
      FrobeniusModuleCat.forgetFiniteProjective σ.hom.functionFieldMap.hom ≅
      forgetBundle σ ⋙ genericFiber X :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro A B f
      -- The two composite functors have definitionally equal generic fibers.
      erw [Category.comp_id, Category.id_comp, Functor.comp_map, underlying_map,
        toWithRationalHom_map_fiberMap]
      rfl)
  exact (Functor.CoreMonoidal.ofFaithful i (Iso.refl _) (fun _ _ ↦ Iso.refl _) (by
    -- Unfold the common underlying module of the two unit objects.
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, underlying_ε, hε]) (by
    intro E F
    -- The comparisons identify the generic fibers of the same bundle tensor product.
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, id_tensorHom_id,
      Category.id_comp, underlying_μ, hμ]
    rfl)).toMonoidal

-- The identity comparisons in ofFaithful identify the two orders of applying
-- toWithRationalHom and taking tensor products or the unit by definitional equality.
@[simp] theorem toWithRationalHom_μ (E F : RationalDifferenceConnection σ) :
    μ (toWithRationalHom σ) E F = 𝟙 ((toWithRationalHom σ).obj (E ⊗ F)) := by
  let _ : (forgetBundle σ ⋙ genericFiber X).LaxMonoidal := compositeLax (genericFiber X)
    (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)
  erw [instMonoidalToWithRationalHom, Functor.CoreMonoidal.toMonoidal_toLaxMonoidal,
    Functor.CoreMonoidal.toLaxMonoidal_μ,
    Functor.CoreMonoidal.ofFaithful_μIso (G := forgetBundle σ ⋙ genericFiber X)]
  rfl

@[simp] theorem toWithRationalHom_δ (E F : RationalDifferenceConnection σ) :
    δ (toWithRationalHom σ) E F = 𝟙 ((toWithRationalHom σ).obj (E ⊗ F)) := by
  let _ : (forgetBundle σ ⋙ genericFiber X).LaxMonoidal := compositeLax (genericFiber X)
    (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)
  erw [instMonoidalToWithRationalHom, Functor.CoreMonoidal.toMonoidal_toOplaxMonoidal,
    Functor.CoreMonoidal.toOplaxMonoidal_δ,
    Functor.CoreMonoidal.ofFaithful_μIso (G := forgetBundle σ ⋙ genericFiber X)]
  rfl

@[simp] theorem toWithRationalHom_ε :
    ε (toWithRationalHom σ) = 𝟙 ((toWithRationalHom σ).obj (𝟙_ _)) := by
  let _ : (forgetBundle σ ⋙ genericFiber X).LaxMonoidal := compositeLax (genericFiber X)
    (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)
  erw [instMonoidalToWithRationalHom, Functor.CoreMonoidal.toMonoidal_toLaxMonoidal,
    Functor.CoreMonoidal.toLaxMonoidal_ε,
    Functor.CoreMonoidal.ofFaithful_εIso (G := forgetBundle σ ⋙ genericFiber X)]
  rfl

@[simp] theorem toWithRationalHom_η :
    η (toWithRationalHom σ) = 𝟙 ((toWithRationalHom σ).obj (𝟙_ _)) := by
  let _ : (forgetBundle σ ⋙ genericFiber X).LaxMonoidal := compositeLax (genericFiber X)
    (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)
  erw [instMonoidalToWithRationalHom, Functor.CoreMonoidal.toMonoidal_toOplaxMonoidal,
    Functor.CoreMonoidal.toOplaxMonoidal_η,
    Functor.CoreMonoidal.ofFaithful_εIso (G := forgetBundle σ ⋙ genericFiber X)]
  rfl

-- Taking the tensor or unit before or after passage to rational maps gives definitionally
-- equal objects. Use `erw` to cancel the identity comparisons across those presentations.
/-- Tensoring regular maps commutes with passing to rational horizontal maps. -/
@[simp↓] theorem toWithRationalHom_map_tensorHom (f : E ⟶ E') (g : F ⟶ F') :
    (toWithRationalHom σ).map (f ⊗ₘ g) =
      (toWithRationalHom σ).map f ⊗ₘ (toWithRationalHom σ).map g := by
  simp only [map_tensor, toWithRationalHom_δ, toWithRationalHom_μ]
  erw [Category.id_comp, Category.comp_id]

@[simp↓] theorem toWithRationalHom_map_whiskerLeft (E : RationalDifferenceConnection σ)
    (g : F ⟶ F') :
    (toWithRationalHom σ).map (E ◁ g) =
      (toWithRationalHom σ).obj E ◁ (toWithRationalHom σ).map g := by
  simp only [map_whiskerLeft, toWithRationalHom_δ, toWithRationalHom_μ]
  erw [Category.id_comp, Category.comp_id]

@[simp↓] theorem toWithRationalHom_map_whiskerRight (f : E ⟶ E')
    (F : RationalDifferenceConnection σ) :
    (toWithRationalHom σ).map (f ▷ F) =
      (toWithRationalHom σ).map f ▷ (toWithRationalHom σ).obj F := by
  simp only [map_whiskerRight, toWithRationalHom_δ, toWithRationalHom_μ]
  erw [Category.id_comp, Category.comp_id]

@[simp↓] theorem toWithRationalHom_map_associator_hom (E F G : RationalDifferenceConnection σ) :
    (toWithRationalHom σ).map (α_ E F G).hom =
      (α_ ((toWithRationalHom σ).obj E) ((toWithRationalHom σ).obj F)
        ((toWithRationalHom σ).obj G)).hom := by
  simp only [map_associator, toWithRationalHom_δ, toWithRationalHom_μ]
  erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp,
    Category.comp_id]

@[simp↓] theorem toWithRationalHom_map_associator_inv (E F G : RationalDifferenceConnection σ) :
    (toWithRationalHom σ).map (α_ E F G).inv =
      (α_ ((toWithRationalHom σ).obj E) ((toWithRationalHom σ).obj F)
        ((toWithRationalHom σ).obj G)).inv := by
  simp only [map_associator_inv, toWithRationalHom_δ, toWithRationalHom_μ]
  erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp,
    Category.comp_id]

-- Keep the four unitor formulas out of the simp set. The lax and oplax
-- unitality rules expand the unitors on the right back into mapped unitors.
theorem toWithRationalHom_map_leftUnitor_hom (E : RationalDifferenceConnection σ) :
    (toWithRationalHom σ).map (λ_ E).hom =
      (λ_ ((toWithRationalHom σ).obj E)).hom := by
  simp only [map_leftUnitor, toWithRationalHom_δ, toWithRationalHom_η]
  erw [id_whiskerRight, Category.id_comp, Category.id_comp]

theorem toWithRationalHom_map_leftUnitor_inv (E : RationalDifferenceConnection σ) :
    (toWithRationalHom σ).map (λ_ E).inv =
      (λ_ ((toWithRationalHom σ).obj E)).inv := by
  simp only [map_leftUnitor_inv, toWithRationalHom_ε, toWithRationalHom_μ]
  erw [id_whiskerRight, Category.comp_id]

theorem toWithRationalHom_map_rightUnitor_hom (E : RationalDifferenceConnection σ) :
    (toWithRationalHom σ).map (ρ_ E).hom =
      (ρ_ ((toWithRationalHom σ).obj E)).hom := by
  simp only [map_rightUnitor, toWithRationalHom_δ, toWithRationalHom_η]
  erw [whiskerLeft_id, Category.id_comp, Category.id_comp]

theorem toWithRationalHom_map_rightUnitor_inv (E : RationalDifferenceConnection σ) :
    (toWithRationalHom σ).map (ρ_ E).inv =
      (ρ_ ((toWithRationalHom σ).obj E)).inv := by
  simp only [map_rightUnitor_inv, toWithRationalHom_ε, toWithRationalHom_μ]
  erw [whiskerLeft_id, Category.comp_id]

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
