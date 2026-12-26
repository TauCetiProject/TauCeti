/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic

/-!
# Tensor products of rational difference connections

The tensor connection on the tensor product of bundles acts by the tensor of the
connection isomorphisms in generic fibres. The generic fibre comparison with the
tensor of Frobenius modules uses monoidality of pullback to the generic point.
It carries the componentwise semilinear action to the action of the tensor connection.
The two tensor functors, on regular and rational horizontal maps, agree under passage
to rational maps.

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
  erw [tensorFrobeniusIso, FrobeniusModuleCat.isoMk_hom_hom_f, Functor.mapIso_hom, μIso_hom,
    ObjectProperty.ι_map]

@[simp] theorem tensorFrobeniusIso_inv_hom_f :
    (E.tensorFrobeniusIso F).inv.hom.f = (δ (genericFiber X) E.bundle F.bundle).hom := by
  erw [tensorFrobeniusIso, FrobeniusModuleCat.isoMk_inv_hom_f, Functor.mapIso_inv, μIso_inv,
    ObjectProperty.ι_map]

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
  erw [FrobeniusModuleCat.tensor_frobenius_tmul, tensorFrobeniusIso_hom_hom_f] at h
  exact h.symm

variable {E F}

/-- Forgetting the connection recovers the tensor of the bundle maps. -/
theorem forgetBundle_map_tensorHom (f : E ⟶ E') (g : F ⟶ F') :
    (forgetBundle σ).map (tensorHom f g) = (forgetBundle σ).map f ⊗ₘ (forgetBundle σ).map g := by
  rw [tensorHom, forgetBundle_map]
  exact homMk_hom_hom _ _

@[simp] theorem tensorHom_hom_hom (f : E ⟶ E') (g : F ⟶ F') :
    (tensorHom f g).hom.hom = f.hom.hom ⊗ₘ g.hom.hom :=
  forgetBundle_map_tensorHom f g

@[simp] theorem tensorHom_id (E F : RationalDifferenceConnection σ) :
    tensorHom (𝟙 E) (𝟙 F) = 𝟙 (E.tensor F) := by
  apply (forgetBundle σ).map_injective
  simp only [forgetBundle_map_tensorHom, CategoryTheory.Functor.map_id]
  exact MonoidalCategory.id_tensorHom_id _ _

@[reassoc] theorem tensorHom_comp {E'' F'' : RationalDifferenceConnection σ}
    (f : E ⟶ E') (g : F ⟶ F') (f' : E' ⟶ E'') (g' : F' ⟶ F'') :
    tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') := by
  apply (forgetBundle σ).map_injective
  simp only [CategoryTheory.Functor.map_comp, forgetBundle_map_tensorHom]
  exact tensorHom_comp_tensorHom _ _ _ _

/-- Naturality of the Frobenius comparison in two regular horizontal maps. -/
@[reassoc]
theorem tensorFrobeniusIso_naturality (f : E ⟶ E') (g : F ⟶ F') :
    (((toWithRationalHom σ).map f).hom.hom ⊗ₘ ((toWithRationalHom σ).map g).hom.hom) ≫
      (E'.tensorFrobeniusIso F').hom =
    (E.tensorFrobeniusIso F).hom ≫ ((toWithRationalHom σ).map (tensorHom f g)).hom.hom := by
  apply FrobeniusModuleCat.hom_ext
  erw [FrobeniusModuleCat.comp_hom_f, FrobeniusModuleCat.comp_hom_f,
    FrobeniusModuleCat.tensorHom_hom_f, tensorFrobeniusIso_hom_hom_f,
    tensorFrobeniusIso_hom_hom_f]
  simp only [← WithRationalHom.fiberMap_hom, toWithRationalHom_map_fiberMap]
  have h := congrArg (fun u ↦ u.hom)
    (μ_natural (genericFiber X) ((forgetBundle σ).map f) ((forgetBundle σ).map g))
  rw [← forgetBundle_map_tensorHom] at h
  exact h

variable (σ) in
/-- Tensor product of rational difference connections as a functor of two variables. -/
-- The object projection must reduce in the statement of `tensorFunctor_map`.
@[expose]
def tensorFunctor : RationalDifferenceConnection σ × RationalDifferenceConnection σ ⥤
    RationalDifferenceConnection σ where
  obj p := p.1.tensor p.2
  map f := tensorHom f.1 f.2
  map_id _ := tensorHom_id _ _
  map_comp f g := (tensorHom_comp f.1 f.2 g.1 g.2).symm

@[simp] theorem tensorFunctor_obj (p : RationalDifferenceConnection σ ×
    RationalDifferenceConnection σ) :
    (tensorFunctor σ).obj p = p.1.tensor p.2 := rfl

@[simp] theorem tensorFunctor_map {p q : RationalDifferenceConnection σ ×
    RationalDifferenceConnection σ} (f : p ⟶ q) :
    (tensorFunctor σ).map f = tensorHom f.1 f.2 := rfl

/-- Tensor rational horizontal maps by transporting their tensor through the comparison. -/
def WithRationalHom.tensorHom {A B C D : WithRationalHom σ} (f : A ⟶ C) (g : B ⟶ D) :
    (toWithRationalHom σ).obj (A.tensor B) ⟶ (toWithRationalHom σ).obj (C.tensor D) :=
  InducedCategory.homMk <| ObjectProperty.homMk <|
    (A.tensorFrobeniusIso B).inv ≫ (f.hom.hom ⊗ₘ g.hom.hom) ≫ (C.tensorFrobeniusIso D).hom

/-- The comparison is natural for arbitrary rational horizontal maps. -/
@[reassoc]
theorem WithRationalHom.tensorFrobeniusIso_naturality {A B C D : WithRationalHom σ}
    (f : A ⟶ C) (g : B ⟶ D) :
    (f.hom.hom ⊗ₘ g.hom.hom) ≫ (C.tensorFrobeniusIso D).hom =
      (A.tensorFrobeniusIso B).hom ≫ (WithRationalHom.tensorHom f g).hom.hom :=
  ((A.tensorFrobeniusIso B).hom_inv_id_assoc _).symm

/-- Passing to rational maps preserves the tensor of regular horizontal maps. -/
@[simp]
theorem toWithRationalHom_map_tensorHom (f : E ⟶ E') (g : F ⟶ F') :
    (toWithRationalHom σ).map (tensorHom f g) =
      WithRationalHom.tensorHom ((toWithRationalHom σ).map f) ((toWithRationalHom σ).map g) := by
  apply InducedCategory.hom_ext
  apply ObjectProperty.hom_ext
  apply (cancel_epi (E.tensorFrobeniusIso F).hom).mp
  exact (tensorFrobeniusIso_naturality f g).symm.trans
    (WithRationalHom.tensorFrobeniusIso_naturality _ _)

@[simp]
theorem WithRationalHom.tensorHom_id (A B : WithRationalHom σ) :
    WithRationalHom.tensorHom (𝟙 A) (𝟙 B) = 𝟙 ((toWithRationalHom σ).obj (A.tensor B)) := by
  apply InducedCategory.hom_ext
  apply ObjectProperty.hom_ext
  change (A.tensorFrobeniusIso B).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (A.tensorFrobeniusIso B).hom = 𝟙 _
  rw [id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

@[reassoc]
theorem WithRationalHom.tensorHom_comp {A B C D G H : WithRationalHom σ}
    (f : A ⟶ C) (g : B ⟶ D) (f' : C ⟶ G) (g' : D ⟶ H) :
    WithRationalHom.tensorHom f g ≫ WithRationalHom.tensorHom f' g' =
      WithRationalHom.tensorHom (f ≫ f') (g ≫ g') := by
  apply InducedCategory.hom_ext
  apply ObjectProperty.hom_ext
  change ((A.tensorFrobeniusIso B).inv ≫ (f.hom.hom ⊗ₘ g.hom.hom) ≫
    (C.tensorFrobeniusIso D).hom) ≫ (C.tensorFrobeniusIso D).inv ≫
      (f'.hom.hom ⊗ₘ g'.hom.hom) ≫ (G.tensorFrobeniusIso H).hom = _
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc]
  rfl

variable (σ) in
/-- Tensor product on the category with rational horizontal morphisms. -/
-- Expose the object projection for the dependent map formula below.
@[expose]
def WithRationalHom.tensorFunctor : WithRationalHom σ × WithRationalHom σ ⥤ WithRationalHom σ where
  obj p := (toWithRationalHom σ).obj (p.1.tensor p.2)
  map f := WithRationalHom.tensorHom f.1 f.2
  map_id _ := WithRationalHom.tensorHom_id _ _
  map_comp f g := (WithRationalHom.tensorHom_comp f.1 f.2 g.1 g.2).symm

@[simp] theorem WithRationalHom.tensorFunctor_obj (p : WithRationalHom σ × WithRationalHom σ) :
    (WithRationalHom.tensorFunctor σ).obj p = (toWithRationalHom σ).obj (p.1.tensor p.2) := rfl

@[simp] theorem WithRationalHom.tensorFunctor_map {p q : WithRationalHom σ × WithRationalHom σ}
    (f : p ⟶ q) :
    (WithRationalHom.tensorFunctor σ).map f = WithRationalHom.tensorHom f.1 f.2 := rfl

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
