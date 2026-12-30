/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.LocalizedSingle
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Single
public import TauCeti.CategoryTheory.ObjectProperty.Homology
import TauCeti.Algebra.Homology.Single.Cokernel
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-!
# Flat resolutions and `Tor₀`

A K-flat complex `P` with a quasi-isomorphism `P ⟶ X[0]` computes the objects `Tor_n(X, Y)` of
`TauCeti.derivedTor` as the homology of `P ⊗ Y`. Hence every property of objects which passes to
subobjects and quotients and holds for all tensor products `Z ⊗ Y` holds for all `Tor_n(X, Y)`.

If every object has such a resolution by flat objects in nonpositive degrees
(`TauCeti.HasFlatResolutions`), then `Tor_n(X, Y)` vanishes in negative homological degrees, so
`Tor₀(-, Y)` is right exact. When the tensor product is right exact as well, the canonical morphism
`Tor₀(X, Y) ⟶ X ⊗ Y` is an isomorphism: it is one for flat `X`, and every `X` is the cokernel of a
morphism of flat objects. It follows that `X` is flat if and only if `Tor₁(X, -)` vanishes.

## Main declarations

* `CochainComplex.homologyDerivedTensorSingleIso`: the homology of `X ⊗ᴸ Y` is that of `P ⊗ Y`.
* `CategoryTheory.ObjectProperty.prop_derivedTor_of_forall_prop_tensor_left`,
  `CategoryTheory.ObjectProperty.prop_derivedTor_of_forall_prop_tensor_right`: `Tor` inherits
  properties of tensor products.
* `TauCeti.derivedTorZeroHom`: the canonical morphism `Tor₀(X, Y) ⟶ X ⊗ Y`. It is invertible if `X`
  is flat (`TauCeti.isIso_derivedTorZeroHom_app_app_of_flat_left`).
* `TauCeti.derivedTorZeroIso`: the natural isomorphism `Tor₀(X, Y) ≅ X ⊗ Y`.
* `TauCeti.preservesFiniteLimits_tensorLeft_iff_isZero_derivedTor_one`: the `Tor₁` criterion for
  flatness.

## References

* [Stacks Project, Section 20.26](https://stacks.math.columbia.edu/tag/06Y7)
-/

public section

noncomputable section

universe w

open CategoryTheory Functor Limits HomologicalComplex Pretriangulated DerivedCategory
open scoped MonoidalCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

open TauCeti

namespace CochainComplex

variable {X : C} (P : CochainComplex C ℤ) [P.IsKFlat]
  (π : P ⟶ (HomologicalComplex.single C (.up ℤ) 0).obj X) [QuasiIso π]

/-- The homology of `X ⊗ᴸ Y` is the homology of `P ⊗ Y`, for a K-flat resolution `P` of `X`. -/
def homologyDerivedTensorSingleIso (Y : C) (m : ℤ) :
    (homologyFunctor C m).obj (((derivedTensor C).obj
        ((DerivedCategory.singleFunctor C 0).obj X)).obj
          ((DerivedCategory.singleFunctor C 0).obj Y)) ≅
      (((MonoidalCategory.tensorRight Y).mapHomologicalComplex (.up ℤ)).obj P).homology m :=
  (homologyFunctor C m).mapIso ((((derivedTensor C).mapIso (asIso (Q.map π))).app
      (Q.obj ((HomologicalComplex.single C (.up ℤ) 0).obj Y))).symm ≪≫
        CochainComplex.derivedTensorKFlatLeftIso P _) ≪≫
    (homologyFunctorFactors C m).app _ ≪≫
    HomologicalComplex.homologyMapIso (HomologicalComplex.tensorSingleIso P Y).symm m

/-- The isomorphism `homologyDerivedTensorSingleIso` is induced by `X ⊗ᴸ Y ⟵ P ⊗ᴸ Y ⟶ P ⊗ Y[0]`,
where the first morphism is given by `π` and the second one is the counit of the derived tensor
product. -/
lemma homologyDerivedTensorSingleIso_hom (Y : C) (m : ℤ) :
    (homologyDerivedTensorSingleIso P π Y m).hom =
      (homologyFunctor C m).map (inv (((derivedTensor C).map (Q.map π)).app
          (Q.obj ((HomologicalComplex.single C (.up ℤ) 0).obj Y))) ≫
        ((derivedTensorCounit C).app P).app ((HomologicalComplex.single C (.up ℤ) 0).obj Y)) ≫
      (homologyFunctorFactors C m).hom.app (P ⊗ (HomologicalComplex.single C (.up ℤ) 0).obj Y) ≫
        HomologicalComplex.homologyMap (HomologicalComplex.tensorSingleIso P Y).inv m := by
  simp [homologyDerivedTensorSingleIso]

/-- A morphism `u : X ⊗ᴸ Y ⟶ X' ⊗ᴸ Y'` which corresponds to a morphism
`t : P ⊗ Y[0] ⟶ P' ⊗ Y'[0]` of complexes induces on homology the morphism corresponding to `t`. -/
private lemma homologyMap_comp_homologyDerivedTensorSingleIso_hom {X' Y Y' : C}
    (P' : CochainComplex C ℤ) [P'.IsKFlat]
    (π' : P' ⟶ (HomologicalComplex.single C (.up ℤ) 0).obj X') [QuasiIso π']
    (u : ((derivedTensor C).obj ((DerivedCategory.singleFunctor C 0).obj X)).obj
        ((DerivedCategory.singleFunctor C 0).obj Y) ⟶
      ((derivedTensor C).obj ((DerivedCategory.singleFunctor C 0).obj X')).obj
        ((DerivedCategory.singleFunctor C 0).obj Y'))
    (t : P ⊗ (HomologicalComplex.single C (.up ℤ) 0).obj Y ⟶
      P' ⊗ (HomologicalComplex.single C (.up ℤ) 0).obj Y')
    (v : ((MonoidalCategory.tensorRight Y).mapHomologicalComplex (.up ℤ)).obj P ⟶
      ((MonoidalCategory.tensorRight Y').mapHomologicalComplex (.up ℤ)).obj P')
    (hu : u ≫ inv (((derivedTensor C).map (Q.map π')).app
          (Q.obj ((HomologicalComplex.single C (.up ℤ) 0).obj Y'))) ≫
        ((derivedTensorCounit C).app P').app ((HomologicalComplex.single C (.up ℤ) 0).obj Y') =
      (inv (((derivedTensor C).map (Q.map π)).app
          (Q.obj ((HomologicalComplex.single C (.up ℤ) 0).obj Y))) ≫
        ((derivedTensorCounit C).app P).app ((HomologicalComplex.single C (.up ℤ) 0).obj Y)) ≫
          Q.map t)
    (hv : t ≫ (HomologicalComplex.tensorSingleIso P' Y').inv =
      (HomologicalComplex.tensorSingleIso P Y).inv ≫ v) (m : ℤ) :
    (homologyFunctor C m).map u ≫ (homologyDerivedTensorSingleIso P' π' Y' m).hom =
      (homologyDerivedTensorSingleIso P π Y m).hom ≫ HomologicalComplex.homologyMap v m := by
  have h : (homologyFunctor C m).map (Q.map t) ≫ (homologyFunctorFactors C m).hom.app _ =
      (homologyFunctorFactors C m).hom.app _ ≫ HomologicalComplex.homologyMap t m :=
    (homologyFunctorFactors C m).hom.naturality t
  rw [homologyDerivedTensorSingleIso_hom, homologyDerivedTensorSingleIso_hom,
    ← Functor.map_comp_assoc, hu, Functor.map_comp_assoc, reassoc_of% h,
    Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, hv]

/-- The isomorphism `homologyDerivedTensorSingleIso` is natural in `Y`. -/
@[reassoc]
lemma homologyDerivedTensorSingleIso_hom_naturality_right {Y Y' : C} (g : Y ⟶ Y') (m : ℤ) :
    (homologyFunctor C m).map (((derivedTensor C).obj
        ((DerivedCategory.singleFunctor C 0).obj X)).map
          ((DerivedCategory.singleFunctor C 0).map g)) ≫
          (homologyDerivedTensorSingleIso P π Y' m).hom =
      (homologyDerivedTensorSingleIso P π Y m).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((MonoidalCategory.tensoringRight C).map g)
          (.up ℤ)).app P) m := by
  let s := (HomologicalComplex.single C (.up ℤ) 0).map g
  let α (Y : C) := ((derivedTensor C).map (Q.map π)).app
    (Q.obj ((HomologicalComplex.single C (.up ℤ) 0).obj Y))
  let ε (Y : C) : ((derivedTensor C).obj (Q.obj P)).obj
      (Q.obj ((HomologicalComplex.single C (.up ℤ) 0).obj Y)) ⟶
        Q.obj (P ⊗ (HomologicalComplex.single C (.up ℤ) 0).obj Y) :=
    ((derivedTensorCounit C).app P).app ((HomologicalComplex.single C (.up ℤ) 0).obj Y)
  refine homologyMap_comp_homologyDerivedTensorSingleIso_hom P π P π _ (𝟙 P ⊗ₘ s) _ ?_ ?_ m
  · -- the comparison `X ⊗ᴸ Y ≅ P ⊗ᴸ Y ≅ P ⊗ Y[0]` is natural in `Y`
    have hα : ((derivedTensor C).obj (Q.obj P)).map (Q.map s) ≫ α Y' =
        α Y ≫ ((derivedTensor C).obj ((DerivedCategory.singleFunctor C 0).obj X)).map
          ((DerivedCategory.singleFunctor C 0).map g) :=
      ((derivedTensor C).map (Q.map π)).naturality (Q.map s)
    have hε : ((derivedTensor C).obj (Q.obj P)).map (Q.map s) ≫ ε Y' = ε Y ≫ Q.map (𝟙 P ⊗ₘ s) := by
      simpa using derivedTensorCounit_naturality (𝟙 P) s
    rw [Category.assoc, ← hε, IsIso.eq_inv_comp, ← reassoc_of% hα, IsIso.hom_inv_id_assoc]
  · rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact HomologicalComplex.tensorSingleIso_hom_naturality_right g

/-- The isomorphism `homologyDerivedTensorSingleIso` is natural in `X` and the resolution: let
`φ : P ⟶ P'` be a morphism of K-flat resolutions over `f : X ⟶ X'`. Then the morphism induced by `f`
on the homology of `X ⊗ᴸ Y` corresponds to the one induced by `φ ⊗ Y`. -/
@[reassoc]
lemma homologyDerivedTensorSingleIso_hom_naturality_left {X' : C} (P' : CochainComplex C ℤ)
    [P'.IsKFlat] (π' : P' ⟶ (HomologicalComplex.single C (.up ℤ) 0).obj X') [QuasiIso π']
    (f : X ⟶ X') (φ : P ⟶ P')
    (h : φ ≫ π' = π ≫ (HomologicalComplex.single C (.up ℤ) 0).map f) (Y : C) (m : ℤ) :
    (homologyFunctor C m).map (((derivedTensor C).map
        ((DerivedCategory.singleFunctor C 0).map f)).app
          ((DerivedCategory.singleFunctor C 0).obj Y)) ≫
          (homologyDerivedTensorSingleIso P' π' Y m).hom =
      (homologyDerivedTensorSingleIso P π Y m).hom ≫ HomologicalComplex.homologyMap
        (((MonoidalCategory.tensorRight Y).mapHomologicalComplex (.up ℤ)).map φ) m := by
  let S := (HomologicalComplex.single C (.up ℤ) 0).obj Y
  let ε (K : CochainComplex C ℤ) : ((derivedTensor C).obj (Q.obj K)).obj (Q.obj S) ⟶
      Q.obj (K ⊗ S) := ((derivedTensorCounit C).app K).app S
  refine homologyMap_comp_homologyDerivedTensorSingleIso_hom P π P' π' _ (φ ⊗ₘ 𝟙 S) _ ?_ ?_ m
  · -- the comparison `X ⊗ᴸ Y ≅ P ⊗ᴸ Y ≅ P ⊗ Y[0]` is natural in `X` and `P`
    have hα : ((derivedTensor C).map (Q.map φ)).app (Q.obj S) ≫
          ((derivedTensor C).map (Q.map π')).app (Q.obj S) =
        ((derivedTensor C).map (Q.map π)).app (Q.obj S) ≫
          ((derivedTensor C).map ((DerivedCategory.singleFunctor C 0).map f)).app
            ((DerivedCategory.singleFunctor C 0).obj Y) := by
      have h' := congr(((derivedTensor C).map (Q.map $h)).app (Q.obj S))
      simp only [Functor.map_comp, NatTrans.comp_app] at h'
      -- `singleFunctor C 0` is by definition the composite of `single C (.up ℤ) 0` and `Q`
      exact h'
    have hε : ((derivedTensor C).map (Q.map φ)).app (Q.obj S) ≫ ε P' = ε P ≫ Q.map (φ ⊗ₘ 𝟙 S) := by
      simpa using derivedTensorCounit_naturality φ (𝟙 S)
    rw [Category.assoc, ← hε, IsIso.eq_inv_comp, ← reassoc_of% hα, IsIso.hom_inv_id_assoc]
  · rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact HomologicalComplex.tensorSingleIso_hom_naturality_left φ

include π in
/-- `X ⊗ᴸ Y` has no homology in positive cohomological degrees if `X` has a K-flat resolution in
nonpositive degrees. -/
lemma isZero_homology_derivedTensor_single_single_of_isStrictlyLE [P.IsStrictlyLE 0] (Y : C) {m : ℤ}
    (hm : 0 < m) : IsZero ((homologyFunctor C m).obj
      (((derivedTensor C).obj ((DerivedCategory.singleFunctor C 0).obj X)).obj
        ((DerivedCategory.singleFunctor C 0).obj Y))) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ _
    ((MonoidalCategory.tensorRight Y).map_isZero (P.isZero_of_isStrictlyLE 0 m))).of_iso
      (homologyDerivedTensorSingleIso P π Y m)

end CochainComplex

namespace CategoryTheory.ObjectProperty

/-- A property of objects which is inherited by subobjects and quotients, and which holds for all
tensor products `Z ⊗ Y`, holds for `Tor_n(X, Y)`. -/
lemma prop_derivedTor_of_forall_prop_tensor_left (W : ObjectProperty C) [W.IsClosedUnderSubobjects]
    [W.IsClosedUnderQuotients] (X Y : C) (hW : ∀ Z : C, W (Z ⊗ Y)) (n : ℕ) :
    W (((derivedTor C n).obj X).obj Y) := by
  obtain ⟨P, π, _, _⟩ := CochainComplex.exists_quasiIso_isKFlat_of_hasLeftResolutions
    ((HomologicalComplex.single C (.up ℤ) 0).obj X)
  exact W.prop_of_iso (P.homologyDerivedTensorSingleIso π Y _).symm
    (W.prop_homology_of_prop_X₂ (hW _))

/-- A property of objects which is inherited by subobjects and quotients, and which holds for all
tensor products `X ⊗ Z`, holds for `Tor_n(X, Y)`. -/
lemma prop_derivedTor_of_forall_prop_tensor_right (W : ObjectProperty C)
    [W.IsClosedUnderSubobjects] [W.IsClosedUnderQuotients] (X Y : C) (hW : ∀ Z : C, W (X ⊗ Z))
    (n : ℕ) : W (((derivedTor C n).obj X).obj Y) :=
  W.prop_of_iso (((derivedTorBraiding C n).app X).app Y).symm
    (W.prop_derivedTor_of_forall_prop_tensor_left Y X (fun Z ↦ W.prop_of_iso (β_ X Z) (hW Z)) n)

end CategoryTheory.ObjectProperty

namespace TauCeti

-- The comparison `H⁰(X ⊗ᴸ Y) ⟶ X ⊗ Y`, stated in degree `0` rather than the degree `-(0 : ℕ)` of
-- the definition of `Tor₀`.
private def homologyZeroToTensor (X Y : C) : (homologyFunctor C 0).obj
    (((derivedTensor C).obj ((singleFunctor C 0).obj X)).obj ((singleFunctor C 0).obj Y)) ⟶ X ⊗ Y :=
  (homologyFunctor C 0).map (((derivedTensorCounit C).app
      ((HomologicalComplex.single C (.up ℤ) 0).obj X)).app
        ((HomologicalComplex.single C (.up ℤ) 0).obj Y) ≫ (tensorSingleIso X Y 0 0).hom) ≫
    (singleFunctorCompHomologyFunctorIso C 0).hom.app (X ⊗ Y)

private lemma homologyZeroToTensor_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (homologyFunctor C 0).map (((derivedTensor C).map ((singleFunctor C 0).map f)).app _ ≫
      ((derivedTensor C).obj _).map ((singleFunctor C 0).map g)) ≫ homologyZeroToTensor X' Y' =
      homologyZeroToTensor X Y ≫ (f ⊗ₘ g) := by
  -- `singleFunctor C 0` is by definition the composite of `single C (.up ℤ) 0` and `Q`; the two
  -- naturality statements are given here in terms of `singleFunctor`
  have h₁ : ((derivedTensor C).map ((singleFunctor C 0).map f)).app ((singleFunctor C 0).obj Y) ≫
      ((derivedTensor C).obj ((singleFunctor C 0).obj X')).map ((singleFunctor C 0).map g) ≫
        ((derivedTensorCounit C).app ((HomologicalComplex.single C (.up ℤ) 0).obj X')).app
          ((HomologicalComplex.single C (.up ℤ) 0).obj Y') = _ :=
    derivedTensorCounit_naturality ((HomologicalComplex.single C (.up ℤ) 0).map f)
      ((HomologicalComplex.single C (.up ℤ) 0).map g)
  have h₂ : Q.map ((HomologicalComplex.single C (.up ℤ) 0).map f ⊗ₘ
      (HomologicalComplex.single C (.up ℤ) 0).map g) ≫ (tensorSingleIso X' Y' 0 0).hom =
        (tensorSingleIso X Y 0 0).hom ≫ (singleFunctor C 0).map (f ⊗ₘ g) :=
    tensorSingleIso_hom_naturality 0 0 f g
  have h₃ := (singleFunctorCompHomologyFunctorIso C 0).hom.naturality (f ⊗ₘ g)
  have h₄ : (((derivedTensor C).map ((singleFunctor C 0).map f)).app _ ≫
      ((derivedTensor C).obj _).map ((singleFunctor C 0).map g)) ≫
        ((derivedTensorCounit C).app ((HomologicalComplex.single C (.up ℤ) 0).obj X')).app
          ((HomologicalComplex.single C (.up ℤ) 0).obj Y') ≫ (tensorSingleIso X' Y' 0 0).hom =
      (((derivedTensorCounit C).app ((HomologicalComplex.single C (.up ℤ) 0).obj X)).app
          ((HomologicalComplex.single C (.up ℤ) 0).obj Y) ≫ (tensorSingleIso X Y 0 0).hom) ≫
        (singleFunctor C 0).map (f ⊗ₘ g) := by
    simp only [Category.assoc, reassoc_of% h₁, h₂]
  rw [homologyZeroToTensor, homologyZeroToTensor, Category.assoc, ← Functor.map_comp_assoc, h₄,
    Functor.map_comp_assoc]
  exact congrArg _ h₃

variable (C) in
/-- The canonical morphism `Tor₀(X, Y) ⟶ X ⊗ Y`, natural in `X` and `Y`. It is induced by the
morphism from the derived tensor product to the tensor product. -/
def derivedTorZeroHom : derivedTor C 0 ⟶ MonoidalCategory.curriedTensor C where
  app X :=
    { app Y := homologyZeroToTensor X Y
      naturality Y Y' g := by
        rw [derivedTor_obj_map]
        -- the degree `-((0 : ℕ) : ℤ)` in the definition of `Tor₀` reduces to `0`
        simpa using! homologyZeroToTensor_naturality (𝟙 X) g }
  naturality X X' f := by
    ext Y
    rw [NatTrans.comp_app, derivedTor_map_app]
    simpa using! homologyZeroToTensor_naturality f (𝟙 Y)

lemma derivedTorZeroHom_app_app (X Y : C) :
    ((derivedTorZeroHom C).app X).app Y =
      (homologyFunctor C 0).map (((derivedTensorCounit C).app
          ((HomologicalComplex.single C (.up ℤ) 0).obj X)).app
            ((HomologicalComplex.single C (.up ℤ) 0).obj Y) ≫ (tensorSingleIso X Y 0 0).hom) ≫
        (singleFunctorCompHomologyFunctorIso C 0).hom.app (X ⊗ Y) :=
  (rfl)

/-- The canonical morphism `Tor₀(X, Y) ⟶ X ⊗ Y` is invertible if `X` is flat. No flat resolutions
are needed. -/
instance isIso_derivedTorZeroHom_app_app_of_flat_left (X Y : C)
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft X)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft X)] :
    IsIso (((derivedTorZeroHom C).app X).app Y) := by
  have := CochainComplex.isKFlat_single_of_flat X 0
  -- the degree `-((0 : ℕ) : ℤ)` in the definition of `Tor₀` reduces to `0`
  have h : IsIso (homologyZeroToTensor X Y) := by
    rw [homologyZeroToTensor]
    infer_instance
  exact h

/-- Under `Tor₀(X, Y) ⟶ X ⊗ Y`, the symmetry of `Tor₀` corresponds to the braiding of the tensor
product. -/
@[reassoc]
lemma derivedTorBraiding_hom_comp_derivedTorZeroHom (X Y : C) :
    ((derivedTorBraiding C 0).hom.app X).app Y ≫ ((derivedTorZeroHom C).app Y).app X =
      ((derivedTorZeroHom C).app X).app Y ≫ (β_ X Y).hom := by
  have h : ((derivedTensorBraiding C).hom.app ((singleFunctor C 0).obj X)).app
      ((singleFunctor C 0).obj Y) ≫ ((derivedTensorCounit C).app
        ((HomologicalComplex.single C (.up ℤ) 0).obj Y)).app
          ((HomologicalComplex.single C (.up ℤ) 0).obj X) ≫ (tensorSingleIso Y X 0 0).hom =
      (((derivedTensorCounit C).app ((HomologicalComplex.single C (.up ℤ) 0).obj X)).app
        ((HomologicalComplex.single C (.up ℤ) 0).obj Y) ≫ (tensorSingleIso X Y 0 0).hom) ≫
          (singleFunctor C 0).map (β_ X Y).hom :=
    (CochainComplex.derivedTensorBraiding_hom_app_app_comp_counit_assoc _ _ _).trans
      ((_ ≫= Q_map_braiding_hom_comp_tensorSingleIso_hom X Y).trans (Category.assoc _ _ _).symm)
  -- the degree `-((0 : ℕ) : ℤ)` in the definition of `Tor₀` reduces to `0`
  have h' : (homologyFunctor C 0).map (((derivedTensorBraiding C).hom.app
      ((singleFunctor C 0).obj X)).app ((singleFunctor C 0).obj Y)) ≫ homologyZeroToTensor Y X =
        homologyZeroToTensor X Y ≫ (β_ X Y).hom := by
    rw [homologyZeroToTensor, homologyZeroToTensor, ← Functor.map_comp_assoc, h,
      Functor.map_comp_assoc, Category.assoc]
    exact _ ≫= (singleFunctorCompHomologyFunctorIso C 0).hom.naturality (β_ X Y).hom
  rw [derivedTorBraiding_hom_app_app]
  exact h'

variable [HasFlatResolutions C]

/-- `X ⊗ᴸ Y` has no homology in positive cohomological degrees. -/
lemma isZero_homology_derivedTensor_single_single_of_pos (X Y : C) {m : ℤ} (hm : 0 < m) :
    IsZero ((homologyFunctor C m).obj
      (((derivedTensor C).obj ((singleFunctor C 0).obj X)).obj ((singleFunctor C 0).obj Y))) := by
  obtain ⟨P, π, _, _, _, _⟩ := HasFlatResolutions.exists_quasiIso X
  exact P.isZero_homology_derivedTensor_single_single_of_isStrictlyLE π Y hm

/-- `Tor₀(-, Y)` preserves epimorphisms. -/
instance epi_derivedTor_zero_map_app {X X' : C} (g : X ⟶ X') [Epi g] (Y : C) :
    Epi (((derivedTor C 0).map g).app Y) :=
  have hS : (ShortComplex.mk _ _ (kernel.condition g)).ShortExact :=
    { exact := ShortComplex.exact_kernel g }
  (HomologySequence.epi_homologyMap_mor₂_iff _ (map_distinguished
    ((derivedTensor C).flip.obj ((singleFunctor C 0).obj Y)) _ hS.singleTriangle_distinguished)
    _ 1 (by simp)).2 ((isZero_homology_derivedTensor_single_single_of_pos _ Y
      zero_lt_one).eq_of_tgt _ _)

/-- `Tor₀(-, Y)` is right exact. -/
instance preservesFiniteColimits_derivedTor_zero_flip_obj (Y : C) :
    PreservesFiniteColimits ((derivedTor C 0).flip.obj Y) :=
  (preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS ↦
    have := hS.epi_g
    ⟨hS.exact_map_derivedTor_flip_obj Y 0, epi_derivedTor_zero_map_app S.g Y⟩

/-- `Tor₀(X, -)` is right exact. -/
instance preservesFiniteColimits_derivedTor_zero_obj (X : C) :
    PreservesFiniteColimits ((derivedTor C 0).obj X) :=
  preservesFiniteColimits_of_natIso ((derivedTorBraiding C 0).app X).symm

/-- The canonical morphism `Tor₀(X, Y) ⟶ X ⊗ Y` is invertible when the tensor product is right
exact. -/
instance isIso_derivedTorZeroHom
    [∀ X : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft X)] :
    IsIso (derivedTorZeroHom C) := by
  have (X : C) : PreservesFiniteColimits (MonoidalCategory.tensorRight X) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
  have hepi (X : C) : ∃ (E : C) (p : E ⟶ X), Epi p ∧
      PreservesFiniteLimits (MonoidalCategory.tensorLeft E) := by
    obtain ⟨P, π, _, _, _, hP⟩ := HasFlatResolutions.exists_quasiIso X
    exact ⟨P.X 0, π.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom,
      epi_f_comp_singleObjXSelf_hom π, hP 0⟩
  have (X Y : C) : IsIso (((derivedTorZeroHom C).app X).app Y) := by
    let τ : (derivedTor C 0).flip.obj Y ⟶ MonoidalCategory.tensorRight Y :=
      (flipFunctor _ _ _ |>.map (derivedTorZeroHom C)).app Y
    have : IsIso τ := isIso_of_forall_isColimit_cokernelCofork τ fun X ↦ by
      obtain ⟨E, p, _, _⟩ := hepi X
      obtain ⟨E', p', _, _⟩ := hepi (kernel p)
      exact ⟨E', E, p' ≫ kernel.ι p, p, by simp,
        isIso_derivedTorZeroHom_app_app_of_flat_left E' Y,
        isIso_derivedTorZeroHom_app_app_of_flat_left E Y,
        ⟨isCokernelEpiComp (ShortComplex.exact_kernel p).gIsCokernel p' rfl⟩⟩
    -- flipping the arguments only exchanges them, so `τ.app X` is by definition the component of
    -- `derivedTorZeroHom C` at `X` and `Y`
    exact inferInstanceAs (IsIso (τ.app X))
  have (X : C) : IsIso ((derivedTorZeroHom C).app X) := NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

variable (C) in
/-- The natural isomorphism `Tor₀(X, Y) ≅ X ⊗ Y`. -/
def derivedTorZeroIso [∀ X : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft X)] :
    derivedTor C 0 ≅ MonoidalCategory.curriedTensor C :=
  asIso (derivedTorZeroHom C)

@[simp]
lemma derivedTorZeroIso_hom [∀ X : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft X)] :
    (derivedTorZeroIso C).hom = derivedTorZeroHom C :=
  (rfl)

@[simp]
lemma derivedTorZeroIso_inv [∀ X : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft X)] :
    (derivedTorZeroIso C).inv = inv (derivedTorZeroHom C) :=
  (rfl)

section Flat

variable [∀ X : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft X)]

/-- **The `Tor₁` criterion for flatness.** Tensoring with `X` is exact if and only if `Tor₁(X, Y)`
vanishes for every `Y`. -/
theorem preservesFiniteLimits_tensorLeft_iff_isZero_derivedTor_one (X : C) :
    PreservesFiniteLimits (MonoidalCategory.tensorLeft X) ↔
      ∀ Y : C, IsZero (((derivedTor C 1).obj X).obj Y) := by
  refine ⟨fun _ Y ↦ isZero_derivedTor_succ_of_flat_left X Y 0, fun h ↦ ?_⟩
  have : ((derivedTor C 0).obj X).PreservesMonomorphisms := ⟨fun g _ ↦
    have hS : (ShortComplex.mk _ _ (cokernel.condition g)).ShortExact :=
      { exact := ShortComplex.exact_cokernel g }
    (hS.exact_derivedTorδ₂_map_f X 0).mono_g ((h _).eq_of_src _ _)⟩
  have : (MonoidalCategory.tensorLeft X).PreservesMonomorphisms :=
    .of_iso ((derivedTorZeroIso C).app X)
  exact Functor.preservesFiniteLimits_of_preservesMonomorphisms _

end Flat

end TauCeti
