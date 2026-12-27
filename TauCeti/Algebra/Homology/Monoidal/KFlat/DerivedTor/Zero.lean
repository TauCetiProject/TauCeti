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

/-!
# Flat resolutions and `Tor₀`

A K-flat complex `P` with a quasi-isomorphism `P ⟶ X[0]` computes the objects `Tor_n(X, Y)` of
`TauCeti.derivedTor` as the homology of `P ⊗ Y`. Hence every property of objects which passes to
subobjects and quotients and holds for all tensor products `Z ⊗ Y` holds for all `Tor_n(X, Y)`.

If every object has such a resolution by flat objects in nonpositive degrees, then `Tor_n(X, Y)`
vanishes in negative homological degrees, so `Tor₀(-, Y)` is right exact. When the tensor product is
right exact as well, the canonical morphism `Tor₀(X, Y) ⟶ X ⊗ Y` is an isomorphism: it is one for
flat `X`, and every `X` is the cokernel of a morphism of flat objects.

## Main declarations

* `TauCeti.homologyDerivedTensorSingleIso`: the homology of `X ⊗ᴸ Y` is that of `P ⊗ Y`.
* `TauCeti.HasFlatResolutions`: every object has a flat, K-flat resolution in nonpositive degrees.
* `TauCeti.prop_derivedTor_of_forall_prop_tensor_left`,
  `TauCeti.prop_derivedTor_of_forall_prop_tensor_right`: `Tor` inherits properties of tensor
  products.
* `TauCeti.derivedTorZeroIso`: the natural isomorphism `Tor₀(X, Y) ≅ X ⊗ Y`.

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

namespace TauCeti

section Resolution

variable {X : C} (P : CochainComplex C ℤ) [P.IsKFlat]
  (π : P ⟶ (HomologicalComplex.single C (.up ℤ) 0).obj X) [QuasiIso π]

/-- The homology of `X ⊗ᴸ Y` is the homology of `P ⊗ Y`, for a K-flat resolution `P` of `X`. -/
def homologyDerivedTensorSingleIso (Y : C) (m : ℤ) :
    (homologyFunctor C m).obj (((derivedTensor C).obj ((singleFunctor C 0).obj X)).obj
        ((singleFunctor C 0).obj Y)) ≅
      (((MonoidalCategory.tensorRight Y).mapHomologicalComplex (.up ℤ)).obj P).homology m :=
  (homologyFunctor C m).mapIso ((((derivedTensor C).mapIso (asIso (Q.map π))).app
      (Q.obj ((HomologicalComplex.single C (.up ℤ) 0).obj Y))).symm ≪≫
        CochainComplex.derivedTensorKFlatLeftIso P _) ≪≫
    (homologyFunctorFactors C m).app _ ≪≫
    HomologicalComplex.homologyMapIso (HomologicalComplex.tensorSingleIso P Y).symm m

include π in
/-- `X ⊗ᴸ Y` has no homology in positive cohomological degrees if `X` has a K-flat resolution in
nonpositive degrees. -/
lemma isZero_homology_derivedTensor_single_of_pos [P.IsStrictlyLE 0] (Y : C) {m : ℤ}
    (hm : 0 < m) : IsZero ((homologyFunctor C m).obj
      (((derivedTensor C).obj ((singleFunctor C 0).obj X)).obj ((singleFunctor C 0).obj Y))) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ _
    ((MonoidalCategory.tensorRight Y).map_isZero (P.isZero_of_isStrictlyLE 0 m))).of_iso
      (homologyDerivedTensorSingleIso P π Y m)

end Resolution

variable (C) in
/-- Every object `X` has a K-flat resolution `P ⟶ X[0]` by flat objects in nonpositive degrees. -/
class HasFlatResolutions : Prop where
  /-- Every object has a K-flat resolution by flat objects in nonpositive degrees. -/
  exists_quasiIso (X : C) : ∃ (P : CochainComplex C ℤ)
    (π : P ⟶ (HomologicalComplex.single C (.up ℤ) 0).obj X), QuasiIso π ∧ P.IsKFlat ∧
      P.IsStrictlyLE 0 ∧ ∀ i, PreservesFiniteLimits (MonoidalCategory.tensorLeft (P.X i))

section Zero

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
  have h₁ := derivedTensorCounit_naturality ((HomologicalComplex.single C (.up ℤ) 0).map f)
    ((HomologicalComplex.single C (.up ℤ) 0).map g)
  have h₂ := tensorSingleIso_hom_naturality 0 0 f g
  have h₃ := (singleFunctorCompHomologyFunctorIso C 0).hom.naturality (f ⊗ₘ g)
  have h₄ : (((derivedTensor C).map ((singleFunctor C 0).map f)).app _ ≫
      ((derivedTensor C).obj _).map ((singleFunctor C 0).map g)) ≫
        ((derivedTensorCounit C).app ((HomologicalComplex.single C (.up ℤ) 0).obj X')).app
          ((HomologicalComplex.single C (.up ℤ) 0).obj Y') ≫ (tensorSingleIso X' Y' 0 0).hom =
      (((derivedTensorCounit C).app ((HomologicalComplex.single C (.up ℤ) 0).obj X)).app
          ((HomologicalComplex.single C (.up ℤ) 0).obj Y) ≫ (tensorSingleIso X Y 0 0).hom) ≫
        (singleFunctor C 0).map (f ⊗ₘ g) := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ (tensorSingleIso X' Y' 0 0).hom) h₁).trans ?_)
    · simp only [Category.assoc]; rfl
    · exact (Category.assoc _ _ _).trans ((congrArg _ h₂).trans (Category.assoc _ _ _).symm)
  rw [homologyZeroToTensor, homologyZeroToTensor, Category.assoc, ← Functor.map_comp_assoc, h₄,
    Functor.map_comp_assoc]
  exact congrArg _ h₃

private lemma isIso_homologyZeroToTensor_of_flat_left (X Y : C)
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft X)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft X)] :
    IsIso (homologyZeroToTensor X Y) := by
  have := CochainComplex.isKFlat_single_of_flat X 0
  rw [homologyZeroToTensor]
  infer_instance

variable (C) in
/-- The canonical morphism `Tor₀(X, Y) ⟶ X ⊗ Y`, natural in `X` and `Y`. It is induced by the
morphism from the derived tensor product to the tensor product. -/
def derivedTorZeroHom : derivedTor C 0 ⟶ MonoidalCategory.curriedTensor C where
  app X :=
    { app Y := homologyZeroToTensor X Y
      naturality Y Y' g := by
        have h := homologyZeroToTensor_naturality (𝟙 X) g
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.id_comp, MonoidalCategory.id_tensorHom] at h
        exact h }
  naturality X X' f := by
    ext Y
    have h := homologyZeroToTensor_naturality f (𝟙 Y)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      MonoidalCategory.tensorHom_id] at h
    exact h

lemma derivedTorZeroHom_app_app (X Y : C) :
    ((derivedTorZeroHom C).app X).app Y =
      (homologyFunctor C 0).map (((derivedTensorCounit C).app
          ((HomologicalComplex.single C (.up ℤ) 0).obj X)).app
            ((HomologicalComplex.single C (.up ℤ) 0).obj Y) ≫ (tensorSingleIso X Y 0 0).hom) ≫
        (singleFunctorCompHomologyFunctorIso C 0).hom.app (X ⊗ Y) :=
  (rfl)

variable [HasFlatResolutions C]
/-- `X ⊗ᴸ Y` has no homology in positive cohomological degrees. -/
lemma isZero_homology_derivedTensor_single_single_of_pos (X Y : C) {m : ℤ} (hm : 0 < m) :
    IsZero ((homologyFunctor C m).obj
      (((derivedTensor C).obj ((singleFunctor C 0).obj X)).obj ((singleFunctor C 0).obj Y))) := by
  obtain ⟨P, π, _, _, _, _⟩ := HasFlatResolutions.exists_quasiIso X
  exact isZero_homology_derivedTensor_single_of_pos P π Y hm

/-- A property of objects which is inherited by subobjects and quotients, and which holds for all
tensor products `Z ⊗ Y`, holds for `Tor_n(X, Y)`. -/
lemma prop_derivedTor_of_forall_prop_tensor_left (W : ObjectProperty C) [W.IsClosedUnderSubobjects]
    [W.IsClosedUnderQuotients] (X Y : C) (hW : ∀ Z : C, W (Z ⊗ Y)) (n : ℕ) :
    W (((derivedTor C n).obj X).obj Y) := by
  obtain ⟨P, π, _, _, _, _⟩ := HasFlatResolutions.exists_quasiIso X
  exact W.prop_of_iso (homologyDerivedTensorSingleIso P π Y _).symm
    (W.prop_homology_of_prop_X₂ (hW _))

/-- A property of objects which is inherited by subobjects and quotients, and which holds for all
tensor products `X ⊗ Z`, holds for `Tor_n(X, Y)`. -/
lemma prop_derivedTor_of_forall_prop_tensor_right (W : ObjectProperty C)
    [W.IsClosedUnderSubobjects] [W.IsClosedUnderQuotients] (X Y : C) (hW : ∀ Z : C, W (X ⊗ Z))
    (n : ℕ) : W (((derivedTor C n).obj X).obj Y) :=
  W.prop_of_iso (((derivedTorBraiding C n).app X).app Y).symm
    (prop_derivedTor_of_forall_prop_tensor_left W Y X (fun Z ↦ W.prop_of_iso (β_ X Z) (hW Z)) n)

/-- `Tor₀(-, Y)` preserves epimorphisms. -/
lemma epi_derivedTor_zero_map_app {S : ShortComplex C} (hS : S.ShortExact) (Y : C) :
    Epi (((derivedTor C 0).map S.g).app Y) :=
  (HomologySequence.epi_homologyMap_mor₂_iff _ (map_distinguished
    ((derivedTensor C).flip.obj ((singleFunctor C 0).obj Y)) _ hS.singleTriangle_distinguished)
    _ 1 (by simp)).2 ((isZero_homology_derivedTensor_single_single_of_pos S.X₁ Y
      zero_lt_one).eq_of_tgt _ _)

/-- `Tor₀(-, Y)` is right exact. -/
instance preservesFiniteColimits_derivedTor_zero_flip_obj (Y : C) :
    PreservesFiniteColimits ((derivedTor C 0).flip.obj Y) :=
  (preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun _ hS ↦
    ⟨exact_map_derivedTor_flip_obj hS Y 0, epi_derivedTor_zero_map_app hS Y⟩

/-- The canonical morphism `Tor₀(X, Y) ⟶ X ⊗ Y` is invertible when the tensor product is right
exact. -/
instance isIso_derivedTorZeroHom
    [∀ X : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft X)] :
    IsIso (derivedTorZeroHom C) := by
  have (X : C) : PreservesFiniteColimits (MonoidalCategory.tensorRight X) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
  have hflat (E Y : C) [PreservesFiniteLimits (MonoidalCategory.tensorLeft E)] :
      IsIso (((derivedTorZeroHom C).app E).app Y) :=
    isIso_homologyZeroToTensor_of_flat_left E Y
  have hepi (X : C) : ∃ (E : C) (p : E ⟶ X), Epi p ∧
      PreservesFiniteLimits (MonoidalCategory.tensorLeft E) := by
    obtain ⟨P, π, _, _, _, hP⟩ := HasFlatResolutions.exists_quasiIso X
    exact ⟨P.X 0, π.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom,
      epi_f_comp_singleObjXSelf_hom π, hP 0⟩
  have (X Y : C) : IsIso (((derivedTorZeroHom C).app X).app Y) := by
    obtain ⟨E, p, _, _⟩ := hepi X
    obtain ⟨E', p', _, _⟩ := hepi (kernel p)
    let τ : (derivedTor C 0).flip.obj Y ⟶ MonoidalCategory.tensorRight Y :=
      (flipFunctor _ _ _ |>.map (derivedTorZeroHom C)).app Y
    let S : ShortComplex C := .mk (p' ≫ kernel.ι p) p (by simp)
    let ψ : S ⟶ .mk (kernel.ι p) p (kernel.condition p) :=
      { τ₁ := p', τ₂ := 𝟙 E, τ₃ := 𝟙 X }
    have : Epi ψ.τ₁ := ‹Epi p'›
    have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 E))
    have : Mono ψ.τ₃ := inferInstanceAs (Mono (𝟙 X))
    have hS : S.Exact :=
      (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2 (ShortComplex.exact_kernel p)
    have : ∀ j, IsIso ((whiskerLeft (parallelPair S.f 0) τ).app j) := by
      rintro (_ | _)
      · exact hflat E' Y
      · exact hflat E Y
    have : IsIso (whiskerLeft (parallelPair S.f 0) τ) := NatIso.isIso_of_isIso_app _
    exact isIso_app_coconePt_of_preservesColimit _ τ _ hS.gIsCokernel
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

end Zero

end TauCeti
