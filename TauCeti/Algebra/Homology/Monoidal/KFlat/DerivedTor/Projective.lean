/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Zero
import TauCeti.Algebra.Homology.Embedding.MapExtend

/-!
# `Tor` computed by projective resolutions

Let `C` be an abelian monoidal category with a derived tensor product, and suppose that the
projective resolutions in `C`, regarded as cochain complexes in nonpositive degrees, are K-flat.
This holds for the modules over a commutative ring. A projective resolution `P` of `X` then computes
the homology of `X ⊗ᴸ Y`, so `Tor_n(X, Y)`, defined by `TauCeti.derivedTor` as `H⁻ⁿ(X ⊗ᴸ Y)`, is the
`n`-th left derived functor of `- ⊗ Y` at `X`. That is Mathlib's `CategoryTheory.Tor' C n`.

## Main declarations

* `CategoryTheory.ProjectiveResolution.homologyMapCochainComplexIso`: for an additive functor `F`,
  the homology of `F` applied to `P` may be computed on the chain complex or on the cochain complex
  of `P`.
* `CategoryTheory.ProjectiveResolution.derivedTorIso`: `Tor_n(X, Y)` is the `n`-th homology of
  `P ⊗ Y`, naturally in `Y` and in the resolution `P`.
* `TauCeti.derivedTorIsoTor'`: the isomorphism of `TauCeti.derivedTor C n` with
  `CategoryTheory.Tor' C n`, natural in both variables.
-/

public section

noncomputable section

universe w

open CategoryTheory Functor Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

namespace CategoryTheory.ProjectiveResolution

section Map

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  {X X' : C} (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
  (F G : C ⥤ D) [F.Additive] [G.Additive]

/-- For an additive functor `F` and a projective resolution `P`, the homology of `F` applied to the
cochain complex of `P` in degree `-n` is the homology of `F` applied to the chain complex of `P` in
degree `n`. -/
def homologyMapCochainComplexIso (n : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex).homology (-n) ≅
      ((F.mapHomologicalComplex (.down ℕ)).obj P.complex).homology n :=
  -- `P.cochainComplex` is by definition the extension by zero of `P.complex`
  HomologicalComplex.homologyMapIso
      (HomologicalComplex.mapExtendIso F P.complex ComplexShape.embeddingDownNat) (-n) ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingDownNat (j := n) (by simp)

variable {F G} in
/-- The isomorphism `homologyMapCochainComplexIso` is natural in the functor. -/
@[reassoc]
lemma homologyMapCochainComplexIso_hom_natTrans (τ : F ⟶ G) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app P.cochainComplex) (-n) ≫
        (P.homologyMapCochainComplexIso G n).hom =
      (P.homologyMapCochainComplexIso F n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex τ (.down ℕ)).app P.complex) n := by
  have h := congr(HomologicalComplex.homologyMap $(HomologicalComplex.mapExtendIso_hom_natTrans
    F P.complex ComplexShape.embeddingDownNat τ) (-n))
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
  exact ((CommSq.mk h).vert_comp
    ⟨HomologicalComplex.extendHomologyIso_hom_naturality _ ComplexShape.embeddingDownNat _⟩).w

variable {P P'} in
/-- The isomorphism `homologyMapCochainComplexIso` is natural in the resolution. -/
@[reassoc]
lemma homologyMapCochainComplexIso_hom_naturality {f : X ⟶ X'} (φ : Hom P P' f) (n : ℕ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom') (-n) ≫
        (P'.homologyMapCochainComplexIso F n).hom =
      (P.homologyMapCochainComplexIso F n).hom ≫ HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (.down ℕ)).map φ.hom) n := by
  have h := congr(HomologicalComplex.homologyMap $(HomologicalComplex.mapExtendIso_hom_naturality
    F ComplexShape.embeddingDownNat φ.hom) (-n))
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
  exact ((CommSq.mk h).vert_comp
    ⟨HomologicalComplex.extendHomologyIso_hom_naturality _ ComplexShape.embeddingDownNat _⟩).w

end Map

end CategoryTheory.ProjectiveResolution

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

namespace CategoryTheory.ProjectiveResolution

variable {X X' : C} (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
  [P.cochainComplex.IsKFlat] [P'.cochainComplex.IsKFlat]

/-- `Tor_n(X, Y)` is the `n`-th homology of `P ⊗ Y`, for a projective resolution `P` of `X` which is
K-flat. -/
def derivedTorIso (Y : C) (n : ℕ) :
    ((derivedTor C n).obj X).obj Y ≅
      (((MonoidalCategory.tensorRight Y).mapHomologicalComplex _).obj P.complex).homology n :=
  P.cochainComplex.homologyDerivedTensorSingleIso P.π' Y (-n) ≪≫
    P.homologyMapCochainComplexIso (MonoidalCategory.tensorRight Y) n

/-- The isomorphism `Tor_n(X, Y) ≅ Hₙ(P ⊗ Y)` is natural in `Y`. -/
@[reassoc]
lemma derivedTorIso_hom_naturality_right {Y Y' : C} (g : Y ⟶ Y') (n : ℕ) :
    ((derivedTor C n).obj X).map g ≫ (P.derivedTorIso Y' n).hom =
      (P.derivedTorIso Y n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((MonoidalCategory.tensoringRight C).map g) _).app
          P.complex) n :=
  ((CommSq.mk
    (P.cochainComplex.homologyDerivedTensorSingleIso_hom_naturality P.π' g _)).vert_comp
      ⟨P.homologyMapCochainComplexIso_hom_natTrans ((MonoidalCategory.tensoringRight C).map g) n⟩).w

variable {P P'} in
/-- The isomorphism `Tor_n(X, Y) ≅ Hₙ(P ⊗ Y)` is natural in `X` and the resolution `P`. -/
@[reassoc]
lemma derivedTorIso_hom_naturality_left {f : X ⟶ X'} (φ : Hom P P' f) (Y : C) (n : ℕ) :
    ((derivedTor C n).map f).app Y ≫ (P'.derivedTorIso Y n).hom =
      (P.derivedTorIso Y n).hom ≫ HomologicalComplex.homologyMap
        (((MonoidalCategory.tensorRight Y).mapHomologicalComplex _).map φ.hom) n :=
  ((CommSq.mk (CochainComplex.homologyDerivedTensorSingleIso_hom_naturality_left
      P.cochainComplex P.π' P'.cochainComplex P'.π' f φ.hom' φ.hom'_comp_π' Y _)).vert_comp
    ⟨homologyMapCochainComplexIso_hom_naturality (MonoidalCategory.tensorRight Y) φ n⟩).w

end CategoryTheory.ProjectiveResolution

namespace TauCeti

variable [HasProjectiveResolutions C]
  [∀ (X : C) (P : ProjectiveResolution X), P.cochainComplex.IsKFlat]

/-- The lift of a morphism to projective resolutions, as a morphism of resolutions. -/
private def liftHom {X X' : C} (f : X ⟶ X') (P : ProjectiveResolution X)
    (P' : ProjectiveResolution X') : ProjectiveResolution.Hom P P' f where
  hom := ProjectiveResolution.lift f P P'
  hom_f_zero_comp_π_f_zero := by simp

private lemma derivedTorIso_hom_comp_isoLeftDerivedObj_inv_naturality {X X' : C} (f : X ⟶ X')
    (P : ProjectiveResolution X) (P' : ProjectiveResolution X') (Y : C) (n : ℕ) :
    ((derivedTor C n).map f).app Y ≫ (P'.derivedTorIso Y n).hom ≫
        (P'.isoLeftDerivedObj (MonoidalCategory.tensorRight Y) n).inv =
      ((P.derivedTorIso Y n).hom ≫ (P.isoLeftDerivedObj (MonoidalCategory.tensorRight Y) n).inv) ≫
        ((MonoidalCategory.tensorRight Y).leftDerived n).map f :=
  let φ := liftHom f P P'
  ((CommSq.mk (ProjectiveResolution.derivedTorIso_hom_naturality_left φ Y n)).vert_comp
    ⟨(ProjectiveResolution.isoLeftDerivedObj_inv_naturality f _ _ φ.hom
      (by simp [φ]) (MonoidalCategory.tensorRight Y) n).symm⟩).w

variable (C) in
/-- **`Tor` is the left derived functor of the tensor product.** If projective resolutions are
K-flat, `Tor_n(X, Y) = H⁻ⁿ(X ⊗ᴸ Y)` is the `n`-th left derived functor of `- ⊗ Y` at `X`, naturally
in `X` and `Y`. -/
def derivedTorIsoTor' (n : ℕ) : derivedTor C n ≅ Tor' C n :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun Y ↦
      (projectiveResolution X).derivedTorIso Y n ≪≫
        ((projectiveResolution X).isoLeftDerivedObj (MonoidalCategory.tensorRight Y) n).symm)
      fun g ↦ ((CommSq.mk
        ((projectiveResolution X).derivedTorIso_hom_naturality_right g n)).vert_comp
          ⟨((Iso.eq_inv_comp _).mpr
            (ProjectiveResolution.leftDerived_app_eq _ (projectiveResolution X) n).symm)⟩).w)
    fun f ↦ by
      ext Y
      exact derivedTorIso_hom_comp_isoLeftDerivedObj_inv_naturality f _ _ Y n

/-- The isomorphism `Tor_n(X, Y) ≅ Tor'_n(X, Y)` is computed by every projective resolution `P` of
`X`: both sides are the homology of `P ⊗ Y`. -/
lemma derivedTorIsoTor'_hom_app_app {X : C} (P : ProjectiveResolution X) (Y : C) (n : ℕ) :
    ((derivedTorIsoTor' C n).hom.app X).app Y =
      (P.derivedTorIso Y n).hom ≫
        (P.isoLeftDerivedObj (MonoidalCategory.tensorRight Y) n).inv := by
  have h := derivedTorIso_hom_comp_isoLeftDerivedObj_inv_naturality (𝟙 X) P
    (projectiveResolution X) Y n
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at h
  exact h

end TauCeti
