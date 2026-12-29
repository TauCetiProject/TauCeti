/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Map
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Zero
import TauCeti.CategoryTheory.Abelian.Projective.Resolution

/-!
# `Tor` computed by projective resolutions

Let `C` be an abelian monoidal category with a derived tensor product, and suppose that the
projective resolutions in `C`, regarded as cochain complexes in nonpositive degrees, are K-flat.
This holds for the modules over a commutative ring. A projective resolution `P` of `X` then computes
the homology of `X ⊗ᴸ Y`, so `Tor_n(X, Y)`, defined by `TauCeti.derivedTor` as `H⁻ⁿ(X ⊗ᴸ Y)`, is the
`n`-th left derived functor of `- ⊗ Y` at `X`. That is Mathlib's `CategoryTheory.Tor' C n`.

## Main declarations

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
  -- `P.cochainComplex` is by definition the extension by zero of `P.complex`
  P.cochainComplex.homologyDerivedTensorSingleIso P.π' Y (-n) ≪≫
    HomologicalComplex.mapExtendHomologyIso (MonoidalCategory.tensorRight Y) P.complex
      ComplexShape.embeddingDownNat (j := n) (by simp)

/-- The isomorphism `Tor_n(X, Y) ≅ Hₙ(P ⊗ Y)` is the comparison of `X ⊗ᴸ Y` with the cochain complex
`P ⊗ Y`, followed by the comparison of the homology of the two complexes `P ⊗ Y`. -/
lemma derivedTorIso_hom (Y : C) (n : ℕ) :
    (P.derivedTorIso Y n).hom =
      (P.cochainComplex.homologyDerivedTensorSingleIso P.π' Y (-n)).hom ≫
        (HomologicalComplex.mapExtendHomologyIso (MonoidalCategory.tensorRight Y) P.complex
          ComplexShape.embeddingDownNat (j := n) (by simp)).hom :=
  (rfl)

/-- The isomorphism `Tor_n(X, Y) ≅ Hₙ(P ⊗ Y)` is natural in `Y`. -/
@[reassoc]
lemma derivedTorIso_hom_naturality_right {Y Y' : C} (g : Y ⟶ Y') (n : ℕ) :
    ((derivedTor C n).obj X).map g ≫ (P.derivedTorIso Y' n).hom =
      (P.derivedTorIso Y n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((MonoidalCategory.tensoringRight C).map g) _).app
          P.complex) n := by
  rw [derivedTorIso_hom, derivedTorIso_hom]
  -- the left-hand map is by definition the one induced on homology (`derivedTor_obj_map`), and
  -- `P.cochainComplex` is by definition the extension by zero of `P.complex`
  exact ((CommSq.mk
    (P.cochainComplex.homologyDerivedTensorSingleIso_hom_naturality_right P.π' g _)).vert_comp
      ⟨HomologicalComplex.mapExtendHomologyIso_hom_natTrans P.complex
        ComplexShape.embeddingDownNat _ ((MonoidalCategory.tensoringRight C).map g)⟩).w

variable {P P'} in
/-- The isomorphism `Tor_n(X, Y) ≅ Hₙ(P ⊗ Y)` is natural in `X` and the resolution `P`. -/
@[reassoc]
lemma derivedTorIso_hom_naturality_left {f : X ⟶ X'} (φ : Hom P P' f) (Y : C) (n : ℕ) :
    ((derivedTor C n).map f).app Y ≫ (P'.derivedTorIso Y n).hom =
      (P.derivedTorIso Y n).hom ≫ HomologicalComplex.homologyMap
        (((MonoidalCategory.tensorRight Y).mapHomologicalComplex _).map φ.hom) n := by
  rw [derivedTorIso_hom, derivedTorIso_hom]
  -- the left-hand map is by definition the one induced on homology (`derivedTor_map_app`), and
  -- `φ.hom'` is by definition the extension by zero of `φ.hom`
  exact ((CommSq.mk (P.cochainComplex.homologyDerivedTensorSingleIso_hom_naturality_left
      P.π' P'.cochainComplex P'.π' f φ.hom' φ.hom'_comp_π' Y _)).vert_comp
    ⟨HomologicalComplex.mapExtendHomologyIso_hom_naturality (MonoidalCategory.tensorRight Y)
      ComplexShape.embeddingDownNat _ φ.hom⟩).w

end CategoryTheory.ProjectiveResolution

namespace TauCeti

variable [HasProjectiveResolutions C]
  [∀ (X : C) (P : ProjectiveResolution X), P.cochainComplex.IsKFlat]

private lemma derivedTorIso_hom_comp_isoLeftDerivedObj_inv_naturality {X X' : C} (f : X ⟶ X')
    (P : ProjectiveResolution X) (P' : ProjectiveResolution X') (Y : C) (n : ℕ) :
    ((derivedTor C n).map f).app Y ≫ (P'.derivedTorIso Y n).hom ≫
        (P'.isoLeftDerivedObj (MonoidalCategory.tensorRight Y) n).inv =
      ((P.derivedTorIso Y n).hom ≫ (P.isoLeftDerivedObj (MonoidalCategory.tensorRight Y) n).inv) ≫
        ((MonoidalCategory.tensorRight Y).leftDerived n).map f :=
  let φ := ProjectiveResolution.liftHom f P P'
  ((CommSq.mk (ProjectiveResolution.derivedTorIso_hom_naturality_left φ Y n)).vert_comp
    ⟨(ProjectiveResolution.isoLeftDerivedObj_inv_naturality f _ _ φ.hom
      (by simp [φ]) (MonoidalCategory.tensorRight Y) n).symm⟩).w

variable (C) in
/-- **`Tor` is the left derived functor of the tensor product.** If projective resolutions are
K-flat, `Tor_n(X, Y) = H⁻ⁿ(X ⊗ᴸ Y)` is the `n`-th left derived functor of `- ⊗ Y` at `X`, naturally
in `X` and `Y`. -/
def derivedTorIsoTor' (n : ℕ) : derivedTor C n ≅ Tor' C n :=
  -- by definition, the components of `Tor' C n` are the left derived functors of `- ⊗ Y`, and
  -- `Y ↦ Tor' C n X Y` is given by `NatTrans.leftDerived ((tensoringRight C).map g) n`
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
  simp only [derivedTorIsoTor', NatIso.ofComponents_hom_app]
  exact (NatIso.ofComponents_hom_app _ _ Y).trans h

end TauCeti
