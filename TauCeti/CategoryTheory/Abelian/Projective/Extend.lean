/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import TauCeti.Algebra.Homology.Embedding.MapExtend

/-!
# Additive functors on projective resolutions indexed by `ℤ`

Let `F : C ⥤ D` be an additive functor between abelian categories and `P` a projective resolution
of an object `X` of `C`. Mathlib's `CategoryTheory.ProjectiveResolution.cochainComplex` is the
extension by zero of `P` to a cochain complex indexed by `ℤ`, in nonpositive degrees. The homology
of `F` applied to `P` may be computed on the chain complex or on the cochain complex of `P`
(`CategoryTheory.ProjectiveResolution.homologyMapCochainComplexIso`), naturally in `F` and in the
resolution. This is how left derived functors are compared with complexes indexed by `ℤ`, for
instance with derived tensor products.
-/

public section

noncomputable section

open CategoryTheory

namespace CategoryTheory.ProjectiveResolution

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

/-- The isomorphism `homologyMapCochainComplexIso` commutes `F` with the extension by zero of `P`,
and then computes the homology of an extension by zero. -/
lemma homologyMapCochainComplexIso_def (n : ℕ) :
    P.homologyMapCochainComplexIso F n = HomologicalComplex.homologyMapIso
        (HomologicalComplex.mapExtendIso F P.complex ComplexShape.embeddingDownNat) (-n) ≪≫
      HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingDownNat (j := n) (by simp) :=
  (rfl)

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

end CategoryTheory.ProjectiveResolution
