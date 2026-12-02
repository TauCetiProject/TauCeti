/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.ConeSquare.Basic
public import TauCeti.AlgebraicTopology.DGNerve.FullSubcategory
public import TauCeti.CategoryTheory.DG.CochainComplex.KInjective
public import TauCeti.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Cone squares in the dg nerve of K-injective complexes

K-injective complexes are closed under mapping cones and mapping cocones. Thus the
coherent cone and cocone squares of complexes lift to their full dg subcategory. The
lifts retain the original triangle coherences, including the negative second projection
in the cocone square. The squares are obtained by lifting the ambient squares along the
inclusion with `TauCeti.DGFullSubcategory.liftDGNerve`, so their images under the inclusion are
the ambient squares.

This is the candidate-diagram construction for the K-injective enhancement of
Lurie's *Higher Algebra*, Definition 1.3.5.8. Universal properties are separate results.
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory Simplicial SSet CochainComplex
open scoped ZeroObject

namespace TauCeti.KInjectiveDGCategory

variable (R : Type v) [CommRing R] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear R C] {X Y : CochainComplex C ℤ} (f : X ⟶ Y) [X.IsKInjective] [Y.IsKInjective]

/-- Every vertex of the ambient `mappingConeTriangle` is K-injective. -/
lemma isKInjective_mappingConeTriangle_obj (i : Fin 3) :
    ((dgNerve.mappingConeTriangle R f).obj i).IsKInjective := by
  rw [dgNerve.mappingConeTriangle_obj]
  fin_cases i <;> dsimp <;> infer_instance

/-- Every vertex of the ambient `zeroTriangle` is K-injective. -/
lemma isKInjective_zeroTriangle_obj (A B : CochainComplex C ℤ)
    [A.IsKInjective] [B.IsKInjective] (i : Fin 3) :
    ((dgNerve.zeroTriangle R A B).obj i).IsKInjective := by
  rw [dgNerve.zeroTriangle_obj]
  fin_cases i <;> dsimp <;> infer_instance

/-- Every vertex of the ambient `mappingCoconeTriangle` is K-injective. -/
lemma isKInjective_mappingCoconeTriangle_obj (i : Fin 3) :
    ((dgNerve.mappingCoconeTriangle R f).obj i).IsKInjective := by
  rw [dgNerve.mappingCoconeTriangle_obj]
  fin_cases i <;> dsimp <;> infer_instance

/-- The lifted `mappingConeTriangle` in the K-injective dg nerve. -/
def mappingConeTriangle : (dgNerve R (KInjectiveDGCategory C)) _⦋2⦌ :=
  (dgNerve.mappingConeTriangle R f).liftDGFullSubcategory
    (P := fun K : CochainComplex C ℤ ↦ K.IsKInjective)
    (isKInjective_mappingConeTriangle_obj R f)

/-- Forgetting the lifted triangle gives the original triangle of complexes. -/
@[simp]
lemma mapDGNerveSimplex_inclusion_mappingConeTriangle :
    (DGFullSubcategory.inclusion (R := R)).mapDGNerveSimplex (mappingConeTriangle R f) =
      dgNerve.mappingConeTriangle R f := by
  rw [mappingConeTriangle]
  exact DGNerve.Simplex.mapDGNerveSimplex_inclusion_liftDGFullSubcategory _ _

/-- The lifted `zeroTriangle` in the K-injective dg nerve. -/
def zeroTriangle (A B : CochainComplex C ℤ)
    [A.IsKInjective] [B.IsKInjective] : (dgNerve R (KInjectiveDGCategory C)) _⦋2⦌ :=
  (dgNerve.zeroTriangle R A B).liftDGFullSubcategory
    (P := fun K : CochainComplex C ℤ ↦ K.IsKInjective)
    (isKInjective_zeroTriangle_obj R A B)

/-- Forgetting the lifted triangle gives the original triangle of complexes. -/
@[simp]
lemma mapDGNerveSimplex_inclusion_zeroTriangle (A B : CochainComplex C ℤ)
    [A.IsKInjective] [B.IsKInjective] :
    (DGFullSubcategory.inclusion (R := R)).mapDGNerveSimplex (zeroTriangle R A B) =
      dgNerve.zeroTriangle R A B := by
  rw [zeroTriangle]
  exact DGNerve.Simplex.mapDGNerveSimplex_inclusion_liftDGFullSubcategory _ _

/-- The lifted `mappingCoconeTriangle` in the K-injective dg nerve. -/
def mappingCoconeTriangle : (dgNerve R (KInjectiveDGCategory C)) _⦋2⦌ :=
  (dgNerve.mappingCoconeTriangle R f).liftDGFullSubcategory
    (P := fun K : CochainComplex C ℤ ↦ K.IsKInjective)
    (isKInjective_mappingCoconeTriangle_obj R f)

/-- Forgetting the lifted triangle gives the original triangle of complexes. -/
@[simp]
lemma mapDGNerveSimplex_inclusion_mappingCoconeTriangle :
    (DGFullSubcategory.inclusion (R := R)).mapDGNerveSimplex (mappingCoconeTriangle R f) =
      dgNerve.mappingCoconeTriangle R f := by
  rw [mappingCoconeTriangle]
  exact DGNerve.Simplex.mapDGNerveSimplex_inclusion_liftDGFullSubcategory _ _

/- The formulas for a lifted simplex are applied as terms in the next lemmas. The triangles have
type `(dgNerve R _) _⦋2⦌`, while `DGNerve.Simplex.liftDGFullSubcategory_obj` and
`DGNerve.Simplex.liftDGFullSubcategory_coh` are stated for `DGNerve.Simplex R _ 2`. These types
agree by unfolding `dgNerve`, which elaboration does but the pattern matching of `rw` does not. -/

/-- The underlying complex at each vertex of the lifted triangle. -/
@[simp]
lemma mappingConeTriangle_obj_obj (i : Fin 3) :
    ((mappingConeTriangle R f).obj i).obj =
      ![X, Y, mappingCone f] i := by
  rw [mappingConeTriangle]
  exact (congrArg DGFullSubcategory.obj (DGNerve.Simplex.liftDGFullSubcategory_obj _ _ i)).trans
    (congr_fun (dgNerve.mappingConeTriangle_obj R f) i)

/-- Lifting the triangle retains its specified homotopy. -/
@[simp]
lemma mappingConeTriangle_coh :
    (mappingConeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍
      mappingCone.inl f := by
  rw [mappingConeTriangle]
  exact (heq_of_eq (DGNerve.Simplex.liftDGFullSubcategory_coh ..)).trans
    (dgNerve.mappingConeTriangle_coh R f)

/-- The underlying complex at each vertex of the lifted triangle. -/
@[simp]
lemma zeroTriangle_obj_obj (A B : CochainComplex C ℤ)
    [A.IsKInjective] [B.IsKInjective] (i : Fin 3) :
    ((zeroTriangle R A B).obj i).obj =
      ![A, (0 : CochainComplex C ℤ), B] i := by
  rw [zeroTriangle]
  exact (congrArg DGFullSubcategory.obj (DGNerve.Simplex.liftDGFullSubcategory_obj _ _ i)).trans
    (congr_fun (dgNerve.zeroTriangle_obj R A B) i)

/-- Lifting the triangle retains its specified homotopy. -/
@[simp]
lemma zeroTriangle_coh (A B : CochainComplex C ℤ)
    [A.IsKInjective] [B.IsKInjective] :
    (zeroTriangle R A B).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍
      (0 : HomComplex.Cochain A B (-1)) := by
  rw [zeroTriangle]
  exact (heq_of_eq (DGNerve.Simplex.liftDGFullSubcategory_coh ..)).trans
    (dgNerve.zeroTriangle_coh R A B)

/-- The underlying complex at each vertex of the lifted triangle. -/
@[simp]
lemma mappingCoconeTriangle_obj_obj (i : Fin 3) :
    ((mappingCoconeTriangle R f).obj i).obj =
      ![mappingCocone f, X, Y] i := by
  rw [mappingCoconeTriangle]
  exact (congrArg DGFullSubcategory.obj (DGNerve.Simplex.liftDGFullSubcategory_obj _ _ i)).trans
    (congr_fun (dgNerve.mappingCoconeTriangle_obj R f) i)

/-- Lifting the triangle retains its specified homotopy. -/
@[simp]
lemma mappingCoconeTriangle_coh :
    (mappingCoconeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍
      -mappingCocone.snd f := by
  rw [mappingCoconeTriangle]
  exact (heq_of_eq (DGNerve.Simplex.liftDGFullSubcategory_coh ..)).trans
    (dgNerve.mappingCoconeTriangle_coh R f)

/-- The candidate mappingCone square in the dg nerve of K-injective complexes: the lift of
`TauCeti.dgNerve.mappingConeSquare`, all of whose vertices are K-injective. -/
def mappingConeSquare : Δ[1] ⊗ Δ[1] ⟶ dgNerve R (KInjectiveDGCategory C) :=
  DGFullSubcategory.liftDGNerve (dgNerve.mappingConeSquare R f)
    ((SSet.range_le_fullEnhancedSubcategory_iff _ _).1 <| (prodStdSimplex₁.range_le_iff _ _).2
      ⟨by
        rw [dgNerve.ι_zero_mappingConeSquare R f,
          dgNerve.range_yonedaEquiv_symm_le_fullEnhancedSubcategory_iff]
        exact isKInjective_zeroTriangle_obj R X (mappingCone f), by
        rw [dgNerve.ι_one_mappingConeSquare R f,
          dgNerve.range_yonedaEquiv_symm_le_fullEnhancedSubcategory_iff]
        exact isKInjective_mappingConeTriangle_obj R f⟩)

/-- The inclusion sends the K-injective square to the original square of complexes. -/
@[reassoc (attr := simp)]
lemma mappingConeSquare_comp_inclusion :
    mappingConeSquare R f ≫ (DGFullSubcategory.inclusion (R := R)).mapDGNerve =
      dgNerve.mappingConeSquare R f :=
  DGFullSubcategory.liftDGNerve_comp_mapDGNerve _ _

/-- The upper triangle of the K-injective cone square is the lifted triangle through zero. -/
@[reassoc (attr := simp)]
lemma ι_zero_mappingConeSquare :
    prodStdSimplex₁.ι 0 ≫ mappingConeSquare R f =
      SSet.yonedaEquiv.symm (zeroTriangle R X (mappingCone f)) := by
  rw [← cancel_mono (DGFullSubcategory.inclusion (R := R)).mapDGNerve, Category.assoc,
    mappingConeSquare_comp_inclusion, dgNerve.ι_zero_mappingConeSquare,
    SSet.yonedaEquiv_symm_comp, EnrichedFunctor.mapDGNerve_app,
    mapDGNerveSimplex_inclusion_zeroTriangle]

/-- The lower triangle of the K-injective cone square is the lifted triangle through `Y`,
with coherence `mappingCone.inl f`. -/
@[reassoc (attr := simp)]
lemma ι_one_mappingConeSquare :
    prodStdSimplex₁.ι 1 ≫ mappingConeSquare R f =
      SSet.yonedaEquiv.symm (mappingConeTriangle R f) := by
  rw [← cancel_mono (DGFullSubcategory.inclusion (R := R)).mapDGNerve, Category.assoc,
    mappingConeSquare_comp_inclusion, dgNerve.ι_one_mappingConeSquare,
    SSet.yonedaEquiv_symm_comp, EnrichedFunctor.mapDGNerve_app,
    mapDGNerveSimplex_inclusion_mappingConeTriangle]

/-- The candidate mappingCocone square in the dg nerve of K-injective complexes: the lift of
`TauCeti.dgNerve.mappingCoconeSquare`, all of whose vertices are K-injective. -/
def mappingCoconeSquare : Δ[1] ⊗ Δ[1] ⟶ dgNerve R (KInjectiveDGCategory C) :=
  DGFullSubcategory.liftDGNerve (dgNerve.mappingCoconeSquare R f)
    ((SSet.range_le_fullEnhancedSubcategory_iff _ _).1 <| (prodStdSimplex₁.range_le_iff _ _).2
      ⟨by
        rw [dgNerve.ι_zero_mappingCoconeSquare R f,
          dgNerve.range_yonedaEquiv_symm_le_fullEnhancedSubcategory_iff]
        exact isKInjective_zeroTriangle_obj R (mappingCocone f) Y, by
        rw [dgNerve.ι_one_mappingCoconeSquare R f,
          dgNerve.range_yonedaEquiv_symm_le_fullEnhancedSubcategory_iff]
        exact isKInjective_mappingCoconeTriangle_obj R f⟩)

/-- The inclusion sends the K-injective square to the original square of complexes. -/
@[reassoc (attr := simp)]
lemma mappingCoconeSquare_comp_inclusion :
    mappingCoconeSquare R f ≫ (DGFullSubcategory.inclusion (R := R)).mapDGNerve =
      dgNerve.mappingCoconeSquare R f :=
  DGFullSubcategory.liftDGNerve_comp_mapDGNerve _ _

/-- The upper triangle of the K-injective cocone square is the lifted triangle through zero. -/
@[reassoc (attr := simp)]
lemma ι_zero_mappingCoconeSquare :
    prodStdSimplex₁.ι 0 ≫ mappingCoconeSquare R f =
      SSet.yonedaEquiv.symm (zeroTriangle R (mappingCocone f) Y) := by
  rw [← cancel_mono (DGFullSubcategory.inclusion (R := R)).mapDGNerve, Category.assoc,
    mappingCoconeSquare_comp_inclusion, dgNerve.ι_zero_mappingCoconeSquare,
    SSet.yonedaEquiv_symm_comp, EnrichedFunctor.mapDGNerve_app,
    mapDGNerveSimplex_inclusion_zeroTriangle]

/-- The lower triangle of the K-injective cocone square is the lifted triangle through `X`,
with coherence `-mappingCocone.snd f`. -/
@[reassoc (attr := simp)]
lemma ι_one_mappingCoconeSquare :
    prodStdSimplex₁.ι 1 ≫ mappingCoconeSquare R f =
      SSet.yonedaEquiv.symm (mappingCoconeTriangle R f) := by
  rw [← cancel_mono (DGFullSubcategory.inclusion (R := R)).mapDGNerve, Category.assoc,
    mappingCoconeSquare_comp_inclusion, dgNerve.ι_one_mappingCoconeSquare,
    SSet.yonedaEquiv_symm_comp, EnrichedFunctor.mapDGNerve_app,
    mapDGNerveSimplex_inclusion_mappingCoconeTriangle]

end TauCeti.KInjectiveDGCategory
