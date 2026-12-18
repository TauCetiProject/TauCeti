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
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Fiber

/-!
# Cone squares in the dg nerve of K-injective complexes

K-injective complexes are closed under mapping cones and mapping cocones. Thus the
coherent cone and cocone squares of complexes lift to their full dg subcategory. The
lifts retain the original triangle coherences, including the negative second projection
in the cocone square. The squares are obtained by lifting the ambient squares along the
inclusion with `TauCeti.DGFullSubcategory.liftDGNerve`, so their images under the inclusion are
the ambient squares.

This is the candidate-diagram construction for the K-injective enhancement of
Lurie's *Higher Algebra*, Definition 1.3.5.8. The corner `(0, 1)` of both squares, the zero
complex, is a zero vertex of the dg nerve of K-injective complexes, so the cone square is a
cofibre square exactly when it is a pushout square
(`TauCeti.KInjectiveDGCategory.isCofiberSquare_mappingConeSquare_iff`), and the cocone square is
a fibre square exactly when it is a pullback square
(`TauCeti.KInjectiveDGCategory.isFiberSquare_mappingCoconeSquare_iff`). The universal properties
themselves are separate results.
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
      SSet.yonedaEquiv.symm (zeroTriangle R X (mappingCone f)) :=
  DGFullSubcategory.comp_liftDGNerve_eq_yonedaEquiv_symm _
    (mapDGNerveSimplex_inclusion_zeroTriangle R X (mappingCone f))
    (dgNerve.ι_zero_mappingConeSquare R f)

/-- The lower triangle of the K-injective cone square is the lifted triangle through `Y`,
with coherence `mappingCone.inl f`. -/
@[reassoc (attr := simp)]
lemma ι_one_mappingConeSquare :
    prodStdSimplex₁.ι 1 ≫ mappingConeSquare R f =
      SSet.yonedaEquiv.symm (mappingConeTriangle R f) :=
  DGFullSubcategory.comp_liftDGNerve_eq_yonedaEquiv_symm _
    (mapDGNerveSimplex_inclusion_mappingConeTriangle R f)
    (dgNerve.ι_one_mappingConeSquare R f)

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
      SSet.yonedaEquiv.symm (zeroTriangle R (mappingCocone f) Y) :=
  DGFullSubcategory.comp_liftDGNerve_eq_yonedaEquiv_symm _
    (mapDGNerveSimplex_inclusion_zeroTriangle R (mappingCocone f) Y)
    (dgNerve.ι_zero_mappingCoconeSquare R f)

/-- The lower triangle of the K-injective cocone square is the lifted triangle through `X`,
with coherence `-mappingCocone.snd f`. -/
@[reassoc (attr := simp)]
lemma ι_one_mappingCoconeSquare :
    prodStdSimplex₁.ι 1 ≫ mappingCoconeSquare R f =
      SSet.yonedaEquiv.symm (mappingCoconeTriangle R f) :=
  DGFullSubcategory.comp_liftDGNerve_eq_yonedaEquiv_symm _
    (mapDGNerveSimplex_inclusion_mappingCoconeTriangle R f)
    (dgNerve.ι_one_mappingCoconeSquare R f)

/-! ### The zero corners -/

variable {R} in
/-- A square in the dg nerve of K-injective complexes whose left edge, from `(0, 0)` to `(0, 1)`, is
a zero morphism into the zero complex has a zero vertex at `(0, 1)`. -/
private lemma isZeroVertex_vertex_zero_one {A : CochainComplex C ℤ}
    {τ : Δ[1] ⊗ Δ[1] ⟶ dgNerve R (KInjectiveDGCategory C)}
    (hτ : CartesianMonoidalCategory.lift (stdSimplex.σ 0 ≫ stdSimplex.δ 1) (𝟙 Δ[1]) ≫ τ ≫
        (DGFullSubcategory.inclusion (R := R)).mapDGNerve =
      SSet.yonedaEquiv.symm (DGNerve.Simplex.edge (0 : dgCycles R A (0 : CochainComplex C ℤ)))) :
    (dgNerve R (KInjectiveDGCategory C)).IsZeroVertex (square.vertex τ 0 1) := by
  -- The vertex `(0, 1)` is the target of the left edge.
  have hl : (CartesianMonoidalCategory.lift (stdSimplex.δ 1) (stdSimplex.δ 0) :
      Δ[0] ⟶ (Δ[1] ⊗ Δ[1] : SSet.{max u v})) = stdSimplex.δ 0 ≫
        CartesianMonoidalCategory.lift (stdSimplex.σ 0 ≫ stdSimplex.δ 1) (𝟙 Δ[1]) := by
    rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ stdSimplex.σ 0) (𝟙 _),
      Category.id_comp]
  have he : (dgNerve R (CochainComplex C ℤ)).δ 0
      (DGNerve.Simplex.edge (0 : dgCycles R A (0 : CochainComplex C ℤ))) =
        (dgNerveEquiv R (CochainComplex C ℤ)).symm 0 := by
    rw [← dgNerve.edgeMk_edge]
    exact (dgNerve.edgeMk R (CochainComplex C ℤ) (0 : dgCycles R A 0)).tgt_eq
  have hv : (DGFullSubcategory.inclusion (R := R)).mapDGNerve.app _ (square.vertex τ 0 1) =
      (dgNerveEquiv R (CochainComplex C ℤ)).symm 0 := by
    rw [square.vertex_def, ← SSet.yonedaEquiv_comp]
    -- `Fin.rev` exchanges the two vertices of `Δ[1]`.
    rw [show (Fin.rev 0 : Fin 2) = 1 from rfl, show (Fin.rev 1 : Fin 2) = 0 from rfl, hl,
      Category.assoc, Category.assoc,
      stdSimplex.yonedaEquiv_δ_comp, hτ]
    exact (congrArg ((dgNerve R (CochainComplex C ℤ)).δ 0) (Equiv.apply_symm_apply _ _)).trans he
  have hv' : (dgNerveEquiv R _ (square.vertex τ 0 1)).obj = 0 := by
    have h := congrArg (dgNerveEquiv R (CochainComplex C ℤ)) hv
    rwa [EnrichedFunctor.mapDGNerve_app, EnrichedFunctor.dgNerveEquiv_mapDGNerveSimplex,
      Equiv.apply_symm_apply, DGFullSubcategory.inclusion_obj] at h
  rw [← (dgNerveEquiv R _).symm_apply_apply (square.vertex τ 0 1), isZeroVertex_iff_acyclic, hv']
  exact fun n ↦ HomologicalComplex.ExactAt.of_isZero
    ((HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _))

/-- The vertex `(0, 1)` of the K-injective cone square, the zero complex, is a zero vertex. -/
lemma isZeroVertex_vertex_mappingConeSquare :
    (dgNerve R (KInjectiveDGCategory C)).IsZeroVertex
      (square.vertex (mappingConeSquare R f) 0 1) :=
  isZeroVertex_vertex_zero_one (by
    rw [mappingConeSquare_comp_inclusion, dgNerve.mappingConeSquare_left])

/-- The vertex `(0, 1)` of the K-injective cocone square, the zero complex, is a zero vertex. -/
lemma isZeroVertex_vertex_mappingCoconeSquare :
    (dgNerve R (KInjectiveDGCategory C)).IsZeroVertex
      (square.vertex (mappingCoconeSquare R f) 0 1) :=
  isZeroVertex_vertex_zero_one (by
    rw [mappingCoconeSquare_comp_inclusion, dgNerve.mappingCoconeSquare_left])

/-- The K-injective cone square is a cofibre square of its edge from `(0, 0)` to `(1, 0)` exactly
when it is a pushout square: its corner `(0, 1)` is a zero vertex. -/
theorem isCofiberSquare_mappingConeSquare_iff :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R f) 0) (mappingConeSquare R f) ↔
      IsPushoutSquare (mappingConeSquare R f) :=
  ⟨IsCofiberSquare.isPushoutSquare,
    fun h ↦ ⟨rfl, isZeroVertex_vertex_mappingConeSquare R f, h⟩⟩

/-- The K-injective cocone square is a fibre square of its edge from `(1, 0)` to `(1, 1)` exactly
when it is a pullback square: its corner `(0, 1)` is a zero vertex. -/
theorem isFiberSquare_mappingCoconeSquare_iff :
    IsFiberSquare (square.edgeSnd (mappingCoconeSquare R f) 1) (mappingCoconeSquare R f) ↔
      IsPullbackSquare (mappingCoconeSquare R f) :=
  ⟨IsFiberSquare.isPullbackSquare,
    fun h ↦ ⟨rfl, isZeroVertex_vertex_mappingCoconeSquare R f, h⟩⟩

end TauCeti.KInjectiveDGCategory
