/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.Equivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Square
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic

/-!
# Mapping cone and mapping cocone squares in the dg nerve

For a cochain map `f : X ⟶ Y`, the native dg nerve contains the candidate cofiber square
with corners `X, Y, 0, mappingCone f` and the candidate fiber square with corners
`mappingCocone f, X, 0, Y`. Their diagonals are zero. The triangle through `Y` in the
first square carries `mappingCone.inl f`; the triangle through `X` in the second carries
`-mappingCocone.snd f`. The triangles through zero are both instances of
`TauCeti.dgNerve.zeroTriangle` and carry zero homotopies.

Suppose the category has a zero object and the map has a homotopy cofibre. The edge and
vertex formulas compute all four sides and corners of both squares in the dg nerve. The
four equivalence criteria compare the edges for `f`, `mappingCone.inr f` and `mappingCocone.fst f`
with their images in the homotopy category. In particular,
`isEquivalence_edgeFst_mappingCoconeSquare_zero_iff` treats the cocone projection.

These are coherent diagrams, with both triangles specified. No universal property of
either square is asserted here.

A strictly commuting square of maps of complexes induces maps of mapping cones and cocones. The
edges and the filling cochains of the triangles are compatible with these maps on the nose. For the
edge `X ⟶ Y` of both triangles this is the given square, and the long edges are zero.

The construction uses Mathlib's mapping cone differential and its shifted mapping cocone, due to
Joël Riou, and the dg-nerve 2-simplex equation `d η = g ∘ f - h` of Lurie's *Higher Algebra*,
Construction 1.3.1.6 and §1.3.2.
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
open CochainComplex HomComplex SSet HomologicalComplex
open scoped ZeroObject

namespace TauCeti.dgNerve

variable (R : Type v) [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear R C] [HasZeroObject C]
  {X Y : CochainComplex C ℤ} (f : X ⟶ Y) [HasHomotopyCofiber f]

/-- The triangle `X → Y → Cone(f)` with zero long edge and the canonical cone homotopy. -/
def mappingConeTriangle : (dgNerve R (CochainComplex C ℤ)) _⦋2⦌ :=
  DGNerve.Simplex.mk₂ (cochainHomLinearEquivDGCycles R _ _ f)
    (cochainHomLinearEquivDGCycles R _ _ (mappingCone.inr f)) 0 (mappingCone.inl f) (by
      simp only [cochainHomLinearEquivDGCycles_apply_coe]
      rw [dgCompZero_ofHom, dgDifferential_linearHomComplex]
      simp only [Submodule.coe_zero, sub_zero]
      exact mappingCone.δ_inl f)

/-- The triangle `A → 0 → B` with zero long edge and zero homotopy. -/
def zeroTriangle (A B : CochainComplex C ℤ) : (dgNerve R (CochainComplex C ℤ)) _⦋2⦌ :=
  DGNerve.Simplex.mk₂ (0 : dgCycles R A (0 : CochainComplex C ℤ))
    (0 : dgCycles R (0 : CochainComplex C ℤ) B) 0 0 (by simp)

/-- The triangle through zero has zero long edge. -/
@[simp]
lemma δ_one_zeroTriangle (A B : CochainComplex C ℤ) :
    (dgNerve R (CochainComplex C ℤ)).δ 1 (zeroTriangle R A B) =
      DGNerve.Simplex.edge (0 : dgCycles R A B) := by
  rw [dgNerve_δ, zeroTriangle, DGNerve.Simplex.mk₂_map_δ_one]

omit [HasZeroObject C] in
/-- The cone triangle has zero long edge. -/
@[simp]
lemma δ_one_mappingConeTriangle :
    (dgNerve R (CochainComplex C ℤ)).δ 1 (mappingConeTriangle R f) =
      DGNerve.Simplex.edge (0 : dgCycles R X (mappingCone f)) := by
  rw [dgNerve_δ, mappingConeTriangle, DGNerve.Simplex.mk₂_map_δ_one]

/-- The candidate cofiber square, with `X` at `(0,0)`, `Y` at `(1,0)`, zero at `(0,1)`
and the mapping cone at `(1,1)`. -/
def mappingConeSquare : Δ[1] ⊗ Δ[1] ⟶ dgNerve R (CochainComplex C ℤ) :=
  prodStdSimplex₁.squareDesc (SSet.yonedaEquiv.symm (zeroTriangle R X (mappingCone f)))
    (SSet.yonedaEquiv.symm (mappingConeTriangle R f)) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      simp)

/-- Restriction of the cone square to its triangle through zero. -/
@[reassoc (attr := simp)]
lemma ι_zero_mappingConeSquare :
    prodStdSimplex₁.ι 0 ≫ mappingConeSquare R f =
      SSet.yonedaEquiv.symm (zeroTriangle R X (mappingCone f)) := by
  simp [mappingConeSquare]

/-- Restriction of the cone square to its triangle through `Y`. -/
@[reassoc (attr := simp)]
lemma ι_one_mappingConeSquare :
    prodStdSimplex₁.ι 1 ≫ mappingConeSquare R f =
      SSet.yonedaEquiv.symm (mappingConeTriangle R f) := by
  simp [mappingConeSquare]

/-- The triangle `Cocone(f) → X → Y` with zero long edge and homotopy `-snd`. -/
def mappingCoconeTriangle : (dgNerve R (CochainComplex C ℤ)) _⦋2⦌ :=
  DGNerve.Simplex.mk₂ (cochainHomLinearEquivDGCycles R _ _ (mappingCocone.fst f))
    (cochainHomLinearEquivDGCycles R _ _ f) 0 (-mappingCocone.snd f) (by
      simp only [cochainHomLinearEquivDGCycles_apply_coe]
      rw [dgCompZero_ofHom, dgDifferential_linearHomComplex]
      simp only [Submodule.coe_zero, sub_zero]
      rw [δ_neg, neg_eq_iff_eq_neg]
      exact mappingCocone.δ_snd f)

omit [HasZeroObject C] in
/-- The cocone triangle has zero long edge. -/
@[simp]
lemma δ_one_mappingCoconeTriangle :
    (dgNerve R (CochainComplex C ℤ)).δ 1 (mappingCoconeTriangle R f) =
      DGNerve.Simplex.edge (0 : dgCycles R (mappingCocone f) Y) := by
  rw [dgNerve_δ, mappingCoconeTriangle, DGNerve.Simplex.mk₂_map_δ_one]

/-- The candidate fiber square, with `Cocone(f)` at `(0,0)`, `X` at `(1,0)`, zero at `(0,1)`
and `Y` at `(1,1)`. -/
def mappingCoconeSquare : Δ[1] ⊗ Δ[1] ⟶ dgNerve R (CochainComplex C ℤ) :=
  prodStdSimplex₁.squareDesc (SSet.yonedaEquiv.symm (zeroTriangle R (mappingCocone f) Y))
    (SSet.yonedaEquiv.symm (mappingCoconeTriangle R f)) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      simp)

/-- Restriction of the cocone square to its triangle through zero. -/
@[reassoc (attr := simp)]
lemma ι_zero_mappingCoconeSquare :
    prodStdSimplex₁.ι 0 ≫ mappingCoconeSquare R f =
      SSet.yonedaEquiv.symm (zeroTriangle R (mappingCocone f) Y) := by
  simp [mappingCoconeSquare]

/-- Restriction of the cocone square to its triangle through `X`. -/
@[reassoc (attr := simp)]
lemma ι_one_mappingCoconeSquare :
    prodStdSimplex₁.ι 1 ≫ mappingCoconeSquare R f =
      SSet.yonedaEquiv.symm (mappingCoconeTriangle R f) := by
  simp [mappingCoconeSquare]

omit [HasZeroObject C] in
/-- The ordered vertices of `mappingConeTriangle`. -/
@[simp]
lemma mappingConeTriangle_obj :
    DGNerve.Simplex.obj (mappingConeTriangle R f) = ![X, Y, mappingCone f] := by
  simp [mappingConeTriangle]

omit [HasZeroObject C] in
/-- The homotopy carried by `mappingConeTriangle`. -/
@[simp]
lemma mappingConeTriangle_coh :
    (mappingConeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍
      mappingCone.inl f := by
  rw [mappingConeTriangle]
  exact DGNerve.Simplex.mk₂_coh_zero_two_singleton_heq _ _ _ _ _

omit [HasZeroObject C] in
/-- The first edge of `mappingConeTriangle`. -/
@[simp]
lemma δ_two_mappingConeTriangle :
    (dgNerve R (CochainComplex C ℤ)).δ 2 (mappingConeTriangle R f) =
      DGNerve.Simplex.edge (cochainHomLinearEquivDGCycles R _ _ f) := by
  rw [dgNerve_δ, mappingConeTriangle, DGNerve.Simplex.mk₂_map_δ_two]

omit [HasZeroObject C] in
/-- The second edge of `mappingConeTriangle`. -/
@[simp]
lemma δ_zero_mappingConeTriangle :
    (dgNerve R (CochainComplex C ℤ)).δ 0 (mappingConeTriangle R f) =
      DGNerve.Simplex.edge (cochainHomLinearEquivDGCycles R _ _ (mappingCone.inr f)) := by
  rw [dgNerve_δ, mappingConeTriangle, DGNerve.Simplex.mk₂_map_δ_zero]

/-- The ordered vertices of `zeroTriangle`. -/
@[simp]
lemma zeroTriangle_obj (A B : CochainComplex C ℤ) :
    DGNerve.Simplex.obj (zeroTriangle R A B) =
      ![A, (0 : CochainComplex C ℤ), B] := by
  simp [zeroTriangle]

/-- The homotopy carried by `zeroTriangle`. -/
@[simp]
lemma zeroTriangle_coh (A B : CochainComplex C ℤ) :
    (zeroTriangle R A B).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍
      (0 : Cochain A B (-1)) := by
  rw [zeroTriangle]
  exact DGNerve.Simplex.mk₂_coh_zero_two_singleton_heq _ _ _ _ _

/-- The first edge of `zeroTriangle`. -/
@[simp]
lemma δ_two_zeroTriangle (A B : CochainComplex C ℤ) :
    (dgNerve R (CochainComplex C ℤ)).δ 2 (zeroTriangle R A B) =
      DGNerve.Simplex.edge ((0 : dgCycles R A (0 : CochainComplex C ℤ))) := by
  rw [dgNerve_δ, zeroTriangle, DGNerve.Simplex.mk₂_map_δ_two]

/-- The second edge of `zeroTriangle`. -/
@[simp]
lemma δ_zero_zeroTriangle (A B : CochainComplex C ℤ) :
    (dgNerve R (CochainComplex C ℤ)).δ 0 (zeroTriangle R A B) =
      DGNerve.Simplex.edge ((0 : dgCycles R (0 : CochainComplex C ℤ) B)) := by
  rw [dgNerve_δ, zeroTriangle, DGNerve.Simplex.mk₂_map_δ_zero]

omit [HasZeroObject C] in
/-- The ordered vertices of `mappingCoconeTriangle`. -/
@[simp]
lemma mappingCoconeTriangle_obj :
    DGNerve.Simplex.obj (mappingCoconeTriangle R f) = ![mappingCocone f, X, Y] := by
  simp [mappingCoconeTriangle]

omit [HasZeroObject C] in
/-- The homotopy carried by `mappingCoconeTriangle`. -/
@[simp]
lemma mappingCoconeTriangle_coh :
    (mappingCoconeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍
      -mappingCocone.snd f := by
  rw [mappingCoconeTriangle]
  exact DGNerve.Simplex.mk₂_coh_zero_two_singleton_heq _ _ _ _ _

omit [HasZeroObject C] in
/-- The first edge of `mappingCoconeTriangle`. -/
@[simp]
lemma δ_two_mappingCoconeTriangle :
    (dgNerve R (CochainComplex C ℤ)).δ 2 (mappingCoconeTriangle R f) =
      DGNerve.Simplex.edge (cochainHomLinearEquivDGCycles R _ _ (mappingCocone.fst f)) := by
  rw [dgNerve_δ, mappingCoconeTriangle, DGNerve.Simplex.mk₂_map_δ_two]

omit [HasZeroObject C] in
/-- The second edge of `mappingCoconeTriangle`. -/
@[simp]
lemma δ_zero_mappingCoconeTriangle :
    (dgNerve R (CochainComplex C ℤ)).δ 0 (mappingCoconeTriangle R f) =
      DGNerve.Simplex.edge (cochainHomLinearEquivDGCycles R _ _ f) := by
  rw [dgNerve_δ, mappingCoconeTriangle, DGNerve.Simplex.mk₂_map_δ_zero]

/-- The bottom edge of the candidate mappingCone square. -/
@[reassoc (attr := simp)]
lemma mappingConeSquare_bottom :
    lift (𝟙 Δ[1]) (stdSimplex.σ 0 ≫ stdSimplex.δ 1) ≫ mappingConeSquare R f =
      SSet.yonedaEquiv.symm (DGNerve.Simplex.edge (cochainHomLinearEquivDGCycles R _ _ f)) := by
  rw [← prodStdSimplex₁.δ_two_ι_one_eq_lift_assoc, ι_one_mappingConeSquare,
    stdSimplex.δ_comp_yonedaEquiv_symm, δ_two_mappingConeTriangle]

/-- The right edge of the candidate mappingCone square. -/
@[reassoc (attr := simp)]
lemma mappingConeSquare_right :
    lift (stdSimplex.σ 0 ≫ stdSimplex.δ 0) (𝟙 Δ[1]) ≫ mappingConeSquare R f =
      SSet.yonedaEquiv.symm (DGNerve.Simplex.edge
        (cochainHomLinearEquivDGCycles R _ _ (mappingCone.inr f))) := by
  rw [← prodStdSimplex₁.δ_zero_ι_one_eq_lift_assoc, ι_one_mappingConeSquare,
    stdSimplex.δ_comp_yonedaEquiv_symm, δ_zero_mappingConeTriangle]

/-- The left edge of the candidate mappingCone square. -/
@[reassoc (attr := simp)]
lemma mappingConeSquare_left :
    lift (stdSimplex.σ 0 ≫ stdSimplex.δ 1) (𝟙 Δ[1]) ≫ mappingConeSquare R f =
      SSet.yonedaEquiv.symm (DGNerve.Simplex.edge
        ((0 : dgCycles R X (0 : CochainComplex C ℤ)))) := by
  rw [← prodStdSimplex₁.δ_two_ι_zero_eq_lift_assoc, ι_zero_mappingConeSquare,
    stdSimplex.δ_comp_yonedaEquiv_symm, δ_two_zeroTriangle]

/-- The top edge of the candidate mappingCone square. -/
@[reassoc (attr := simp)]
lemma mappingConeSquare_top :
    lift (𝟙 Δ[1]) (stdSimplex.σ 0 ≫ stdSimplex.δ 0) ≫ mappingConeSquare R f =
      SSet.yonedaEquiv.symm (DGNerve.Simplex.edge
        ((0 : dgCycles R (0 : CochainComplex C ℤ) (mappingCone f)))) := by
  rw [← prodStdSimplex₁.δ_zero_ι_zero_eq_lift_assoc, ι_zero_mappingConeSquare,
    stdSimplex.δ_comp_yonedaEquiv_symm, δ_zero_zeroTriangle]

/-- The diagonal of the candidate mappingCone square is zero. -/
@[reassoc (attr := simp)]
lemma mappingConeSquare_diagonal :
    lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ mappingConeSquare R f =
      SSet.yonedaEquiv.symm (DGNerve.Simplex.edge (0 : dgCycles R X (mappingCone f))) := by
  rw [← prodStdSimplex₁.δ_one_ι_zero_eq_lift_assoc,
    ι_zero_mappingConeSquare, stdSimplex.δ_comp_yonedaEquiv_symm,
    δ_one_zeroTriangle]

/-- The bottom edge of the candidate mappingCocone square. -/
@[reassoc (attr := simp)]
lemma mappingCoconeSquare_bottom :
    lift (𝟙 Δ[1]) (stdSimplex.σ 0 ≫ stdSimplex.δ 1) ≫ mappingCoconeSquare R f =
      SSet.yonedaEquiv.symm (DGNerve.Simplex.edge
        (cochainHomLinearEquivDGCycles R _ _ (mappingCocone.fst f))) := by
  rw [← prodStdSimplex₁.δ_two_ι_one_eq_lift_assoc, ι_one_mappingCoconeSquare,
    stdSimplex.δ_comp_yonedaEquiv_symm, δ_two_mappingCoconeTriangle]

/-- The right edge of the candidate mappingCocone square. -/
@[reassoc (attr := simp)]
lemma mappingCoconeSquare_right :
    lift (stdSimplex.σ 0 ≫ stdSimplex.δ 0) (𝟙 Δ[1]) ≫ mappingCoconeSquare R f =
      SSet.yonedaEquiv.symm (DGNerve.Simplex.edge (cochainHomLinearEquivDGCycles R _ _ f)) := by
  rw [← prodStdSimplex₁.δ_zero_ι_one_eq_lift_assoc, ι_one_mappingCoconeSquare,
    stdSimplex.δ_comp_yonedaEquiv_symm, δ_zero_mappingCoconeTriangle]

/-- The left edge of the candidate mappingCocone square. -/
@[reassoc (attr := simp)]
lemma mappingCoconeSquare_left :
    lift (stdSimplex.σ 0 ≫ stdSimplex.δ 1) (𝟙 Δ[1]) ≫ mappingCoconeSquare R f =
      SSet.yonedaEquiv.symm (DGNerve.Simplex.edge
        ((0 : dgCycles R (mappingCocone f) (0 : CochainComplex C ℤ)))) := by
  rw [← prodStdSimplex₁.δ_two_ι_zero_eq_lift_assoc, ι_zero_mappingCoconeSquare,
    stdSimplex.δ_comp_yonedaEquiv_symm, δ_two_zeroTriangle]

/-- The top edge of the candidate mappingCocone square. -/
@[reassoc (attr := simp)]
lemma mappingCoconeSquare_top :
    lift (𝟙 Δ[1]) (stdSimplex.σ 0 ≫ stdSimplex.δ 0) ≫ mappingCoconeSquare R f =
      SSet.yonedaEquiv.symm (DGNerve.Simplex.edge
        ((0 : dgCycles R (0 : CochainComplex C ℤ) Y))) := by
  rw [← prodStdSimplex₁.δ_zero_ι_zero_eq_lift_assoc, ι_zero_mappingCoconeSquare,
    stdSimplex.δ_comp_yonedaEquiv_symm, δ_zero_zeroTriangle]

/-- The diagonal of the candidate mappingCocone square is zero. -/
@[reassoc (attr := simp)]
lemma mappingCoconeSquare_diagonal :
    lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ mappingCoconeSquare R f =
      SSet.yonedaEquiv.symm (DGNerve.Simplex.edge (0 : dgCycles R (mappingCocone f) Y)) := by
  rw [← prodStdSimplex₁.δ_one_ι_zero_eq_lift_assoc,
    ι_zero_mappingCoconeSquare, stdSimplex.δ_comp_yonedaEquiv_symm,
    δ_one_zeroTriangle]

/-! ### Edges and vertices of the two squares -/

/-- The edge from (0,0) to (1,0) of the cone square as a simplex of the dg nerve. -/
@[simp]
lemma edgeFst_mappingConeSquare_zero_edge :
    (square.edgeFst (mappingConeSquare R f) 0).edge =
      DGNerve.Simplex.edge (cochainHomLinearEquivDGCycles R _ _ f) := by
  rw [square.edgeFst_zero_edge_eq_δ, ι_one_mappingConeSquare,
    Equiv.apply_symm_apply, δ_two_mappingConeTriangle]

/-- The (0,0) vertex of the cone square. -/
@[simp]
lemma vertex_mappingConeSquare_zero_zero :
    square.vertex (mappingConeSquare R f) 0 0 =
      (dgNerveEquiv R (CochainComplex C ℤ)).symm X := by
  rw [← (square.edgeFst (mappingConeSquare R f) 0).src_eq,
    edgeFst_mappingConeSquare_zero_edge, ← edgeMk_edge R (CochainComplex C ℤ)]
  exact Edge.src_eq _

/-- The (1,0) vertex of the cone square. -/
@[simp]
lemma vertex_mappingConeSquare_one_zero :
    square.vertex (mappingConeSquare R f) 1 0 =
      (dgNerveEquiv R (CochainComplex C ℤ)).symm Y := by
  rw [← (square.edgeFst (mappingConeSquare R f) 0).tgt_eq,
    edgeFst_mappingConeSquare_zero_edge, ← edgeMk_edge R (CochainComplex C ℤ)]
  exact Edge.tgt_eq _

/-- The right edge of the cone square as a simplex of the dg nerve. -/
@[simp]
lemma edgeSnd_mappingConeSquare_one_edge :
    (square.edgeSnd (mappingConeSquare R f) 1).edge =
      DGNerve.Simplex.edge (cochainHomLinearEquivDGCycles R _ _ (mappingCone.inr f)) := by
  rw [square.edgeSnd_one_edge_eq_δ, ι_one_mappingConeSquare,
    Equiv.apply_symm_apply, δ_zero_mappingConeTriangle]

/-- The (1,1) vertex of the cone square. -/
@[simp]
lemma vertex_mappingConeSquare_one_one :
    square.vertex (mappingConeSquare R f) 1 1 =
      (dgNerveEquiv R (CochainComplex C ℤ)).symm (mappingCone f) := by
  rw [← (square.edgeSnd (mappingConeSquare R f) 1).tgt_eq,
    edgeSnd_mappingConeSquare_one_edge, ← edgeMk_edge R (CochainComplex C ℤ)]
  exact Edge.tgt_eq _

/-- The left edge of the cone square as a simplex of the dg nerve. -/
@[simp]
lemma edgeSnd_mappingConeSquare_zero_edge :
    (square.edgeSnd (mappingConeSquare R f) 0).edge =
      DGNerve.Simplex.edge (0 : dgCycles R X (0 : CochainComplex C ℤ)) := by
  rw [square.edgeSnd_zero_edge_eq_δ, ι_zero_mappingConeSquare,
    Equiv.apply_symm_apply, δ_two_zeroTriangle]

/-- The (0,1) vertex of the cone square. -/
@[simp]
lemma vertex_mappingConeSquare_zero_one :
    square.vertex (mappingConeSquare R f) 0 1 =
      (dgNerveEquiv R (CochainComplex C ℤ)).symm (0 : CochainComplex C ℤ) := by
  rw [← (square.edgeSnd (mappingConeSquare R f) 0).tgt_eq,
    edgeSnd_mappingConeSquare_zero_edge, ← edgeMk_edge R (CochainComplex C ℤ)]
  exact Edge.tgt_eq _

/-- The edge from (0,1) to (1,1) of the cone square as a simplex of the dg nerve. -/
@[simp]
lemma edgeFst_mappingConeSquare_one_edge :
    (square.edgeFst (mappingConeSquare R f) 1).edge =
      DGNerve.Simplex.edge (0 : dgCycles R (0 : CochainComplex C ℤ) (mappingCone f)) := by
  rw [square.edgeFst_one_edge_eq_δ, ι_zero_mappingConeSquare,
    Equiv.apply_symm_apply, δ_zero_zeroTriangle]

/-- The edge from (0,0) to (1,0) of the cocone square as a simplex of the dg nerve. -/
@[simp]
lemma edgeFst_mappingCoconeSquare_zero_edge :
    (square.edgeFst (mappingCoconeSquare R f) 0).edge =
      DGNerve.Simplex.edge (cochainHomLinearEquivDGCycles R _ _ (mappingCocone.fst f)) := by
  rw [square.edgeFst_zero_edge_eq_δ, ι_one_mappingCoconeSquare,
    Equiv.apply_symm_apply, δ_two_mappingCoconeTriangle]

/-- The (0,0) vertex of the cocone square. -/
@[simp]
lemma vertex_mappingCoconeSquare_zero_zero :
    square.vertex (mappingCoconeSquare R f) 0 0 =
      (dgNerveEquiv R (CochainComplex C ℤ)).symm (mappingCocone f) := by
  rw [← (square.edgeFst (mappingCoconeSquare R f) 0).src_eq,
    edgeFst_mappingCoconeSquare_zero_edge, ← edgeMk_edge R (CochainComplex C ℤ)]
  exact Edge.src_eq _

/-- The (1,0) vertex of the cocone square. -/
@[simp]
lemma vertex_mappingCoconeSquare_one_zero :
    square.vertex (mappingCoconeSquare R f) 1 0 =
      (dgNerveEquiv R (CochainComplex C ℤ)).symm X := by
  rw [← (square.edgeFst (mappingCoconeSquare R f) 0).tgt_eq,
    edgeFst_mappingCoconeSquare_zero_edge, ← edgeMk_edge R (CochainComplex C ℤ)]
  exact Edge.tgt_eq _

/-- The right edge of the cocone square as a simplex of the dg nerve. -/
@[simp]
lemma edgeSnd_mappingCoconeSquare_one_edge :
    (square.edgeSnd (mappingCoconeSquare R f) 1).edge =
      DGNerve.Simplex.edge (cochainHomLinearEquivDGCycles R _ _ f) := by
  rw [square.edgeSnd_one_edge_eq_δ, ι_one_mappingCoconeSquare,
    Equiv.apply_symm_apply, δ_zero_mappingCoconeTriangle]

/-- The (1,1) vertex of the cocone square. -/
@[simp]
lemma vertex_mappingCoconeSquare_one_one :
    square.vertex (mappingCoconeSquare R f) 1 1 =
      (dgNerveEquiv R (CochainComplex C ℤ)).symm Y := by
  rw [← (square.edgeSnd (mappingCoconeSquare R f) 1).tgt_eq,
    edgeSnd_mappingCoconeSquare_one_edge, ← edgeMk_edge R (CochainComplex C ℤ)]
  exact Edge.tgt_eq _

/-- The left edge of the cocone square as a simplex of the dg nerve. -/
@[simp]
lemma edgeSnd_mappingCoconeSquare_zero_edge :
    (square.edgeSnd (mappingCoconeSquare R f) 0).edge =
      DGNerve.Simplex.edge (0 : dgCycles R (mappingCocone f) (0 : CochainComplex C ℤ)) := by
  rw [square.edgeSnd_zero_edge_eq_δ, ι_zero_mappingCoconeSquare,
    Equiv.apply_symm_apply, δ_two_zeroTriangle]

/-- The (0,1) vertex of the cocone square. -/
@[simp]
lemma vertex_mappingCoconeSquare_zero_one :
    square.vertex (mappingCoconeSquare R f) 0 1 =
      (dgNerveEquiv R (CochainComplex C ℤ)).symm (0 : CochainComplex C ℤ) := by
  rw [← (square.edgeSnd (mappingCoconeSquare R f) 0).tgt_eq,
    edgeSnd_mappingCoconeSquare_zero_edge, ← edgeMk_edge R (CochainComplex C ℤ)]
  exact Edge.tgt_eq _

/-- The edge from (0,1) to (1,1) of the cocone square as a simplex of the dg nerve. -/
@[simp]
lemma edgeFst_mappingCoconeSquare_one_edge :
    (square.edgeFst (mappingCoconeSquare R f) 1).edge =
      DGNerve.Simplex.edge (0 : dgCycles R (0 : CochainComplex C ℤ) Y) := by
  rw [square.edgeFst_one_edge_eq_δ, ι_zero_mappingCoconeSquare,
    Equiv.apply_symm_apply, δ_zero_zeroTriangle]

/-- The edge from `X` to `Y` in the cone square is an equivalence precisely when
`f` becomes invertible in the homotopy category. -/
lemma isEquivalence_edgeFst_mappingConeSquare_zero_iff :
    (square.edgeFst (mappingConeSquare R f) 0).IsEquivalence ↔
      IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map f) :=
  (Edge.isEquivalence_iff_of_edge_eq ((edgeFst_mappingConeSquare_zero_edge R f).trans
    (edgeMk_edge R (CochainComplex C ℤ) _).symm)).trans
      (isEquivalence_edgeMk_cochainComplex_iff f)

/-- The edge from `Y` to `mappingCone f` in the cone square is an equivalence precisely when
`mappingCone.inr f` becomes invertible in the homotopy category. -/
lemma isEquivalence_edgeSnd_mappingConeSquare_one_iff :
    (square.edgeSnd (mappingConeSquare R f) 1).IsEquivalence ↔
      IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map (mappingCone.inr f)) :=
  (Edge.isEquivalence_iff_of_edge_eq ((edgeSnd_mappingConeSquare_one_edge R f).trans
    (edgeMk_edge R (CochainComplex C ℤ) _).symm)).trans
      (isEquivalence_edgeMk_cochainComplex_iff (mappingCone.inr f))

/-- The edge from the mapping cocone to the source of `f` is an equivalence precisely when
the cocone projection becomes invertible in the homotopy category. -/
lemma isEquivalence_edgeFst_mappingCoconeSquare_zero_iff :
    (square.edgeFst (mappingCoconeSquare R f) 0).IsEquivalence ↔
      IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map (mappingCocone.fst f)) :=
  (Edge.isEquivalence_iff_of_edge_eq ((edgeFst_mappingCoconeSquare_zero_edge R f).trans
    (edgeMk_edge R (CochainComplex C ℤ) _).symm)).trans
      (isEquivalence_edgeMk_cochainComplex_iff (mappingCocone.fst f))

/-- The edge from `X` to `Y` in the cocone square is an equivalence precisely when
`f` becomes invertible in the homotopy category. -/
lemma isEquivalence_edgeSnd_mappingCoconeSquare_one_iff :
    (square.edgeSnd (mappingCoconeSquare R f) 1).IsEquivalence ↔
      IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map f) :=
  (Edge.isEquivalence_iff_of_edge_eq ((edgeSnd_mappingCoconeSquare_one_edge R f).trans
    (edgeMk_edge R (CochainComplex C ℤ) _).symm)).trans
      (isEquivalence_edgeMk_cochainComplex_iff f)

/-! ### The filling cochains and the edges in terms of inclusions and projections -/

variable {R f}

omit [HasZeroObject C] in
/-- A cochain heterogeneously equal to the filling cochain of the cone triangle is
`mappingCone.inl f`. -/
lemma eq_inl_of_mappingConeTriangle_coh_heq {γ : DGHom R (-1) X (mappingCone f)}
    (hγ : (mappingConeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ) :
    γ = mappingCone.inl f :=
  eq_of_heq (hγ.symm.trans (mappingConeTriangle_coh R f))

omit [HasZeroObject C] in
/-- The third morphism of the mapping cone triangle carries the filling cochain of the cone triangle
to minus the degree `-1` cochain from `K` to `K⟦1⟧` given by the identity. -/
theorem dgComp_coh_triangle_mor₃ [HasBinaryBiproducts C] {K L : CochainComplex C ℤ} {g : K ⟶ L}
    {γ : DGHom R (-1) K (mappingCone g)}
    (hγ : (mappingConeTriangle R g).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ) :
    dgComp R γ (cochainHomLinearEquivDGCycles R _ _ (mappingCone.triangle g).mor₃).val
        (add_zero (-1)) =
      -(Cochain.ofHom (𝟙 K)).rightShift 1 (-1) (by omega) := by
  rw [eq_inl_of_mappingConeTriangle_coh_heq hγ, cochainHomLinearEquivDGCycles_apply_coe,
    dgComp_degree_zero_right]
  exact mappingCone.inl_comp_triangle_mor₃ g

omit [HasZeroObject C] in
/-- A cochain heterogeneously equal to the filling cochain of the cocone triangle is
`-mappingCocone.snd f`. -/
lemma eq_neg_snd_of_mappingCoconeTriangle_coh_heq {γ : DGHom R (-1) (mappingCocone f) Y}
    (hγ : (mappingCoconeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ) :
    γ = -mappingCocone.snd f :=
  eq_of_heq (hγ.symm.trans (mappingCoconeTriangle_coh R f))

omit [HasZeroObject C] in
/-- A closed morphism whose edge is the face `Y ⟶ mappingCone f` of the cone triangle is
`mappingCone.inr f`. -/
lemma val_eq_ofHom_inr_of_δ_zero_mappingConeTriangle_eq {e : dgCycles R Y (mappingCone f)}
    (he : (dgNerve R (CochainComplex C ℤ)).δ 0 (mappingConeTriangle R f) =
      DGNerve.Simplex.edge e) :
    e.val = Cochain.ofHom (mappingCone.inr f) := by
  rw [δ_zero_mappingConeTriangle] at he
  rw [← DGNerve.Simplex.edge_injective he, cochainHomLinearEquivDGCycles_apply_coe]

omit [HasZeroObject C] in
/-- A closed morphism whose edge is the face `mappingCocone f ⟶ X` of the cocone triangle is
`mappingCocone.fst f`. -/
lemma val_eq_ofHom_fst_of_δ_two_mappingCoconeTriangle_eq
    {e : dgCycles R (mappingCocone f) X}
    (he : (dgNerve R (CochainComplex C ℤ)).δ 2 (mappingCoconeTriangle R f) =
      DGNerve.Simplex.edge e) :
    e.val = Cochain.ofHom (mappingCocone.fst f) := by
  rw [δ_two_mappingCoconeTriangle] at he
  rw [← DGNerve.Simplex.edge_injective he, cochainHomLinearEquivDGCycles_apply_coe]

/-! ### Naturality in strictly commuting squares -/

section Naturality

variable [HasBinaryBiproducts C] {X₁ Y₁ X₂ Y₂ : CochainComplex C ℤ} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
  {a : X₁ ⟶ X₂} {b : Y₁ ⟶ Y₂} (comm : f₁ ≫ b = a ≫ f₂)

omit [HasZeroObject C] in
/-- The edges `Y ⟶ mappingCone f` of the cone triangles commute with the map of mapping cones
induced by a commuting square. -/
theorem dgComp_edge_mappingCone_map {e₁ : dgCycles R Y₁ (mappingCone f₁)}
    {e₂ : dgCycles R Y₂ (mappingCone f₂)}
    (he₁ : (dgNerve R (CochainComplex C ℤ)).δ 0 (mappingConeTriangle R f₁) =
      DGNerve.Simplex.edge e₁)
    (he₂ : (dgNerve R (CochainComplex C ℤ)).δ 0 (mappingConeTriangle R f₂) =
      DGNerve.Simplex.edge e₂) :
    dgComp R e₁.val (cochainHomLinearEquivDGCycles R _ _ (mappingCone.map f₁ f₂ a b comm)).val
        (add_zero 0) =
      dgComp R (cochainHomLinearEquivDGCycles R _ _ b).val e₂.val (zero_add 0) := by
  rw [val_eq_ofHom_inr_of_δ_zero_mappingConeTriangle_eq he₁,
    val_eq_ofHom_inr_of_δ_zero_mappingConeTriangle_eq he₂]
  simp only [cochainHomLinearEquivDGCycles_apply_coe, dgComp_degree_zero_right]
  refine Cochain.ext₀ _ _ fun p ↦ ?_
  simp

omit [HasZeroObject C] in
/-- The filling cochains of the cone triangles commute with the map of mapping cones induced by a
commuting square. -/
theorem dgComp_coh_mappingCone_map {γ₁ : DGHom R (-1) X₁ (mappingCone f₁)}
    {γ₂ : DGHom R (-1) X₂ (mappingCone f₂)}
    (hγ₁ : (mappingConeTriangle R f₁).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ₁)
    (hγ₂ : (mappingConeTriangle R f₂).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ₂) :
    dgComp R γ₁ (cochainHomLinearEquivDGCycles R _ _ (mappingCone.map f₁ f₂ a b comm)).val
        (add_zero (-1)) =
      dgComp R (cochainHomLinearEquivDGCycles R _ _ a).val γ₂ (zero_add (-1)) := by
  rw [eq_inl_of_mappingConeTriangle_coh_heq hγ₁, eq_inl_of_mappingConeTriangle_coh_heq hγ₂]
  simp only [cochainHomLinearEquivDGCycles_apply_coe, dgComp_degree_zero_right,
    dgComp_degree_zero_left]
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  simp

omit [HasZeroObject C] in
/-- The edges `mappingCocone f ⟶ X` of the cocone triangles commute with the map of mapping cocones
induced by a commuting square. -/
theorem dgComp_mappingCocone_map_edge {e₁ : dgCycles R (mappingCocone f₁) X₁}
    {e₂ : dgCycles R (mappingCocone f₂) X₂}
    (he₁ : (dgNerve R (CochainComplex C ℤ)).δ 2 (mappingCoconeTriangle R f₁) =
      DGNerve.Simplex.edge e₁)
    (he₂ : (dgNerve R (CochainComplex C ℤ)).δ 2 (mappingCoconeTriangle R f₂) =
      DGNerve.Simplex.edge e₂) :
    dgComp R (cochainHomLinearEquivDGCycles R _ _ (mappingCocone.map f₁ f₂ a b comm)).val e₂.val
        (zero_add 0) =
      dgComp R e₁.val (cochainHomLinearEquivDGCycles R _ _ a).val (add_zero 0) := by
  rw [val_eq_ofHom_fst_of_δ_two_mappingCoconeTriangle_eq he₁,
    val_eq_ofHom_fst_of_δ_two_mappingCoconeTriangle_eq he₂]
  simp only [cochainHomLinearEquivDGCycles_apply_coe, dgComp_degree_zero_right]
  rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, mappingCocone.map_fst]

omit [HasZeroObject C] in
/-- The filling cochains of the cocone triangles commute with the map of mapping cocones induced by
a commuting square. -/
theorem dgComp_mappingCocone_map_coh {γ₁ : DGHom R (-1) (mappingCocone f₁) Y₁}
    {γ₂ : DGHom R (-1) (mappingCocone f₂) Y₂}
    (hγ₁ : (mappingCoconeTriangle R f₁).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ₁)
    (hγ₂ : (mappingCoconeTriangle R f₂).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ₂) :
    dgComp R (cochainHomLinearEquivDGCycles R _ _ (mappingCocone.map f₁ f₂ a b comm)).val γ₂
        (zero_add (-1)) =
      dgComp R γ₁ (cochainHomLinearEquivDGCycles R _ _ b).val (add_zero (-1)) := by
  rw [eq_neg_snd_of_mappingCoconeTriangle_coh_heq hγ₁,
    eq_neg_snd_of_mappingCoconeTriangle_coh_heq hγ₂]
  simp only [cochainHomLinearEquivDGCycles_apply_coe, dgComp_degree_zero_right,
    dgComp_degree_zero_left, Cochain.comp_neg, Cochain.neg_comp, mappingCocone.ofHom_map_comp_snd]

end Naturality

end TauCeti.dgNerve
