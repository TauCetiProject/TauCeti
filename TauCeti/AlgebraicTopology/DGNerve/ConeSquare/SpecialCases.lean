/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import TauCeti.AlgebraicTopology.DGNerve.ConeSquare.Basic
public import TauCeti.AlgebraicTopology.DGNerve.Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
public import TauCeti.AlgebraicTopology.DGNerve.Zero
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic

/-!
# Special cases of mapping cones and cocones in the dg nerve

The cone and cocone of an identity are zero vertices of the dg nerve of cochain complexes.
For a map with zero source or zero target, the corresponding edge equivalence identifies
the cone with the target complex or with the shift of the source complex, respectively.
Suppose the linear preadditive category has a zero object and the map has a homotopy
cofibre. The two (0,1) corners are zero vertices (`isZeroVertex_vertex_mappingConeSquare`
and `isZeroVertex_vertex_mappingCoconeSquare`). An identity gives a cofibre square
(`isCofiberSquare_mappingConeSquare_id`) and a fibre square
(`isFiberSquare_mappingCoconeSquare_id`). A zero source also gives a cofibre square
(`isCofiberSquare_mappingConeSquare_of_isZero`).

With binary biproducts these results extend to homotopy equivalences
(`isCofiberSquare_mappingConeSquare_of_isIso`, `isFiberSquare_mappingCoconeSquare_of_isIso`)
and contractible sources (`isCofiberSquare_mappingConeSquare_of_contractible`).
The side and vertex lemmas compute both squares for arbitrary maps.
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits CochainComplex HomologicalComplex

namespace TauCeti.dgNerve

variable {R : Type v} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

variable (R) in
/-- The mapping cone of an identity is a zero vertex of the dg nerve of complexes. -/
theorem isZeroVertex_mappingCone_id (K : CochainComplex C ℤ) [HasHomotopyCofiber (𝟙 K)] :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm (mappingCone (𝟙 K))) :=
  isZeroVertex_cochainComplex_of_homotopy_id_zero R
    (homotopyCofiber.homotopyToZeroOfId K fun j ↦ ⟨j - 1, by simp⟩)

variable (R) in
/-- The mapping cocone of an identity is a zero vertex of the dg nerve of complexes. -/
theorem isZeroVertex_mappingCocone_id (K : CochainComplex C ℤ) [HasHomotopyCofiber (𝟙 K)] :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm (mappingCocone (𝟙 K))) :=
  -- The shifted homotopy is typed on the shifted cone `(mappingCone (𝟙 K))⟦-1⟧`, which is
  -- `mappingCocone (𝟙 K)` only up to unfolding.
  isZeroVertex_cochainComplex_of_homotopy_id_zero R
    (((Homotopy.ofEq (CategoryTheory.Functor.map_id _ _).symm).trans
      (Homotopy.shift (K := mappingCone (𝟙 K)) (L := mappingCone (𝟙 K))
        (homotopyCofiber.homotopyToZeroOfId K fun j ↦ ⟨j - 1, by simp⟩) (-1))).trans
        (Homotopy.ofEq (Functor.map_zero _ _ _)))

/-- If `K` is zero, the edge from `L` to the mapping cone of `g : K ⟶ L` in the cone triangle is an
equivalence. -/
theorem isEquivalence_edgeMk_inr_of_isZero {K L : CochainComplex C ℤ} (hK : IsZero K) (g : K ⟶ L)
    [HasHomotopyCofiber g] :
    (edgeMk R (CochainComplex C ℤ)
      (cochainHomLinearEquivDGCycles R _ _ (mappingCone.inr g))).IsEquivalence := by
  have := mappingCone.isIso_inr_of_isZero g hK
  rw [isEquivalence_edgeMk_cochainComplex_iff]
  infer_instance

section

variable [HasBinaryBiproducts C]

/-- If `L` is zero, the third morphism of the mapping cone triangle of `g : K ⟶ L` is an equivalence
from the mapping cone to the cochain shift `K⟦1⟧`. -/
theorem isEquivalence_edgeMk_triangle_mor₃_of_isZero {K L : CochainComplex C ℤ} (hL : IsZero L)
    (g : K ⟶ L) :
    (edgeMk R (CochainComplex C ℤ) (cochainHomLinearEquivDGCycles R _ _
      (mappingCone.triangle g).mor₃)).IsEquivalence := by
  have := mappingCone.isIso_triangle_mor₃_of_isZero g hL
  rw [isEquivalence_edgeMk_cochainComplex_iff]
  infer_instance

end

open SSet Simplicial MonoidalCategory
open scoped ZeroObject

variable (R)

variable [HasZeroObject C] {X Y : CochainComplex C ℤ}
  (f : X ⟶ Y) [HasHomotopyCofiber f]

/-- The bottom edge of the cone square as a simplex of the dg nerve. -/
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

/-- The top edge of the cone square as a simplex of the dg nerve. -/
@[simp]
lemma edgeFst_mappingConeSquare_one_edge :
    (square.edgeFst (mappingConeSquare R f) 1).edge =
      DGNerve.Simplex.edge (0 : dgCycles R (0 : CochainComplex C ℤ) (mappingCone f)) := by
  rw [square.edgeFst_one_edge_eq_δ, ι_zero_mappingConeSquare,
    Equiv.apply_symm_apply, δ_zero_zeroTriangle]

/-- The zero corner of the cone square is a zero vertex. -/
lemma isZeroVertex_vertex_mappingConeSquare :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      (square.vertex (mappingConeSquare R f) 0 1) := by
  rw [vertex_mappingConeSquare_zero_one]
  exact isZeroVertex_cochainComplex_of_isZero R (isZero_zero _)

/-- The bottom edge of the cocone square as a simplex of the dg nerve. -/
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

/-- The top edge of the cocone square as a simplex of the dg nerve. -/
@[simp]
lemma edgeFst_mappingCoconeSquare_one_edge :
    (square.edgeFst (mappingCoconeSquare R f) 1).edge =
      DGNerve.Simplex.edge (0 : dgCycles R (0 : CochainComplex C ℤ) Y) := by
  rw [square.edgeFst_one_edge_eq_δ, ι_zero_mappingCoconeSquare,
    Equiv.apply_symm_apply, δ_zero_zeroTriangle]

/-- The zero corner of the cocone square is a zero vertex. -/
lemma isZeroVertex_vertex_mappingCoconeSquare :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      (square.vertex (mappingCoconeSquare R f) 0 1) := by
  rw [vertex_mappingCoconeSquare_zero_one]
  exact isZeroVertex_cochainComplex_of_isZero R (isZero_zero _)

/-- A homotopy equivalence with a specified contraction of its cone gives a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_of_isIso_of_homotopy
    [hf : IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map f)]
    (h : Homotopy (𝟙 (mappingCone f)) 0) :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R f) 0) (mappingConeSquare R f) := by
  have hz := isZeroVertex_vertex_mappingConeSquare R f
  refine ⟨rfl, hz, ?_⟩
  have hb : (square.edgeFst (mappingConeSquare R f) 0).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq ((edgeFst_mappingConeSquare_zero_edge R f).trans
      (edgeMk_edge R (CochainComplex C ℤ) _).symm)).2
      ((isEquivalence_edgeMk_cochainComplex_iff f).2 hf)
  apply (square.isPushoutSquare_iff_isEquivalence_edgeFst hb).2
  refine hz.isEquivalence ?_ (square.edgeFst (mappingConeSquare R f) 1)
  rw [vertex_mappingConeSquare_one_one]
  exact isZeroVertex_cochainComplex_of_homotopy_id_zero R h

/-- A homotopy equivalence with a specified contraction of its cone gives a fibre square. -/
theorem isFiberSquare_mappingCoconeSquare_of_isIso_of_homotopy
    [hf : IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map f)]
    (h : Homotopy (𝟙 (mappingCone f)) 0) :
    IsFiberSquare (square.edgeSnd (mappingCoconeSquare R f) 1) (mappingCoconeSquare R f) := by
  have hz := isZeroVertex_vertex_mappingCoconeSquare R f
  refine ⟨rfl, hz, ?_⟩
  apply (square.isPullbackSquare_flip_iff _).1
  have hr : (square.edgeSnd (mappingCoconeSquare R f) 1).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq ((edgeSnd_mappingCoconeSquare_one_edge R f).trans
      (edgeMk_edge R (CochainComplex C ℤ) _).symm)).2
      ((isEquivalence_edgeMk_cochainComplex_iff f).2 hf)
  apply (square.isPullbackSquare_iff_isEquivalence_edgeFst
    ((Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge _ 1)).2 hr)).2
  apply (Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge _ 0)).2
  refine IsZeroVertex.isEquivalence ?_ hz (square.edgeSnd (mappingCoconeSquare R f) 0)
  rw [vertex_mappingCoconeSquare_zero_zero]
  -- The mapping cocone is the shift of the cone by -1.
  exact isZeroVertex_cochainComplex_of_homotopy_id_zero R
    (((Homotopy.ofEq (CategoryTheory.Functor.map_id _ _).symm).trans
      (Homotopy.shift (K := mappingCone f) (L := mappingCone f) h (-1))).trans
        (Homotopy.ofEq (Functor.map_zero _ _ _)))

/-- A contractible source and a homotopy equivalence into the cone give a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_of_contractible_of_isIso_inr
    (hX : Homotopy (𝟙 X) 0)
    [hi : IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map (mappingCone.inr f))] :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R f) 0) (mappingConeSquare R f) := by
  have hz := isZeroVertex_vertex_mappingConeSquare R f
  refine ⟨rfl, hz, ?_⟩
  apply (square.isPushoutSquare_flip_iff _).1
  have hl : (square.edgeSnd (mappingConeSquare R f) 0).IsEquivalence := by
    refine IsZeroVertex.isEquivalence ?_ hz (square.edgeSnd (mappingConeSquare R f) 0)
    rw [vertex_mappingConeSquare_zero_zero]
    exact isZeroVertex_cochainComplex_of_homotopy_id_zero R hX
  apply (square.isPushoutSquare_iff_isEquivalence_edgeFst
    ((Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge _ 0)).2 hl)).2
  apply (Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge _ 1)).2
  exact (Edge.isEquivalence_iff_of_edge_eq ((edgeSnd_mappingConeSquare_one_edge R f).trans
    (edgeMk_edge R (CochainComplex C ℤ) _).symm)).2
      ((isEquivalence_edgeMk_cochainComplex_iff (mappingCone.inr f)).2 hi)

/-- The cone square of an identity is a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_id (K : CochainComplex C ℤ)
    [HasHomotopyCofiber (𝟙 K)] :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R (𝟙 K)) 0)
      (mappingConeSquare R (𝟙 K)) := by
  exact isCofiberSquare_mappingConeSquare_of_isIso_of_homotopy R (𝟙 K)
    (homotopyCofiber.homotopyToZeroOfId K fun j ↦ ⟨j - 1, by simp⟩)

/-- The cocone square of an identity is a fibre square. -/
theorem isFiberSquare_mappingCoconeSquare_id (K : CochainComplex C ℤ)
    [HasHomotopyCofiber (𝟙 K)] :
    IsFiberSquare (square.edgeSnd (mappingCoconeSquare R (𝟙 K)) 1)
      (mappingCoconeSquare R (𝟙 K)) := by
  exact isFiberSquare_mappingCoconeSquare_of_isIso_of_homotopy R (𝟙 K)
    (homotopyCofiber.homotopyToZeroOfId K fun j ↦ ⟨j - 1, by simp⟩)

/-- The cone square of a map with zero source is a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_of_isZero (hX : IsZero X) :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R f) 0) (mappingConeSquare R f) := by
  have := mappingCone.isIso_inr_of_isZero f hX
  exact isCofiberSquare_mappingConeSquare_of_contractible_of_isIso_inr R f
    (Homotopy.ofEq (hX.eq_of_src _ _))

section

variable [HasBinaryBiproducts C] {A B : CochainComplex C ℤ} (g : A ⟶ B)

omit [Linear R C] in
/-- A homotopy equivalence has contractible cone, by the distinguished cone triangle. -/
lemma nonempty_homotopy_id_zero_mappingCone_of_isIso
    [hg : IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map g)] :
    Nonempty (Homotopy (𝟙 (mappingCone g)) 0) :=
  -- The triangle in the quotient has first map the class of g and third object its cone.
  (_root_.HomotopyCategory.isZero_quotient_obj_iff _).1
    ((mappingCone.triangleh g).isZero₃_of_isIso₁
      (_root_.HomotopyCategory.mappingCone_triangleh_distinguished g) hg)

/-- The cone square of a homotopy equivalence is a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_of_isIso
    [IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map g)] :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R g) 0) (mappingConeSquare R g) := by
  obtain ⟨h⟩ := nonempty_homotopy_id_zero_mappingCone_of_isIso g
  exact isCofiberSquare_mappingConeSquare_of_isIso_of_homotopy R g h

/-- The cocone square of a homotopy equivalence is a fibre square. -/
theorem isFiberSquare_mappingCoconeSquare_of_isIso
    [IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map g)] :
    IsFiberSquare (square.edgeSnd (mappingCoconeSquare R g) 1) (mappingCoconeSquare R g) := by
  obtain ⟨h⟩ := nonempty_homotopy_id_zero_mappingCone_of_isIso g
  exact isFiberSquare_mappingCoconeSquare_of_isIso_of_homotopy R g h

/-- The cone square of a map with contractible source is a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_of_contractible (hA : Homotopy (𝟙 A) 0) :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R g) 0) (mappingConeSquare R g) := by
  -- The second map of the distinguished cone triangle is the class of the inclusion.
  have : IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map (mappingCone.inr g)) :=
    ((mappingCone.triangleh g).isZero₁_iff_isIso₂
      (_root_.HomotopyCategory.mappingCone_triangleh_distinguished g)).1
        ((_root_.HomotopyCategory.isZero_quotient_obj_iff A).2 ⟨hA⟩)
  exact isCofiberSquare_mappingConeSquare_of_contractible_of_isIso_inr R g hA

end

end TauCeti.dgNerve
