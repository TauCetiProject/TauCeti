/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.ConeSquare.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
public import TauCeti.AlgebraicTopology.DGNerve.Zero

/-!
# Special cases of mapping cones and cocones in the dg nerve

For a linear preadditive category, the cone and cocone of an identity are zero vertices of
the dg nerve of cochain complexes when the identity has a homotopy cofibre. More generally,
a contraction of the cone gives `isZeroVertex_mappingCocone_of_homotopy`.
For a map with zero source or zero target, the corresponding edge equivalence identifies
the cone with the target complex or with the shift of the source complex, respectively.
The zero-source case assumes a homotopy cofibre and the zero-target case assumes binary
biproducts.
Suppose the linear preadditive category has a zero object and the map has a homotopy
cofibre. The two (0,1) corners are zero vertices (`isZeroVertex_vertex_mappingConeSquare`
and `isZeroVertex_vertex_mappingCoconeSquare`). An identity gives a cofibre square
(`isCofiberSquare_mappingConeSquare_id`) and a fibre square
(`isFiberSquare_mappingCoconeSquare_id`). A contractible source gives a cofibre square
(`isCofiberSquare_mappingConeSquare_of_homotopy_id_zero`), in particular for a zero source
(`isCofiberSquare_mappingConeSquare_of_isZero`).

With a zero object and binary biproducts, a contraction of the cone gives both squares
(`isCofiberSquare_mappingConeSquare_of_cone_contraction` and
`isFiberSquare_mappingCoconeSquare_of_cone_contraction`). This applies to homotopy equivalences
by `isCofiberSquare_mappingConeSquare_of_isIso_quotient_map` and
`isFiberSquare_mappingCoconeSquare_of_isIso_quotient_map`.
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
/-- The mapping cocone of a map with a contractible cone is a zero vertex of the dg nerve. -/
theorem isZeroVertex_mappingCocone_of_homotopy {X Y : CochainComplex C ℤ}
    (f : X ⟶ Y) [HasHomotopyCofiber f] (h : Homotopy (𝟙 (mappingCone f)) 0) :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm (mappingCocone f)) :=
  -- The shifted homotopy is typed on the shifted cone `(mappingCone f)⟦-1⟧`, which is
  -- `mappingCocone f` only up to unfolding.
  isZeroVertex_cochainComplex_of_homotopy_id_zero R
    (((Homotopy.ofEq (CategoryTheory.Functor.map_id _ _).symm).trans
      (Homotopy.shift (K := mappingCone f) (L := mappingCone f)
        h (-1))).trans
        (Homotopy.ofEq (Functor.map_zero _ _ _)))

variable (R) in
/-- The mapping cocone of an identity is a zero vertex of the dg nerve of complexes. -/
theorem isZeroVertex_mappingCocone_id (K : CochainComplex C ℤ) [HasHomotopyCofiber (𝟙 K)] :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm (mappingCocone (𝟙 K))) :=
  isZeroVertex_mappingCocone_of_homotopy R (𝟙 K)
    (homotopyCofiber.homotopyToZeroOfId K fun j ↦ ⟨j - 1, by simp⟩)

/-- If `K` is zero, the inclusion from `L` to `mappingCone g` induces an equivalence
in the dg nerve. -/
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

/-- The zero corner of the cone square is a zero vertex. -/
lemma isZeroVertex_vertex_mappingConeSquare :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      (square.vertex (mappingConeSquare R f) 0 1) := by
  rw [vertex_mappingConeSquare_zero_one]
  exact isZeroVertex_cochainComplex_of_isZero R (isZero_zero _)

/-- The zero corner of the cocone square is a zero vertex. -/
lemma isZeroVertex_vertex_mappingCoconeSquare :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      (square.vertex (mappingCoconeSquare R f) 0 1) := by
  rw [vertex_mappingCoconeSquare_zero_one]
  exact isZeroVertex_cochainComplex_of_isZero R (isZero_zero _)

/-- A contraction and an equivalence on the bottom edge give the cofibre square. -/
private theorem isCofiberSquare_mappingConeSquare_of_edge_equivalence
    (hb : (square.edgeFst (mappingConeSquare R f) 0).IsEquivalence)
    (h : Homotopy (𝟙 (mappingCone f)) 0) :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R f) 0) (mappingConeSquare R f) := by
  have hz := isZeroVertex_vertex_mappingConeSquare R f
  refine ⟨rfl, hz, ?_⟩
  apply (square.isPushoutSquare_iff_isEquivalence_edgeFst hb).2
  refine hz.isInitialVertex.isEquivalence ?_ (square.edgeFst (mappingConeSquare R f) 1)
  rw [vertex_mappingConeSquare_one_one]
  exact (isZeroVertex_cochainComplex_of_homotopy_id_zero R h).isInitialVertex

/-- A contraction and an equivalence on the right edge give the fibre square. -/
private theorem isFiberSquare_mappingCoconeSquare_of_edge_equivalence
    (hr : (square.edgeSnd (mappingCoconeSquare R f) 1).IsEquivalence)
    (h : Homotopy (𝟙 (mappingCone f)) 0) :
    IsFiberSquare (square.edgeSnd (mappingCoconeSquare R f) 1) (mappingCoconeSquare R f) := by
  have hz := isZeroVertex_vertex_mappingCoconeSquare R f
  refine ⟨rfl, hz, ?_⟩
  apply (square.isPullbackSquare_flip_iff _).1
  apply (square.isPullbackSquare_iff_isEquivalence_edgeFst
    ((Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge _ 1)).2 hr)).2
  apply (Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge _ 0)).2
  refine IsInitialVertex.isEquivalence ?_ hz.isInitialVertex
    (square.edgeSnd (mappingCoconeSquare R f) 0)
  rw [vertex_mappingCoconeSquare_zero_zero]
  exact (isZeroVertex_mappingCocone_of_homotopy R f h).isInitialVertex

/-- The cone square of a map with contractible source is a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_of_homotopy_id_zero (hX : Homotopy (𝟙 X) 0) :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R f) 0) (mappingConeSquare R f) := by
  have hz := isZeroVertex_vertex_mappingConeSquare R f
  refine ⟨rfl, hz, ?_⟩
  apply (square.isPushoutSquare_flip_iff _).1
  have hl : (square.edgeSnd (mappingConeSquare R f) 0).IsEquivalence := by
    refine IsInitialVertex.isEquivalence ?_ hz.isInitialVertex
      (square.edgeSnd (mappingConeSquare R f) 0)
    rw [vertex_mappingConeSquare_zero_zero]
    exact (isZeroVertex_cochainComplex_of_homotopy_id_zero R hX).isInitialVertex
  apply (square.isPushoutSquare_iff_isEquivalence_edgeFst
    ((Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge _ 0)).2 hl)).2
  apply (Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge _ 1)).2
  have hc : ∀ j, ∃ i, (ComplexShape.up ℤ).Rel i j := fun j ↦ ⟨j - 1, by simp⟩
  let e : HomotopyEquiv (homotopyCofiber f) Y := homotopyCofiber.homotopyEquivOfContraction f hX hc
  have hi := (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences e.inv).2
    e.homotopyEquivalences_inv
  have hinv : e.inv = homotopyCofiber.inr f :=
    homotopyCofiber.homotopyEquivOfContraction_inv f hX hc
  rw [hinv] at hi
  -- The mapping cone and its inclusion are defined by the homotopy cofibre and its inclusion.
  exact (isEquivalence_edgeSnd_mappingConeSquare_one_iff R f).2 hi

/-- The cone square of an identity is a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_id (K : CochainComplex C ℤ)
    [HasHomotopyCofiber (𝟙 K)] :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R (𝟙 K)) 0)
      (mappingConeSquare R (𝟙 K)) := by
  exact isCofiberSquare_mappingConeSquare_of_edge_equivalence R (𝟙 K)
    ((isEquivalence_edgeFst_mappingConeSquare_zero_iff R (𝟙 K)).2
      (by rw [CategoryTheory.Functor.map_id]; infer_instance))
    (homotopyCofiber.homotopyToZeroOfId K fun j ↦ ⟨j - 1, by simp⟩)

/-- The cocone square of an identity is a fibre square. -/
theorem isFiberSquare_mappingCoconeSquare_id (K : CochainComplex C ℤ)
    [HasHomotopyCofiber (𝟙 K)] :
    IsFiberSquare (square.edgeSnd (mappingCoconeSquare R (𝟙 K)) 1)
      (mappingCoconeSquare R (𝟙 K)) := by
  exact isFiberSquare_mappingCoconeSquare_of_edge_equivalence R (𝟙 K)
    ((isEquivalence_edgeSnd_mappingCoconeSquare_one_iff R (𝟙 K)).2
      (by rw [CategoryTheory.Functor.map_id]; infer_instance))
    (homotopyCofiber.homotopyToZeroOfId K fun j ↦ ⟨j - 1, by simp⟩)

/-- The cone square of a map with zero source is a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_of_isZero (hX : IsZero X) :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R f) 0) (mappingConeSquare R f) :=
  isCofiberSquare_mappingConeSquare_of_homotopy_id_zero R f
    (Homotopy.ofEq (hX.eq_of_src _ _))

section

variable [HasBinaryBiproducts C]

/-- A contraction makes the third object of the distinguished cone triangle zero. -/
private lemma isIso_quotient_map_of_cone_contraction
    (h : Homotopy (𝟙 (mappingCone f)) 0) :
    IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map f) :=
  (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    (_root_.HomotopyCategory.mappingCone_triangleh_distinguished f)).1
      ((_root_.HomotopyCategory.isZero_quotient_obj_iff (mappingCone f)).2 ⟨h⟩)

/-- A contraction of the mapping cone gives a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_of_cone_contraction
    (h : Homotopy (𝟙 (mappingCone f)) 0) :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R f) 0) (mappingConeSquare R f) :=
  isCofiberSquare_mappingConeSquare_of_edge_equivalence R f
    ((isEquivalence_edgeFst_mappingConeSquare_zero_iff R f).2
      (isIso_quotient_map_of_cone_contraction f h)) h

/-- A contraction of the mapping cone gives a fibre square. -/
theorem isFiberSquare_mappingCoconeSquare_of_cone_contraction
    (h : Homotopy (𝟙 (mappingCone f)) 0) :
    IsFiberSquare (square.edgeSnd (mappingCoconeSquare R f) 1) (mappingCoconeSquare R f) :=
  isFiberSquare_mappingCoconeSquare_of_edge_equivalence R f
    ((isEquivalence_edgeSnd_mappingCoconeSquare_one_iff R f).2
      (isIso_quotient_map_of_cone_contraction f h)) h

variable {A B : CochainComplex C ℤ} (g : A ⟶ B)

/-- The cone square of a homotopy equivalence is a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_of_isIso_quotient_map
    [IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map g)] :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R g) 0) (mappingConeSquare R g) := by
  obtain ⟨h⟩ := mappingCone.nonempty_homotopy_id_zero_of_isIso_quotient_map g
  exact isCofiberSquare_mappingConeSquare_of_cone_contraction R g h

/-- The cocone square of a homotopy equivalence is a fibre square. -/
theorem isFiberSquare_mappingCoconeSquare_of_isIso_quotient_map
    [IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map g)] :
    IsFiberSquare (square.edgeSnd (mappingCoconeSquare R g) 1) (mappingCoconeSquare R g) := by
  obtain ⟨h⟩ := mappingCone.nonempty_homotopy_id_zero_of_isIso_quotient_map g
  exact isFiberSquare_mappingCoconeSquare_of_cone_contraction R g h

end

end TauCeti.dgNerve
