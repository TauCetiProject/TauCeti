/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
For a category with a zero object, the cone and cocone squares of an identity are
cofibre and fibre squares respectively. The cone square of a map with zero source
is also a cofibre square. In each case we use the test for opposite equivalences.
For a linear preadditive category with a zero object and the indicated homotopy cofibre,
`isZeroVertex_vertex_mappingConeSquare` and `isZeroVertex_vertex_mappingCoconeSquare`
identify the zero corners. For the identity, `isCofiberSquare_mappingConeSquare_id`
and `isFiberSquare_mappingCoconeSquare_id` give the universal properties.
For a zero source, `isCofiberSquare_mappingConeSquare_of_isZero` gives the cofibre property.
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

/-- The zero corner of the cone square is a zero vertex. -/
lemma isZeroVertex_vertex_mappingConeSquare :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      (square.vertex (mappingConeSquare R f) 0 1) := by
  let e := edgeMk R (CochainComplex C ℤ) (0 : dgCycles R X (0 : CochainComplex C ℤ))
  have h : (square.edgeSnd (mappingConeSquare R f) 0).edge = e.edge := by
    rw [square.edgeSnd_edge, ← comp_const (stdSimplex.σ 0), stdSimplex.const_const_eq_δ_rev]
    -- Fin.rev exchanges the two vertices of Δ[1] by definition.
    rw [show (Fin.rev 0 : Fin 2) = 1 from rfl, mappingConeSquare_left,
        edgeMk_edge]
    exact Equiv.apply_symm_apply _ _
  rw [← (square.edgeSnd (mappingConeSquare R f) 0).tgt_eq, h, e.tgt_eq]
  exact isZeroVertex_cochainComplex_of_isZero R (isZero_zero _)

/-- The zero corner of the cocone square is a zero vertex. -/
lemma isZeroVertex_vertex_mappingCoconeSquare :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      (square.vertex (mappingCoconeSquare R f) 0 1) := by
  let e := edgeMk R (CochainComplex C ℤ)
    (0 : dgCycles R (mappingCocone f) (0 : CochainComplex C ℤ))
  have h : (square.edgeSnd (mappingCoconeSquare R f) 0).edge = e.edge := by
    rw [square.edgeSnd_edge, ← comp_const (stdSimplex.σ 0), stdSimplex.const_const_eq_δ_rev]
    -- Fin.rev exchanges the two vertices of Δ[1] by definition.
    rw [show (Fin.rev 0 : Fin 2) = 1 from rfl, mappingCoconeSquare_left,
        edgeMk_edge]
    exact Equiv.apply_symm_apply _ _
  rw [← (square.edgeSnd (mappingCoconeSquare R f) 0).tgt_eq, h, e.tgt_eq]
  exact isZeroVertex_cochainComplex_of_isZero R (isZero_zero _)

/-- The cone square of an identity is a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_id (K : CochainComplex C ℤ)
    [HasHomotopyCofiber (𝟙 K)] :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R (𝟙 K)) 0)
      (mappingConeSquare R (𝟙 K)) := by
  refine ⟨rfl, isZeroVertex_vertex_mappingConeSquare R _, ?_⟩
  have hb : (square.edgeFst (mappingConeSquare R (𝟙 K)) 0).IsEquivalence := by
    apply (Edge.isEquivalence_iff_of_edge_eq (e' := edgeMk R (CochainComplex C ℤ)
      (cochainHomLinearEquivDGCycles R _ _ (𝟙 K))) ?_).2
    · exact isEquivalence_edgeMk_id R K
    · rw [square.edgeFst_edge, ← comp_const (stdSimplex.σ 0), stdSimplex.const_const_eq_δ_rev]
      -- Fin.rev exchanges the two vertices of Δ[1] by definition.
      rw [show (Fin.rev 0 : Fin 2) = 1 from rfl, mappingConeSquare_bottom,
        edgeMk_edge]
      exact Equiv.apply_symm_apply _ _
  apply (square.isPushoutSquare_iff_isEquivalence_edgeFst hb).2
  let e := edgeMk R (CochainComplex C ℤ)
    (0 : dgCycles R (0 : CochainComplex C ℤ) (mappingCone (𝟙 K)))
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := e) ?_).2
  · exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).2
      ((isZeroVertex_cochainComplex_of_isZero R (isZero_zero _)).isZero_mk.isIso
        (isZeroVertex_mappingCone_id R K).isZero_mk _)
  · rw [square.edgeFst_edge, ← comp_const (stdSimplex.σ 0), stdSimplex.const_const_eq_δ_rev]
    -- Fin.rev exchanges the two vertices of Δ[1] by definition.
    rw [show (Fin.rev 1 : Fin 2) = 0 from rfl, mappingConeSquare_top,
        edgeMk_edge]
    exact Equiv.apply_symm_apply _ _

/-- The cocone square of an identity is a fibre square. -/
theorem isFiberSquare_mappingCoconeSquare_id (K : CochainComplex C ℤ)
    [HasHomotopyCofiber (𝟙 K)] :
    IsFiberSquare (square.edgeSnd (mappingCoconeSquare R (𝟙 K)) 1)
      (mappingCoconeSquare R (𝟙 K)) := by
  refine ⟨rfl, isZeroVertex_vertex_mappingCoconeSquare R _, ?_⟩
  apply (square.isPullbackSquare_flip_iff _).1
  have hr : (square.edgeSnd (mappingCoconeSquare R (𝟙 K)) 1).IsEquivalence := by
    apply (Edge.isEquivalence_iff_of_edge_eq (e' := edgeMk R (CochainComplex C ℤ)
      (cochainHomLinearEquivDGCycles R _ _ (𝟙 K))) ?_).2
    · exact isEquivalence_edgeMk_id R K
    · rw [square.edgeSnd_edge, ← comp_const (stdSimplex.σ 0), stdSimplex.const_const_eq_δ_rev]
      -- Fin.rev exchanges the two vertices of Δ[1] by definition.
      rw [show (Fin.rev 1 : Fin 2) = 0 from rfl, mappingCoconeSquare_right,
        edgeMk_edge]
      exact Equiv.apply_symm_apply _ _
  apply (square.isPullbackSquare_iff_isEquivalence_edgeFst
    ((Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge _ 1)).2 hr)).2
  let e := edgeMk R (CochainComplex C ℤ)
    (0 : dgCycles R (mappingCocone (𝟙 K)) (0 : CochainComplex C ℤ))
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := e) ?_).2
  · exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).2
      ((isZeroVertex_mappingCocone_id R K).isZero_mk.isIso
        (isZeroVertex_cochainComplex_of_isZero R (isZero_zero _)).isZero_mk _)
  · rw [square.edgeFst_flip_edge, square.edgeSnd_edge, ← comp_const (stdSimplex.σ 0),
      stdSimplex.const_const_eq_δ_rev]
    -- Fin.rev exchanges the two vertices of Δ[1] by definition.
    rw [show (Fin.rev 0 : Fin 2) = 1 from rfl, mappingCoconeSquare_left,
        edgeMk_edge]
    exact Equiv.apply_symm_apply _ _

/-- The cone square of a map with zero source is a cofibre square. -/
theorem isCofiberSquare_mappingConeSquare_of_isZero (hX : IsZero X) :
    IsCofiberSquare (square.edgeFst (mappingConeSquare R f) 0) (mappingConeSquare R f) := by
  refine ⟨rfl, isZeroVertex_vertex_mappingConeSquare R _, ?_⟩
  apply (square.isPushoutSquare_flip_iff _).1
  have hl : (square.edgeSnd (mappingConeSquare R f) 0).IsEquivalence := by
    let e := edgeMk R (CochainComplex C ℤ) (0 : dgCycles R X (0 : CochainComplex C ℤ))
    apply (Edge.isEquivalence_iff_of_edge_eq (e' := e) ?_).2
    · exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).2
        ((isZeroVertex_cochainComplex_of_isZero R hX).isZero_mk.isIso
          (isZeroVertex_cochainComplex_of_isZero R (isZero_zero _)).isZero_mk _)
    · rw [square.edgeSnd_edge, ← comp_const (stdSimplex.σ 0), stdSimplex.const_const_eq_δ_rev]
      -- Fin.rev exchanges the two vertices of Δ[1] by definition.
      rw [show (Fin.rev 0 : Fin 2) = 1 from rfl, mappingConeSquare_left,
        edgeMk_edge]
      exact Equiv.apply_symm_apply _ _
  apply (square.isPushoutSquare_iff_isEquivalence_edgeFst
    ((Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge _ 0)).2 hl)).2
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := edgeMk R (CochainComplex C ℤ)
    (cochainHomLinearEquivDGCycles R _ _ (mappingCone.inr f))) ?_).2
  · exact isEquivalence_edgeMk_inr_of_isZero hX f
  · rw [square.edgeFst_flip_edge, square.edgeSnd_edge, ← comp_const (stdSimplex.σ 0),
      stdSimplex.const_const_eq_δ_rev]
    -- Fin.rev exchanges the two vertices of Δ[1] by definition.
    rw [show (Fin.rev 1 : Fin 2) = 0 from rfl, mappingConeSquare_right,
        edgeMk_edge]
    exact Equiv.apply_symm_apply _ _

end TauCeti.dgNerve
