/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Injective

import Mathlib.Data.Fin.Tuple.Sort

/-!
# The realization homeomorphism for barycentric subdivision

The canonical map from the realization of the barycentric subdivision of a simplicial complex to
the realization of the original complex is a homeomorphism. The forward map sends a face-vertex to
the barycenter of that face and extends affinely over subdivision simplices.

Continuity of the inverse is proved simplex by simplex, using the weak topology on realizations.
Each original simplex is covered by the finitely many closed chambers obtained by ordering its
barycentric coordinates. On one chamber the inverse has a fixed affine formula: cardinality-scaled
consecutive coordinate differences are the coefficients of the nested initial faces in that order.
These formulas are continuous and agree on chamber intersections because the forward map is
injective. Sorting the coordinates only establishes that the chambers cover the simplex; the
chosen order need not vary continuously with the point.

The construction follows Rourke--Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2,
"Derived Subdivisions".

## Main definitions

* `AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph`: the canonical
  homeomorphism from the realization of the barycentric subdivision to the original realization.
* `AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph`: the same
  homeomorphism on the barycentric subdivision with its vertices ordered by a linear extension of
  inclusion (`AbstractSimplicialComplex.orderedBarycentricSubdivision`). It sends the vertex
  standing for a face to the barycenter of that face and is affine on each simplex
  (`AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph_apply`).
* `AbstractSimplicialComplex.orderedBarycentricSubdivisionRelabel`: the simplicial isomorphism
  from the ordered barycentric subdivision to the barycentric subdivision, sending a vertex to the
  face of `K` it stands for.
-/

public section

noncomputable section

open Finset Set TauCeti TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*}

attribute [local instance] Classical.decEq

private abbrev VertexOrder {K : AbstractSimplicialComplex ι} (σ : Face K) :=
  BarycentricSubdivision.VertexOrder σ

/-- The closed chamber in which the coordinates occur in decreasing order along `e`. -/
private def orderChamber {K : AbstractSimplicialComplex ι} (σ : Face K)
    (e : VertexOrder σ) : Set (StandardSimplex σ.val) :=
  {x | Antitone fun i => x.val (e i).val}

private theorem isClosed_orderChamber {K : AbstractSimplicialComplex ι} (σ : Face K)
    (e : VertexOrder σ) : IsClosed (orderChamber σ e) := by
  -- Expand antitonicity as an intersection of closed coordinate inequalities.
  rw [show orderChamber σ e =
      ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x | x.val (e j).val ≤ x.val (e i).val} by
    ext x
    simp [orderChamber, Antitone]]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  exact isClosed_le
    ((continuous_apply (e j).val).comp continuous_induced_dom)
    ((continuous_apply (e i).val).comp continuous_induced_dom)

/-- Order the vertices of a simplex by decreasing coordinate, breaking ties arbitrarily. -/
private noncomputable def decreasingVertexOrder {K : AbstractSimplicialComplex ι} (σ : Face K)
    (x : StandardSimplex σ.val) : VertexOrder σ :=
  let e : VertexOrder σ := (Fintype.equivFinOfCardEq (by simp)).symm
  (Tuple.sort (fun i => OrderDual.toDual (x.val (e i).val))).trans e

private theorem mem_orderChamber_decreasingVertexOrder {K : AbstractSimplicialComplex ι}
    (σ : Face K) (x : StandardSimplex σ.val) :
    x ∈ orderChamber σ (decreasingVertexOrder σ x) := by
  let e : VertexOrder σ := (Fintype.equivFinOfCardEq (by simp)).symm
  simpa only [orderChamber, Set.mem_ofPred_eq, decreasingVertexOrder, Equiv.trans_apply,
    Monotone, Antitone, Function.comp_apply, OrderDual.toDual_le_toDual, e] using
    Tuple.monotone_sort (fun i => OrderDual.toDual (x.val (e i).val))

private theorem iUnion_orderChamber {K : AbstractSimplicialComplex ι} (σ : Face K) :
    ⋃ e : VertexOrder σ, orderChamber σ e = Set.univ := by
  rw [eq_univ_iff_forall]
  intro x
  exact Set.mem_iUnion.2
    ⟨decreasingVertexOrder σ x, mem_orderChamber_decreasingVertexOrder σ x⟩

/-- Extend the ordered coordinates by zero after the last vertex. -/
private noncomputable def chamberOrderedCoord {K : AbstractSimplicialComplex ι} (σ : Face K)
    (e : VertexOrder σ) (x : orderChamber σ e) (k : ℕ) : ℝ :=
  if h : k < σ.val.card then x.val.val (e ⟨k, h⟩).val else 0

private theorem chamberOrderedCoord_of_lt {K : AbstractSimplicialComplex ι} (σ : Face K)
    (e : VertexOrder σ) (x : orderChamber σ e) {k : ℕ} (hk : k < σ.val.card) :
    chamberOrderedCoord σ e x k = x.val.val (e ⟨k, hk⟩).val := by
  rw [chamberOrderedCoord]
  split
  · congr
  · contradiction

private theorem chamberOrderedCoord_card {K : AbstractSimplicialComplex ι} (σ : Face K)
    (e : VertexOrder σ) (x : orderChamber σ e) :
    chamberOrderedCoord σ e x σ.val.card = 0 := by
  simp [chamberOrderedCoord]

private theorem continuous_chamberOrderedCoord {K : AbstractSimplicialComplex ι} (σ : Face K)
    (e : VertexOrder σ) (k : ℕ) :
    Continuous (fun x : orderChamber σ e => chamberOrderedCoord σ e x k) := by
  unfold chamberOrderedCoord
  split
  · have hcoe : Continuous (fun y : StandardSimplex σ.val => (y.val : ι → ℝ)) :=
      continuous_induced_dom
    exact ((continuous_apply _).comp hcoe).comp continuous_subtypeVal
  · exact continuous_const

private theorem chamberOrderedCoord_succ_le {K : AbstractSimplicialComplex ι} (σ : Face K)
    (e : VertexOrder σ) (x : orderChamber σ e) {k : ℕ} (hk : k < σ.val.card) :
    chamberOrderedCoord σ e x (k + 1) ≤ chamberOrderedCoord σ e x k := by
  rw [chamberOrderedCoord_of_lt σ e x hk]
  by_cases hks : k + 1 < σ.val.card
  · rw [chamberOrderedCoord_of_lt σ e x hks]
    exact x.property (Fin.mk_le_mk.mpr (Nat.le_succ k))
  · rw [chamberOrderedCoord]
    simp only [hks, ↓reduceDIte]
    exact StandardSimplex.nonneg x.val _

private theorem sum_chamberOrderedCoord {K : AbstractSimplicialComplex ι} (σ : Face K)
    (e : VertexOrder σ) (x : orderChamber σ e) :
    ∑ k ∈ Finset.range σ.val.card, chamberOrderedCoord σ e x k = 1 := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    ∑ i : Fin σ.val.card, chamberOrderedCoord σ e x i =
        ∑ i : Fin σ.val.card, x.val.val (e i).val := by
      apply Finset.sum_congr rfl
      intro i _
      exact chamberOrderedCoord_of_lt σ e x i.isLt
    _ = ∑ v : {v // v ∈ σ.val}, x.val.val v.val := by
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ∑ v ∈ σ.val, x.val.val v := Finset.sum_attach _ _
    _ = 1 := by
      rw [← Finsupp.sum_of_support_subset x.val.val (StandardSimplex.support_subset x.val)
        (fun _ r => r) (by simp)]
      exact StandardSimplex.sum_eq_one x.val

/-- The chamber formula, included into the whole subdivision realization. -/
private noncomputable def chamberMap {K : AbstractSimplicialComplex ι} (σ : Face K)
    (e : VertexOrder σ) (x : orderChamber σ e) :
    Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex) :=
  BarycentricSubdivision.orderedSubdivisionPoint σ e (chamberOrderedCoord σ e x)
    (chamberOrderedCoord_succ_le σ e x) (sum_chamberOrderedCoord σ e x)
    (chamberOrderedCoord_card σ e x)

private theorem continuous_chamberMap {K : AbstractSimplicialComplex ι} (σ : Face K)
    (e : VertexOrder σ) : Continuous (chamberMap σ e) := by
  exact BarycentricSubdivision.continuous_orderedSubdivisionPoint σ e
    (fun x k => chamberOrderedCoord σ e x k)
    (fun x _ hk => chamberOrderedCoord_succ_le σ e x hk)
    (sum_chamberOrderedCoord σ e) (chamberOrderedCoord_card σ e)
    (fun k _ => continuous_chamberOrderedCoord σ e k)

private theorem barycentricSubdivisionRealizationMap_chamberMap
    {K : AbstractSimplicialComplex ι} (σ : Face K) (e : VertexOrder σ)
    (x : orderChamber σ e) :
    barycentricSubdivisionRealizationMap K (chamberMap σ e x) = faceInclusion K σ x.val := by
  exact BarycentricSubdivision.barycentricSubdivisionRealizationMap_orderedSubdivisionPoint
    σ e (chamberOrderedCoord σ e x) (chamberOrderedCoord_succ_le σ e x)
    (sum_chamberOrderedCoord σ e x) (chamberOrderedCoord_card σ e x) x.val
    (fun i => chamberOrderedCoord_of_lt σ e x i.isLt)

private theorem continuous_inverse_barycentricSubdivisionRealizationMap
    (K : AbstractSimplicialComplex ι) :
    let e := Equiv.ofBijective (barycentricSubdivisionRealizationMap K)
      (barycentricSubdivisionRealizationMap_bijective K)
    Continuous e.symm := by
  let e := Equiv.ofBijective (barycentricSubdivisionRealizationMap K)
    (barycentricSubdivisionRealizationMap_bijective K)
  apply continuous_iff_faceInclusion.2
  intro σ
  rw [← continuousOn_univ, ← iUnion_orderChamber σ]
  have hpiece : ∀ o : VertexOrder σ,
      ContinuousOn (e.symm ∘ faceInclusion K σ) (orderChamber σ o) := by
    intro o
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (orderChamber σ o).domRestrict (e.symm ∘ faceInclusion K σ) =
        chamberMap σ o := by
      funext x
      exact e.symm_apply_eq.2 (by
        simpa only [e, Equiv.ofBijective_apply] using
          (barycentricSubdivisionRealizationMap_chamberMap σ o x).symm)
    rw [heq]
    exact continuous_chamberMap σ o
  exact (locallyFinite_of_finite (orderChamber σ)).continuousOn_iUnion
    (isClosed_orderChamber σ) hpiece

/-- The canonical homeomorphism from the realization of the barycentric subdivision of `K` to
the realization of `K`. It sends every face-vertex to the barycenter of that face. -/
noncomputable def barycentricSubdivisionRealizationHomeomorph
    (K : AbstractSimplicialComplex ι) :
    Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex) ≃ₜ Realization K where
  toEquiv := Equiv.ofBijective (barycentricSubdivisionRealizationMap K)
    (barycentricSubdivisionRealizationMap_bijective K)
  continuous_toFun := continuous_barycentricSubdivisionRealizationMap K
  continuous_invFun := continuous_inverse_barycentricSubdivisionRealizationMap K

/-- The subdivision realization homeomorphism has the canonical affine map as its forward map. -/
@[simp]
theorem barycentricSubdivisionRealizationHomeomorph_apply
    (K : AbstractSimplicialComplex ι)
    (x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) :
    barycentricSubdivisionRealizationHomeomorph K x =
      barycentricSubdivisionRealizationMap K x :=
  (rfl)

end AbstractSimplicialComplex

/-! ### The barycentric subdivision with ordered vertices -/

namespace AbstractSimplicialComplex

variable {α : Type*} [LinearOrder α] (K : AbstractSimplicialComplex α)

/-- The ordered barycentric subdivision has the same faces as the barycentric subdivision: the
simplicial isomorphism sending a vertex to the face of `K` it stands for. -/
def orderedBarycentricSubdivisionRelabel :
    PreAbstractSimplicialComplex.SimplicialMap
      (orderedBarycentricSubdivision K).toPreAbstractSimplicialComplex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex where
  toFun := ofSubdivisionVertex K
  map_face' s hs := by
    rw [mem_toPreAbstractSimplicialComplex, mem_orderedBarycentricSubdivision_iff] at hs
    refine TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.2
      ⟨hs.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simpa only [subdivisionFace_def] using hs.2 p hp q hq

/-- The relabelling simplicial isomorphism sends a vertex to the face of `K` it stands for. -/
@[simp]
theorem orderedBarycentricSubdivisionRelabel_apply
    (p : LinearExtension (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)) :
    orderedBarycentricSubdivisionRelabel K p = ofSubdivisionVertex K p :=
  (rfl)

/-- The inverse of `orderedBarycentricSubdivisionRelabel`: a face of `K`, as a vertex of the
ordered barycentric subdivision. -/
private def orderedBarycentricSubdivisionRelabelInv :
    PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      (orderedBarycentricSubdivision K).toPreAbstractSimplicialComplex where
  toFun := toLinearExtension
  map_face' s hs := by
    rw [mem_toPreAbstractSimplicialComplex,
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hs
    refine (mem_orderedBarycentricSubdivision_iff K).2 ⟨hs.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
    simpa only [subdivisionFace_toLinearExtension] using hs.2 σ hσ τ hτ

open Classical in
/-- The canonical homeomorphism `|sd K| ≃ₜ |K|`, on the barycentric subdivision with its vertices
ordered by a linear extension of inclusion
(`AbstractSimplicialComplex.orderedBarycentricSubdivision`).
The two subdivisions have the same faces and differ only in the order of their vertices, so their
realizations are identified, and this is followed by
`AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph`, which sends the vertex
standing for a face to the barycenter of that face. -/
def orderedBarycentricSubdivisionRealizationHomeomorph :
    Realization (orderedBarycentricSubdivision K) ≃ₜ Realization K :=
  ((orderedBarycentricSubdivisionRelabel K).realizationHomeomorph
    (orderedBarycentricSubdivisionRelabelInv K)
    (DFunLike.ext _ _ fun p ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact toLinearExtension_ofSubdivisionVertex K p)
    (DFunLike.ext _ _ fun τ ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact ofSubdivisionVertex_toLinearExtension K τ)).trans
    (barycentricSubdivisionRealizationHomeomorph K)

/-- The coordinates of the image of a point `x` of `|sd K|` under the canonical homeomorphism
`|sd K| ≃ₜ |K|`: the combination, with the weights of `x`, of the barycenters of the faces of `K`
carrying positive weight in `x`. -/
theorem orderedBarycentricSubdivisionRealizationHomeomorph_apply
    (x : Realization (orderedBarycentricSubdivision K)) :
    (orderedBarycentricSubdivisionRealizationHomeomorph K x : α →₀ ℝ) =
      ∑ p ∈ x.val.support, x.val p • faceBarycenter K (ofSubdivisionVertex K p) := by
  classical
  simp only [orderedBarycentricSubdivisionRealizationHomeomorph, Homeomorph.trans_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    barycentricSubdivisionLinearMap_eq_linearCombination]
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Function.comp_apply, orderedBarycentricSubdivisionRelabel_apply]

/-- The canonical homeomorphism `|sd K| ≃ₜ |K|` sends the vertex of `sd K` standing for a face of
`K` to the barycenter of that face. -/
@[simp]
theorem orderedBarycentricSubdivisionRealizationHomeomorph_vertex
    (p : LinearExtension (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)) :
    (orderedBarycentricSubdivisionRealizationHomeomorph K
        (vertex (orderedBarycentricSubdivision K) p) : α →₀ ℝ) =
      faceBarycenter K (ofSubdivisionVertex K p) := by
  classical
  simp [orderedBarycentricSubdivisionRealizationHomeomorph_apply, vertex_val]

/-- The inverse of the canonical homeomorphism `|sd K| ≃ₜ |K|` sends the barycenter of a face of
`K` to the vertex of `sd K` standing for that face. -/
theorem orderedBarycentricSubdivisionRealizationHomeomorph_symm_apply_eq_vertex
    {y : Realization K} {σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex}
    (hy : (y : α →₀ ℝ) = faceBarycenter K σ) :
    (orderedBarycentricSubdivisionRealizationHomeomorph K).symm y =
      vertex (orderedBarycentricSubdivision K) (toLinearExtension σ) := by
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext (by simp only [orderedBarycentricSubdivisionRealizationHomeomorph_vertex,
    ofSubdivisionVertex_toLinearExtension, hy])

/-- A vertex `v` of `K` carries positive weight in the image in `|K|` of a point `x` of `|sd K|`
exactly when it lies in one of the faces of `K` carrying positive weight in `x`. -/
theorem mem_support_orderedBarycentricSubdivisionRealizationHomeomorph
    (x : Realization (orderedBarycentricSubdivision K)) {v : α} :
    v ∈ (orderedBarycentricSubdivisionRealizationHomeomorph K x : α →₀ ℝ).support ↔
      ∃ p ∈ x.val.support, v ∈ subdivisionFace K p := by
  classical
  simp only [orderedBarycentricSubdivisionRealizationHomeomorph, Homeomorph.trans_apply,
    barycentricSubdivisionRealizationHomeomorph_apply,
    mem_support_barycentricSubdivisionRealizationMap,
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    Finset.exists_mem_image, orderedBarycentricSubdivisionRelabel_apply, subdivisionFace_def]

end AbstractSimplicialComplex
