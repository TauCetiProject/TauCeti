/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OrderComplex.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Refinement
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Realization
import TauCeti.Topology.PL.Simplicial

/-!
# Common subdivisions for PL maps of order complexes

Let `B` be a finite partial order and `H : |Δ B| → |L|` a map of realizations that is PL in
barycentric coordinates. This file replaces `H` by two maps that are *linear* in barycentric
coordinates. There are a finite partial order `R`, a monotone `r : R →o B` and a bi-PL
homeomorphism `A : |Δ R| ≃ₜ |Δ B|` carrying cells along `r`, such that `A` and `H ∘ A` are the
restrictions of continuous linear maps of the ambient coordinate spaces
(`TauCeti.AbstractSimplicialComplex.IsPLOnCoords.exists_linear_subdivision`). When `H` is a bi-PL
homeomorphism of order complexes carrying cells along `f`, so is `H ∘ A`, along `f ∘ r`
(`TauCeti.AbstractSimplicialComplex.IsPLHomeomorph.exists_linear_subdivision`).

The construction follows the roadmap. `TauCeti.IsPLOn.exists_isSubdivision_eqOn` gives a finite
subdivision `J` of the coordinate complex of `Δ B` on whose simplices `H` is affine;
`Geometry.SimplicialComplex.IsSubdivision.coordinateRealizationHomeomorph` identifies `|J|` with
`|Δ B|`, and `AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph` identifies the
order complex of the face poset of `J` with `|J|`. `R` is that face poset ordered by reverse
inclusion, so a face lies below its own faces; the order complex of `R` is that of the face poset
(`TauCeti.AbstractSimplicialComplex.orderComplexDualRealizationHomeomorph`). The map `r` sends a
face to the least vertex of the carrier of its barycentre. On a closed simplex of `|Δ R|`, `A` maps
into the closed simplex of `J` given by its largest face, on which `H` is affine, so `H ∘ A` is the
linear extension of its values at the vertices.

## Main declarations

In the namespace `TauCeti.AbstractSimplicialComplex`:

* `orderComplexDualRealizationHomeomorph`: `|Δ Pᵒᵈ| ≃ₜ |Δ P|`, keeping barycentric weights.
* `IsPLOnCoords.exists_linear_subdivision`, `IsPLHomeomorph.exists_linear_subdivision`.

In the namespace `AbstractSimplicialComplex.Realization`: `leastVertex_le_of_support_subset`,
`leastVertex_eq_of_support_eq`.

## References

* Y. Wei, *Framed combinatorial constructions of embedded manifolds*, transfer thesis, Lemma 3.10
  (the base case of the invariance of realizations of truss bundles under coarsening).
-/

public section

noncomputable section

universe u

open Set TauCeti.AbstractSimplicialComplex

namespace AbstractSimplicialComplex.Realization

variable {P : Type*} [Preorder P]

/-- Shrinking the support raises the least vertex. -/
theorem leastVertex_le_of_support_subset {x y : Realization (orderComplex P)}
    (h : y.val.support ⊆ x.val.support) : x.leastVertex ≤ y.leastVertex :=
  x.leastVertex_le (h y.leastVertex_mem_support)

/-- In a partial order, points with one support have one least vertex. -/
theorem leastVertex_eq_of_support_eq {P : Type*} [PartialOrder P]
    {x y : Realization (orderComplex P)}
    (h : x.val.support = y.val.support) : x.leastVertex = y.leastVertex :=
  le_antisymm (leastVertex_le_of_support_subset h.ge) (leastVertex_le_of_support_subset h.le)

end AbstractSimplicialComplex.Realization

namespace AbstractSimplicialComplex

/-- On a finite vertex type, a linear map of finitely supported barycentric coordinates is, on
the realization, a continuous linear map of the ambient coordinate space. -/
private theorem exists_continuousLinearMap_eq {ι E : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (T : (ι →₀ ℝ) →ₗ[ℝ] E) :
    ∃ t : (ι → ℝ) →L[ℝ] E, ∀ x : Realization K, t x.val = T x.val := by
  let := Fintype.ofFinite ι
  refine ⟨LinearMap.toContinuousLinearMap
    (T ∘ₗ (Finsupp.linearEquivFunOnFinite ℝ ℝ ι).symm.toLinearMap), fun x => ?_⟩
  change T ((Finsupp.linearEquivFunOnFinite ℝ ℝ ι).symm x.val) = _
  congr 1
  exact Finsupp.ext fun _ => rfl

end AbstractSimplicialComplex

namespace TauCeti.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex _root_.AbstractSimplicialComplex.Realization
  _root_.PreAbstractSimplicialComplex

section Dual

variable (P : Type*) [Preorder P] [DecidableEq P]

/-- The simplicial map `Δ Pᵒᵈ → Δ P` on the identity of vertices. -/
private def ofDualSimplicialMap :
    SimplicialMap (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex :=
  SimplicialMap.ofMapLE OrderDual.ofDual
    (OrderDual.ofDual.map_orderComplex fun _ _ => by simp [or_comm]).le

/-- The simplicial map `Δ P → Δ Pᵒᵈ` on the identity of vertices. -/
private def toDualSimplicialMap :
    SimplicialMap (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex :=
  SimplicialMap.ofMapLE OrderDual.toDual (map_toDual_orderComplex (P := P)).le

/-- Reversing the order does not change the realization of the order complex: the homeomorphism
`|Δ Pᵒᵈ| ≃ₜ |Δ P|` keeping barycentric weights. -/
def orderComplexDualRealizationHomeomorph :
    Realization (orderComplex Pᵒᵈ) ≃ₜ Realization (orderComplex P) :=
  (ofDualSimplicialMap P).realizationHomeomorph (toDualSimplicialMap P)
    (DFunLike.coe_injective <| funext fun _ => by
      rw [SimplicialMap.coe_comp, ofDualSimplicialMap, toDualSimplicialMap,
        SimplicialMap.coe_ofMapLE, SimplicialMap.coe_ofMapLE, SimplicialMap.coe_id]; rfl)
    (DFunLike.coe_injective <| funext fun _ => by
      rw [SimplicialMap.coe_comp, ofDualSimplicialMap, toDualSimplicialMap,
        SimplicialMap.coe_ofMapLE, SimplicialMap.coe_ofMapLE, SimplicialMap.coe_id]; rfl)

variable {P}

/-- The homeomorphism `|Δ Pᵒᵈ| ≃ₜ |Δ P|` keeps barycentric weights. -/
theorem orderComplexDualRealizationHomeomorph_val (x : Realization (orderComplex Pᵒᵈ)) :
    (orderComplexDualRealizationHomeomorph P x).val =
      Finsupp.mapDomain OrderDual.ofDual x.val := by
  rw [orderComplexDualRealizationHomeomorph, SimplicialMap.realizationHomeomorph_apply,
    SimplicialMap.realizationMap_val, ofDualSimplicialMap, SimplicialMap.coe_ofMapLE]

/-- The homeomorphism `|Δ Pᵒᵈ| ≃ₜ |Δ P|` keeps supports. -/
theorem support_orderComplexDualRealizationHomeomorph (x : Realization (orderComplex Pᵒᵈ)) :
    (orderComplexDualRealizationHomeomorph P x).val.support =
      x.val.support.image OrderDual.ofDual := by
  rw [orderComplexDualRealizationHomeomorph, SimplicialMap.realizationHomeomorph_apply,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap, ofDualSimplicialMap,
    SimplicialMap.coe_ofMapLE]

end Dual

/-! ### The subdivision homeomorphism

For a finite subdivision `J` of the coordinate complex of `Δ B`, the order complex of the face
poset of `J` under reverse inclusion realizes to `|Δ B|`, linearly in barycentric coordinates. The
declarations of this section are the stages of the proof of
`IsPLOnCoords.exists_linear_subdivision`. -/

section Subdivision

attribute [local instance] Classical.decEq

variable {B : Type u} [PartialOrder B] {J : Geometry.SimplicialComplex ℝ (B → ℝ)}
  (hJ : J.IsSubdivision ((orderComplex B).imageComplex _ (injective_linearExtension_single _)))
  (hJfin : J.faces.Finite)

variable (J) in
/-- `orderComplexDualRealizationHomeomorph` for the face poset of `J`, onto the barycentric
subdivision. -/
private def faceDualHomeomorph :
    Realization (orderComplex (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ) ≃ₜ
      Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        J.vertexScheme.toPreAbstractSimplicialComplex) :=
  orderComplexDualRealizationHomeomorph _

omit [PartialOrder B] in
private theorem faceDualHomeomorph_val
    (x : Realization (orderComplex (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ)) :
    (faceDualHomeomorph J x).val = Finsupp.mapDomain OrderDual.ofDual x.val :=
  orderComplexDualRealizationHomeomorph_val x

omit [PartialOrder B] in
private theorem support_faceDualHomeomorph
    (x : Realization (orderComplex (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ)) :
    (faceDualHomeomorph J x).val.support = x.val.support.image OrderDual.ofDual :=
  support_orderComplexDualRealizationHomeomorph x

/-- The homeomorphism `|Δ R| ≃ₜ |Δ B|` for `R` the face poset of `J` under reverse inclusion: it
sends a face of `J` to its barycentre. -/
private def subdivisionHomeomorph :
    Realization (orderComplex (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ) ≃ₜ
      Realization (orderComplex B) :=
  (faceDualHomeomorph J).trans
    ((barycentricSubdivisionRealizationHomeomorph J.vertexScheme).trans
      (hJ.coordinateRealizationHomeomorph hJfin))

variable (J) in
/-- The linear map of barycentric coordinates realizing `subdivisionHomeomorph`. -/
private def subdivisionLinearMap :
    ((TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ →₀ ℝ) →ₗ[ℝ] (B → ℝ) :=
  Finsupp.linearCombination ℝ (Subtype.val : J.vertices → B → ℝ) ∘ₗ
    barycentricSubdivisionLinearMap J.vertexScheme ∘ₗ Finsupp.lmapDomain ℝ ℝ OrderDual.ofDual

private theorem coe_subdivisionHomeomorph
    (x : Realization (orderComplex (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ)) :
    ((subdivisionHomeomorph hJ hJfin x).val : B → ℝ) = subdivisionLinearMap J x.val := by
  rw [subdivisionHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply,
    Geometry.SimplicialComplex.realizationToAmbient_apply,
    barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val,
    faceDualHomeomorph_val]
  rfl

omit [PartialOrder B] in
/-- The carrier in `J` of the barycentric point given by `x` is the largest face in the support
of `x`, its least vertex for reverse inclusion. -/
private theorem support_barycentricSubdivisionRealizationHomeomorph_dual
    (x : Realization (orderComplex (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ)) :
    (barycentricSubdivisionRealizationHomeomorph J.vertexScheme
      (faceDualHomeomorph J x)).val.support =
        (OrderDual.ofDual x.leastVertex).val := by
  ext v
  rw [barycentricSubdivisionRealizationHomeomorph_apply,
    mem_support_barycentricSubdivisionRealizationMap, support_faceDualHomeomorph]
  constructor
  · rintro ⟨τ, hτ, hv⟩
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
    exact (x.leastVertex_le hσ : _) hv
  · intro hv
    exact ⟨_, Finset.mem_image_of_mem _ x.leastVertex_mem_support, hv⟩

/-- Comparable least vertices give comparable supports in `|Δ B|`. -/
private theorem support_subdivisionHomeomorph_subset
    {x y : Realization (orderComplex (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ)}
    (hxy : OrderDual.ofDual y.leastVertex ≤ OrderDual.ofDual x.leastVertex) :
    (subdivisionHomeomorph hJ hJfin y).val.support ⊆
      (subdivisionHomeomorph hJ hJfin x).val.support := by
  apply hJ.support_coordinateRealizationHomeomorph_subset hJfin
  change (barycentricSubdivisionRealizationHomeomorph J.vertexScheme
      (faceDualHomeomorph J y)).val.support ⊆ (barycentricSubdivisionRealizationHomeomorph
        J.vertexScheme (faceDualHomeomorph J x)).val.support
  rw [support_barycentricSubdivisionRealizationHomeomorph_dual,
    support_barycentricSubdivisionRealizationHomeomorph_dual]
  exact hxy

/-- A point below the least vertex of `x` is carried into the closed simplex of `J` given by that
least vertex. -/
private theorem coe_subdivisionHomeomorph_mem_convexHull
    {x y : Realization (orderComplex (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ)}
    (hxy : OrderDual.ofDual y.leastVertex ≤ OrderDual.ofDual x.leastVertex) :
    ((subdivisionHomeomorph hJ hJfin y).val : B → ℝ) ∈
      convexHull ℝ ((OrderDual.ofDual x.leastVertex).val.map
        (Function.Embedding.subtype (· ∈ J.vertices)) : Set (B → ℝ)) := by
  obtain ⟨z, hz⟩ := (mem_range_faceInclusion_iff _ (OrderDual.ofDual x.leastVertex)
    (barycentricSubdivisionRealizationHomeomorph J.vertexScheme (faceDualHomeomorph J y))).2
        (by rw [support_barycentricSubdivisionRealizationHomeomorph_dual]; exact hxy)
  rw [subdivisionHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply, ← hz]
  exact Geometry.SimplicialComplex.realizationToAmbient_faceInclusion_mem_convexHull _ z

/-- The monotone map sending a face of `J` to the least vertex of the carrier of its
barycentre. -/
private def subdivisionOrderHom : (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ →o B :=
  ⟨fun σ => (subdivisionHomeomorph hJ hJfin (vertex (orderComplex _) σ)).leastVertex,
    fun σ τ hστ => leastVertex_le_of_support_subset
      (support_subdivisionHomeomorph_subset hJ hJfin
        (by rw [leastVertex_vertex, leastVertex_vertex]; exact hστ))⟩

private theorem carriesCells_subdivisionHomeomorph :
    CarriesCells (subdivisionOrderHom hJ hJfin) (subdivisionHomeomorph hJ hJfin) :=
  carriesCells_iff.mpr fun x => leastVertex_eq_of_support_eq
    ((support_subdivisionHomeomorph_subset hJ hJfin (by rw [leastVertex_vertex])).antisymm
      (support_subdivisionHomeomorph_subset hJ hJfin (by rw [leastVertex_vertex])))

/-- If `H` agrees on `|Δ B|` with a map `h` affine on every simplex of `J`, then on `|Δ R|` the
composite `H ∘ subdivisionHomeomorph` is the linear extension of its values at the vertices. -/
private theorem coe_comp_subdivisionHomeomorph {κ : Type*} {L : _root_.AbstractSimplicialComplex κ}
    {H : Realization (orderComplex B) → Realization L} {h : (B → ℝ) → (κ → ℝ)}
    (hhH : ∀ x, h x.val = (H x).val)
    (haff : ∀ s ∈ J.faces, ∃ g : (B → ℝ) →ᴬ[ℝ] (κ → ℝ), EqOn h g (convexHull ℝ (s : Set (B → ℝ))))
    (x : Realization (orderComplex (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ)) :
    ((H (subdivisionHomeomorph hJ hJfin x)).val : κ → ℝ) = Finsupp.linearCombination ℝ
      (fun σ => ((H (subdivisionHomeomorph hJ hJfin (vertex (orderComplex _) σ))).val : κ → ℝ))
      x.val := by
  set A := subdivisionHomeomorph hJ hJfin
  set Lin := subdivisionLinearMap J
  obtain ⟨g, hg⟩ := haff _ (Geometry.SimplicialComplex.mem_vertexScheme_iff.1
    (OrderDual.ofDual x.leastVertex).property)
  -- `H` agrees with `g` on the image of the closed simplex of `x`.
  have hHg {y : Realization (orderComplex (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ)}
      (hxy : OrderDual.ofDual y.leastVertex ≤ OrderDual.ofDual x.leastVertex) :
      ((H (A y)).val : κ → ℝ) = g (A y).val := by
    rw [← hhH]
    exact hg (coe_subdivisionHomeomorph_mem_convexHull hJ hJfin hxy)
  -- Expand `x` in its vertices; `g` commutes with combinations of total weight one.
  have hLin : Lin x.val = ∑ σ ∈ x.val.support, x.val σ • Lin (Finsupp.single σ 1) := by
    conv_lhs => rw [← Finsupp.sum_single x.val]
    rw [map_finsuppSum]
    exact Finset.sum_congr rfl fun σ _ => by rw [← map_smul, Finsupp.smul_single_one]
  have hdec (z : B → ℝ) : g z = g.toAffineMap.linear z + g 0 :=
    congrFun (AffineMap.decomp g.toAffineMap) z
  have hw : ∑ σ ∈ x.val.support, x.val σ = 1 :=
    Realization.sum_eq_one_of_support_subset _ x subset_rfl
  have hp (σ) (hσ : σ ∈ x.val.support) : ((H (A (vertex (orderComplex _) σ))).val : κ → ℝ) =
      g.toAffineMap.linear (Lin (Finsupp.single σ 1)) + g 0 := by
    rw [← hdec, ← vertex_val (orderComplex _) σ, ← coe_subdivisionHomeomorph hJ hJfin]
    exact hHg (by rw [leastVertex_vertex]; exact x.leastVertex_le hσ)
  rw [hHg le_rfl, coe_subdivisionHomeomorph, hLin, hdec, map_sum,
    Finsupp.linearCombination_apply, Finsupp.sum]
  conv_rhs => rw [Finset.sum_congr rfl fun σ hσ => by rw [hp σ hσ]]
  simp only [map_smul, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]

end Subdivision

/-- **A common subdivision for a PL map of an order complex.** Let `B` be a finite partial order
and `H : |Δ B| → |L|` PL in barycentric coordinates. There are a finite partial order `R`, a
monotone `r : R →o B`, a bi-PL homeomorphism `A : |Δ R| ≃ₜ |Δ B|` carrying cells along `r`, and
continuous linear maps `a` and `d` of the ambient coordinate spaces with `A` the restriction of
`a` and `H ∘ A` the restriction of `d`.

`R` is the face poset, ordered by reverse inclusion, of a finite subdivision of the coordinate
complex of `Δ B` on whose simplices `H` is affine, and `A` sends a face to its barycentre. -/
theorem IsPLOnCoords.exists_linear_subdivision {B : Type u} {κ : Type*} [PartialOrder B] [Finite B]
    {L : _root_.AbstractSimplicialComplex κ} {H : Realization (orderComplex B) → Realization L}
    (hH : IsPLOnCoords H univ) :
    ∃ (R : Type u) (_ : PartialOrder R) (_ : Fintype R) (r : R →o B)
      (A : Realization (orderComplex R) ≃ₜ Realization (orderComplex B))
      (a : (R → ℝ) →L[ℝ] (B → ℝ)) (d : (R → ℝ) →L[ℝ] (κ → ℝ)),
      IsPLHomeomorph A ∧ CarriesCells r A ∧ (∀ x, ((A x).val : B → ℝ) = a x.val) ∧
        ∀ x, ((H (A x)).val : κ → ℝ) = d x.val := by
  classical
  let := Fintype.ofFinite B
  obtain ⟨h, hh, hhH⟩ := isPLOnCoords_iff.mp hH
  -- `H` is affine on the simplices of a finite subdivision `J` of the coordinate complex.
  have hsp : ((orderComplex B).imageComplex _ (injective_linearExtension_single _)).space =
      (fun x : Realization (orderComplex B) => (x.val : B → ℝ)) '' univ := by
    rw [space_imageComplex, image_univ]
    exact congrArg range (funext linearExtension_single_apply)
  rw [← hsp] at hh
  obtain ⟨J, hJ, hJfin, haff⟩ :=
    hh.exists_isSubdivision_eqOn (finite_faces_imageComplex_iff.2 (toFinite _))
  have : Finite J.vertices := by
    rw [Geometry.SimplicialComplex.vertices_eq]
    exact (hJfin.biUnion fun s _ => s.finite_toSet).to_subtype
  let R := (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ
  let : Fintype R := Fintype.ofFinite _
  obtain ⟨a, ha⟩ := exists_continuousLinearMap_eq (orderComplex R) (subdivisionLinearMap J)
  obtain ⟨d, hd⟩ := exists_continuousLinearMap_eq (orderComplex R) (Finsupp.linearCombination ℝ
    fun σ => ((H (subdivisionHomeomorph hJ hJfin (vertex (orderComplex R) σ))).val : κ → ℝ))
  have hA (x : Realization (orderComplex R)) :
      ((subdivisionHomeomorph hJ hJfin x).val : B → ℝ) = a x.val := by
    rw [ha, coe_subdivisionHomeomorph]
  refine ⟨R, inferInstance, inferInstance, subdivisionOrderHom hJ hJfin,
    subdivisionHomeomorph hJ hJfin, a, d,
    IsPLOnCoords.isPLHomeomorph <| isPLOnCoords_iff.mpr
      ⟨a, TauCeti.isPLOn_continuousAffineMap a.toContinuousAffineMap _, fun x _ => (hA x).symm⟩,
    carriesCells_subdivisionHomeomorph hJ hJfin, hA, fun x => ?_⟩
  rw [hd, coe_comp_subdivisionHomeomorph hJ hJfin (fun x => hhH x (mem_univ _)) haff]

/-- **A common subdivision for a bi-PL comparison of order complexes.** Let `B` be a finite partial
order and `H : |Δ B| ≃ₜ |Δ C|` a bi-PL homeomorphism carrying cells along `f : B → C`. There are a
finite partial order `R`, a monotone `r : R →o B`, a bi-PL homeomorphism `A : |Δ R| ≃ₜ |Δ B|`
carrying cells along `r`, and continuous linear maps `a : (R → ℝ) → (B → ℝ)` and
`d : (R → ℝ) → (C → ℝ)` with `A` the restriction of `a` and `H ∘ A` the restriction of `d`; the
bi-PL homeomorphism `H ∘ A` carries cells along `f ∘ r`. This replaces a PL comparison of order
complexes by two maps linear in barycentric coordinates. -/
theorem IsPLHomeomorph.exists_linear_subdivision {B : Type u} {C : Type*} [PartialOrder B]
    [Preorder C] [Finite B] {f : B → C}
    {H : Realization (orderComplex B) ≃ₜ Realization (orderComplex C)} (hH : IsPLHomeomorph H)
    (hf : CarriesCells f H) :
    ∃ (R : Type u) (_ : PartialOrder R) (_ : Fintype R) (r : R →o B)
      (A : Realization (orderComplex R) ≃ₜ Realization (orderComplex B))
      (a : (R → ℝ) →L[ℝ] (B → ℝ)) (d : (R → ℝ) →L[ℝ] (C → ℝ)),
      IsPLHomeomorph A ∧ CarriesCells r A ∧ IsPLHomeomorph (A.trans H) ∧
        CarriesCells (f ∘ r) (A.trans H) ∧ (∀ x, ((A x).val : B → ℝ) = a x.val) ∧
          ∀ x, ((H (A x)).val : C → ℝ) = d x.val := by
  obtain ⟨R, _, _, r, A, a, d, hA, hAr, ha, hd⟩ :=
    (isPLHomeomorph_iff.mp hH).1.exists_linear_subdivision
  exact ⟨R, inferInstance, inferInstance, r, A, a, d, hA, hAr, hA.trans hH, hf.comp hAr, ha, hd⟩

end TauCeti.AbstractSimplicialComplex
