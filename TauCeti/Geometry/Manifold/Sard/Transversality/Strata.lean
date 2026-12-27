/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Corners.Stratum
public import TauCeti.Geometry.Manifold.Sard.Transversality.Basic
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Parametric transversality for sources with boundary or corners

Let `F : M × S → N` be a smooth family of maps parametrized by a manifold `S`, and `g : Z → N` a
smooth map that is a topological embedding, where `S`, `N` and `Z` are boundaryless. When the
source `M` has boundary or corners, transversality is asked of `F` facewise: on each stratum `X`
of `M`, a boundaryless manifold included in `M`, the restriction `(x, s) ↦ F (x, s)` of `F` to
`X × S` is transverse to `g`. Then for all parameters `s` outside a null set of `S`
(`TauCeti.IsNullSet`), the restriction of the slice `F (·, s)` to every stratum is transverse to
`g`; in particular such parameters are dense. This is the parametric transversality theorem for
sources with boundary or corners.

Three source classes are covered.

* A manifold `M` modelled on the half-space `𝓡∂ (d + 1)` has two strata: its interior, with the
  charts in `ℝᵈ⁺¹` of `ModelWithCorners.instChartedSpaceInterior`, and its boundary, with the
  charts in `ℝᵈ` of `TauCeti.boundaryChartedSpace`.
* A manifold `M` modelled on the quadrant `𝓡c d` has the depth strata
  `(𝓡c d).depthStratum M k`, with the charts in `ℝᵈ⁻ᵏ` of `TauCeti.depthStratumChartedSpace`.
* More generally, a manifold `M` over a model `I` on `ℝᵈ` whose range is cut out by the
  nonnegativity of the coordinates of a set `T`, such as a quadrant `{z | ∀ i ∈ T, 0 ≤ z i}`
  bounded only in some directions, has the depth strata `I.depthStratum M k`, with the charts of
  `TauCeti.depthStratumChartedSpaceOfRangeEq`. The quadrant case is the special case `T = univ`.

Each stratum is a boundaryless manifold of class `C^n` whose inclusion into `M` is `C^n`, and it
is second countable, hence Lindelöf, because `M` is: a Lindelöf manifold over a second-countable
model is second countable. So the boundaryless theorem
`ContMDiff.isNullSet_setOf_exists_not_transverse` applies to the restriction of `F` to each
stratum, and there are countably many strata. The regularity asked is that of the stratum of
largest dimension, `n > dim M + dim Z - dim N`, `n ≥ 1`.

Transversality on the boundary is not a consequence of transversality on the interior, nor of
transversality of the ambient slice at boundary points: for `M = [0, ∞)`, `S = N = ℝ`, `Z = {0}`
and `F (t, s) = t - s`, every slice is a submersion on `M`, while the slice at `s = 0` restricted
to the boundary point `0` hits `Z` with zero derivative. Here `F` restricted to the boundary,
`s ↦ -s`, is transverse to `Z`, so only the null set `{0}` of parameters is excluded.

## Main results

* `ContMDiff.isNullSet_setOf_exists_not_transverse_halfSpace`: for a half-space source, the
  parameters whose slice fails to be transverse to `g` on the interior or on the boundary form a
  null set.
* `ContMDiff.dense_setOf_forall_transverse_halfSpace`: the parameters whose slice is transverse to
  `g` on the interior and on the boundary are dense.
* `ContMDiff.isNullSet_setOf_exists_not_transverse_of_range_eq`,
  `ContMDiff.dense_setOf_forall_transverse_of_range_eq`: the same for a source over a region
  model, depth stratum by depth stratum.
* `ContMDiff.isNullSet_setOf_exists_not_transverse_quadrant`: for a quadrant source, the
  parameters whose slice fails to be transverse to `g` on some depth stratum form a null set.
* `ContMDiff.dense_setOf_forall_transverse_quadrant`: the parameters whose slice is transverse to
  `g` on every depth stratum are dense.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.35 (the parametric transversality theorem, for sources with
  boundary).
-/

public section

open Function Module Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {ES HS S EN HN N EZ HZ Z : Type*}
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {IS : ModelWithCorners ℝ ES HS} {IN : ModelWithCorners ℝ EN HN} {IZ : ModelWithCorners ℝ EZ HZ}
  [TopologicalSpace S] [ChartedSpace HS S] [TopologicalSpace N] [ChartedSpace HN N]
  [TopologicalSpace Z] [ChartedSpace HZ Z]
  [IS.Boundaryless] [IN.Boundaryless] [IZ.Boundaryless]
  [FiniteDimensional ℝ ES] [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EZ]
  {n : ℕ∞ω} [IsManifold IS n S] [IsManifold IN n N] [IsManifold IZ n Z]
  {d : ℕ} {M : Type*} [TopologicalSpace M] {F : M × S → N} {g : Z → N}

section HalfSpace

variable [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) n M]

/-- **The parametric transversality theorem for manifolds with boundary.** Let `M` be a Lindelöf
manifold modelled on the half-space `𝓡∂ (d + 1)`, let `S`, `N` and `Z` be manifolds without
boundary, and let `F : M × S → N` be a `C^n` family of maps and `g : Z → N` a `C^n` map that is a
topological embedding, where `n > d + 1 + dim Z - dim N`, `n ≥ 1`. If the restrictions of `F` to
`(interior M) × S` and to `(boundary M) × S` are transverse to `g`, then the parameters `s` for
which the restriction of the slice `F (·, s)` to the interior or to the boundary of `M` is not
transverse to `g` form a null set of `S`. -/
theorem _root_.ContMDiff.isNullSet_setOf_exists_not_transverse_halfSpace [LindelofSpace M]
    [MeasurableSpace ES] [BorelSpace ES]
    (hF : ContMDiff ((𝓡∂ (d + 1)).prod IS) IN n F) (hg : ContMDiff IZ IN n g)
    (hgi : IsEmbedding g) (hk : ((d + 1 + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hint : ∀ p : ((𝓡∂ (d + 1)).interior M × S) × Z, F (p.1.1, p.1.2) = g p.2 →
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))).prod IS) IN
          (fun q : (𝓡∂ (d + 1)).interior M × S ↦ F (q.1, q.2)) p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F (p.1.1, p.1.2))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤)
    (hbd : ∀ p : ((𝓡∂ (d + 1)).boundary M × S) × Z, F (p.1.1, p.1.2) = g p.2 →
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod IS) IN
          (fun q : (𝓡∂ (d + 1)).boundary M × S ↦ F (q.1, q.2)) p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F (p.1.1, p.1.2))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤) :
    IsNullSet IS
      ({s | ∃ p : (𝓡∂ (d + 1)).interior M × Z, F (p.1, s) = g p.2 ∧
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) IN
            (fun x : (𝓡∂ (d + 1)).interior M ↦ F (x, s)) p.1).range ⊔
          (((tangentSpaceCast IN (g p.2) (F (p.1, s))).toContinuousLinearMap).comp
            (mfderiv IZ IN g p.2)).range ≠ ⊤} ∪
      {s | ∃ p : (𝓡∂ (d + 1)).boundary M × Z, F (p.1, s) = g p.2 ∧
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) IN
            (fun x : (𝓡∂ (d + 1)).boundary M ↦ F (x, s)) p.1).range ⊔
          (((tangentSpaceCast IN (g p.2) (F (p.1, s))).toContinuousLinearMap).comp
            (mfderiv IZ IN g p.2)).range ≠ ⊤}) := by
  have := (𝓡∂ (d + 1)).secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof (EuclideanHalfSpace (d + 1)) M
  have := isManifold_boundary (n := d) (k := n) M
  have hint' : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))).prod IS) IN n
      fun q : (𝓡∂ (d + 1)).interior M × S ↦ F (q.1, q.2) :=
    hF.comp ((𝓡∂ (d + 1)).contMDiff_subtypeVal_interior.prodMap contMDiff_id)
  have hbd' : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod IS) IN n
      fun q : (𝓡∂ (d + 1)).boundary M × S ↦ F (q.1, q.2) :=
    hF.comp ((isSmoothEmbedding_subtypeVal_boundary M).contMDiff.prodMap contMDiff_id)
  refine (hint'.isNullSet_setOf_exists_not_transverse hg hgi (le_trans ?_ hk) hint).union
    (hbd'.isNullSet_setOf_exists_not_transverse hg hgi (le_trans ?_ hk) hbd)
  · rw [finrank_euclideanSpace_fin]
  · rw [finrank_euclideanSpace_fin]
    gcongr
    omega

/-- **Generic slices of a family on a manifold with boundary are transverse.** Let `M` be a
Lindelöf manifold modelled on the half-space `𝓡∂ (d + 1)`, let `S`, `N` and `Z` be manifolds
without boundary, and let `F : M × S → N` be a `C^n` family of maps and `g : Z → N` a `C^n` map
that is a topological embedding, where `n > d + 1 + dim Z - dim N`, `n ≥ 1`. If the restrictions
of `F` to `(interior M) × S` and to `(boundary M) × S` are transverse to `g`, then the parameters
`s` for which the restrictions of the slice `F (·, s)` to the interior and to the boundary of `M`
are both transverse to `g` are dense in `S`. -/
theorem _root_.ContMDiff.dense_setOf_forall_transverse_halfSpace [LindelofSpace M]
    (hF : ContMDiff ((𝓡∂ (d + 1)).prod IS) IN n F) (hg : ContMDiff IZ IN n g)
    (hgi : IsEmbedding g) (hk : ((d + 1 + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hint : ∀ p : ((𝓡∂ (d + 1)).interior M × S) × Z, F (p.1.1, p.1.2) = g p.2 →
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))).prod IS) IN
          (fun q : (𝓡∂ (d + 1)).interior M × S ↦ F (q.1, q.2)) p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F (p.1.1, p.1.2))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤)
    (hbd : ∀ p : ((𝓡∂ (d + 1)).boundary M × S) × Z, F (p.1.1, p.1.2) = g p.2 →
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod IS) IN
          (fun q : (𝓡∂ (d + 1)).boundary M × S ↦ F (q.1, q.2)) p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F (p.1.1, p.1.2))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤) :
    Dense {s | (∀ p : (𝓡∂ (d + 1)).interior M × Z, F (p.1, s) = g p.2 →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) IN
            (fun x : (𝓡∂ (d + 1)).interior M ↦ F (x, s)) p.1).range ⊔
          (((tangentSpaceCast IN (g p.2) (F (p.1, s))).toContinuousLinearMap).comp
            (mfderiv IZ IN g p.2)).range = ⊤) ∧
      ∀ p : (𝓡∂ (d + 1)).boundary M × Z, F (p.1, s) = g p.2 →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) IN
            (fun x : (𝓡∂ (d + 1)).boundary M ↦ F (x, s)) p.1).range ⊔
          (((tangentSpaceCast IN (g p.2) (F (p.1, s))).toContinuousLinearMap).comp
            (mfderiv IZ IN g p.2)).range = ⊤} := by
  borelize ES
  convert (hF.isNullSet_setOf_exists_not_transverse_halfSpace hg hgi hk hint hbd).dense_compl
    using 1
  ext s
  simp only [mem_ofPred_eq, mem_compl_iff, mem_union, not_or, not_exists, not_and, not_not]

end HalfSpace

section Region

variable {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) G}
  {T : Set (Fin d)} [ChartedSpace G M] [IsManifold I 1 M] [IsManifold I n M]

/-- **The parametric transversality theorem for manifolds over a region model.** Let `I` be a
model on `ℝᵈ` whose range is cut out by the nonnegativity of the coordinates of `T`, `M` a Lindelöf
manifold over `I`, `S`, `N` and `Z` manifolds without boundary, `F : M × S → N` a `C^n` family of
maps and `g : Z → N` a `C^n` map that is a topological embedding, where `n > d + dim Z - dim N`,
`n ≥ 1`. If for every `k` the restriction of `F` to `I.depthStratum M k × S` is transverse to `g`,
then the parameters `s` for which the restriction of the slice `F (·, s)` to some depth stratum of
`M` is not transverse to `g` form a null set of `S`. The strata carry the charts of
`TauCeti.depthStratumChartedSpaceOfRangeEq`. -/
theorem _root_.ContMDiff.isNullSet_setOf_exists_not_transverse_of_range_eq [LindelofSpace M]
    [MeasurableSpace ES] [BorelSpace ES] (hF : ContMDiff (I.prod IS) IN n F)
    (hI : range I = {z | ∀ i ∈ T, 0 ≤ z i}) (hg : ContMDiff IZ IN n g)
    (hgi : IsEmbedding g) (hk : ((d + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ k, letI := depthStratumChartedSpaceOfRangeEq k M hI
      ∀ p : (I.depthStratum M k × S) × Z, F (p.1.1, p.1.2) = g p.2 →
        (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))).prod IS) IN
            (fun q : I.depthStratum M k × S ↦ F (q.1, q.2)) p.1).range ⊔
          (((tangentSpaceCast IN (g p.2) (F (p.1.1, p.1.2))).toContinuousLinearMap).comp
            (mfderiv IZ IN g p.2)).range = ⊤) :
    IsNullSet IS {s | ∃ k, letI := depthStratumChartedSpaceOfRangeEq k M hI
      ∃ p : I.depthStratum M k × Z, F (p.1, s) = g p.2 ∧
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IN
            (fun x : I.depthStratum M k ↦ F (x, s)) p.1).range ⊔
          (((tangentSpaceCast IN (g p.2) (F (p.1, s))).toContinuousLinearMap).comp
            (mfderiv IZ IN g p.2)).range ≠ ⊤} := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof G M
  rw [ofPred_exists]
  refine IsNullSet.iUnion fun k ↦ ?_
  let _ := depthStratumChartedSpaceOfRangeEq k M hI
  have := isManifold_depthStratum_of_range_eq (k := k) (M := M) hI (r := n)
  have hFk : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))).prod IS) IN n
      fun q : I.depthStratum M k × S ↦ F (q.1, q.2) :=
    hF.comp ((isSmoothEmbedding_subtypeVal_depthStratum_of_range_eq (k := k) (M := M) hI
      (r := n)).contMDiff.prodMap contMDiff_id)
  refine hFk.isNullSet_setOf_exists_not_transverse hg hgi (le_trans ?_ hk) (htrans k)
  rw [finrank_euclideanSpace_fin]
  gcongr
  omega

/-- **Generic slices of a family on a manifold over a region model are transverse.** Under the
hypotheses of `ContMDiff.isNullSet_setOf_exists_not_transverse_of_range_eq`, without a measurable
structure on `ES`, the parameters `s` for which the restriction of the slice `F (·, s)` to every
depth stratum of `M` is transverse to `g` are dense in `S`. -/
theorem _root_.ContMDiff.dense_setOf_forall_transverse_of_range_eq [LindelofSpace M]
    (hF : ContMDiff (I.prod IS) IN n F)
    (hI : range I = {z | ∀ i ∈ T, 0 ≤ z i}) (hg : ContMDiff IZ IN n g)
    (hgi : IsEmbedding g) (hk : ((d + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ k, letI := depthStratumChartedSpaceOfRangeEq k M hI
      ∀ p : (I.depthStratum M k × S) × Z, F (p.1.1, p.1.2) = g p.2 →
        (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))).prod IS) IN
            (fun q : I.depthStratum M k × S ↦ F (q.1, q.2)) p.1).range ⊔
          (((tangentSpaceCast IN (g p.2) (F (p.1.1, p.1.2))).toContinuousLinearMap).comp
            (mfderiv IZ IN g p.2)).range = ⊤) :
    Dense {s | ∀ k, letI := depthStratumChartedSpaceOfRangeEq k M hI
      ∀ p : I.depthStratum M k × Z, F (p.1, s) = g p.2 →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IN
            (fun x : I.depthStratum M k ↦ F (x, s)) p.1).range ⊔
          (((tangentSpaceCast IN (g p.2) (F (p.1, s))).toContinuousLinearMap).comp
            (mfderiv IZ IN g p.2)).range = ⊤} := by
  borelize ES
  convert (hF.isNullSet_setOf_exists_not_transverse_of_range_eq hI hg hgi hk htrans).dense_compl
    using 1
  ext s
  simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_not]

end Region

section Quadrant

variable [ChartedSpace (EuclideanQuadrant d) M] [IsManifold (𝓡c d) 1 M] [IsManifold (𝓡c d) n M]

/-- **The parametric transversality theorem for manifolds with corners.** Let `M` be a Lindelöf
manifold modelled on the quadrant `𝓡c d`, let `S`, `N` and `Z` be manifolds without boundary,
and let `F : M × S → N` be a `C^n` family of maps and `g : Z → N` a `C^n` map that is a
topological embedding, where `n > d + dim Z - dim N`, `n ≥ 1`. If for every `k` the restriction of
`F` to `(𝓡c d).depthStratum M k × S` is transverse to `g`, then the parameters `s` for which the
restriction of the slice `F (·, s)` to some depth stratum of `M` is not transverse to `g` form a
null set of `S`. -/
theorem _root_.ContMDiff.isNullSet_setOf_exists_not_transverse_quadrant [LindelofSpace M]
    [MeasurableSpace ES] [BorelSpace ES]
    (hF : ContMDiff ((𝓡c d).prod IS) IN n F) (hg : ContMDiff IZ IN n g)
    (hgi : IsEmbedding g) (hk : ((d + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ k, ∀ p : ((𝓡c d).depthStratum M k × S) × Z, F (p.1.1, p.1.2) = g p.2 →
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))).prod IS) IN
          (fun q : (𝓡c d).depthStratum M k × S ↦ F (q.1, q.2)) p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F (p.1.1, p.1.2))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤) :
    IsNullSet IS {s | ∃ k, ∃ p : (𝓡c d).depthStratum M k × Z, F (p.1, s) = g p.2 ∧
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IN
          (fun x : (𝓡c d).depthStratum M k ↦ F (x, s)) p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F (p.1, s))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range ≠ ⊤} := by
  -- The quadrant instance on each stratum is the region one, `TauCeti.depthStratumChartedSpace_eq`.
  have h := hF.isNullSet_setOf_exists_not_transverse_of_range_eq
    (ModelWithCorners.range_modelWithCornersEuclideanQuadrant_eq d) hg hgi hk
    (fun k ↦ by rw [← depthStratumChartedSpace_eq k M]; exact htrans k)
  refine h.mono fun s ⟨k, hk⟩ ↦ ⟨k, ?_⟩
  rw [← depthStratumChartedSpace_eq k M]
  exact hk

/-- **Generic slices of a family on a manifold with corners are transverse.** Let `M` be a
Lindelöf manifold modelled on the quadrant `𝓡c d`, let `S`, `N` and `Z` be manifolds without
boundary, and let `F : M × S → N` be a `C^n` family of maps and `g : Z → N` a `C^n` map that is a
topological embedding, where `n > d + dim Z - dim N`, `n ≥ 1`. If for every `k` the restriction of
`F` to `(𝓡c d).depthStratum M k × S` is transverse to `g`, then the parameters `s` for which the
restriction of the slice `F (·, s)` to every depth stratum of `M` is transverse to `g` are dense in
`S`. -/
theorem _root_.ContMDiff.dense_setOf_forall_transverse_quadrant [LindelofSpace M]
    (hF : ContMDiff ((𝓡c d).prod IS) IN n F) (hg : ContMDiff IZ IN n g)
    (hgi : IsEmbedding g) (hk : ((d + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ k, ∀ p : ((𝓡c d).depthStratum M k × S) × Z, F (p.1.1, p.1.2) = g p.2 →
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))).prod IS) IN
          (fun q : (𝓡c d).depthStratum M k × S ↦ F (q.1, q.2)) p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F (p.1.1, p.1.2))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤) :
    Dense {s | ∀ k, ∀ p : (𝓡c d).depthStratum M k × Z, F (p.1, s) = g p.2 →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IN
          (fun x : (𝓡c d).depthStratum M k ↦ F (x, s)) p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F (p.1, s))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤} := by
  borelize ES
  convert (hF.isNullSet_setOf_exists_not_transverse_quadrant hg hgi hk htrans).dense_compl using 1
  ext s
  simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_not]

end Quadrant

end TauCeti
