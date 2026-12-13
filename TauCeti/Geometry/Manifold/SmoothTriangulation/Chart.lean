/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Secant
public import TauCeti.Analysis.Normed.Affine.HalfSpace

import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Immersed simplices in charts

A map of a closed simplex into the source of an extended chart is a `Cⁿ` immersion of the simplex
exactly when its chart expression, a map into the model vector space, is one. This lets the
Euclidean theory of immersed simplices (secant maps and their approximation estimates) be applied
to maps into a manifold one chart at a time.

Munkres' construction of a smooth triangulation of a manifold `M` (Theorem 10.6) starts from
embedded rectilinear complexes in coordinate charts whose images cover `M`, and then fits them
together. We supply the local input. If an affine basis of the model space spans a simplex in the
target of the extended chart at `x` which is a neighbourhood of the chart image of `x` relative to
the range of the model, then the inverse chart is a closed embedding of that simplex into a
Hausdorff manifold which is both `Cⁿ` and `C¹`, and a `Cⁿ` immersion of the simplex, whose image is
a neighbourhood of `x`. Such simplices exist inside any prescribed neighbourhood at every interior
point, and at every point, boundary points included, when the range of the model is a closed
half-space `{y | c ≤ ℓ y}` of a finite-dimensional space `E` (as for Mathlib's `𝓡∂ n`): there the
simplex is the cone on a small simplex of the boundary hyperplane
(`TauCeti.exists_convexHull_affineBasis_mem_nhdsWithin_setOf_le`). Compact sets of such points
therefore admit finite covers by interiors of embedded simplices of the top dimension
`finrank ℝ E`, subordinate to a prescribed neighbourhood at each selected point.

## Main results

* `TauCeti.IsSimplexImmersion.extChartAt_comp`, `TauCeti.IsSimplexImmersion.extChartAt_symm_comp`:
  extended charts and their inverses carry immersed simplices to immersed simplices.
* `TauCeti.isSimplexImmersion_extChartAt_comp_iff`: a map of a simplex into the source of an
  extended chart is an immersion exactly when its chart expression is.
* `TauCeti.IsSimplexImmersion.exists_hasFDerivWithinAt_extChartAt`: at a point of the simplex
  mapped into the source of an extended chart, the chart expression of an immersion of a simplex
  has a derivative within the simplex which is injective on its directions.
* `AffineBasis.exists_isSimplexImmersion_isClosedEmbedding_range_mem_nhds`: a simplex in a chart
  which is a neighbourhood of the chart image of `x` relative to the range of the model gives an
  embedded immersed simplex in `M` which is a neighbourhood of `x`.
* `ModelWithCorners.IsInteriorPoint.exists_isSimplexImmersion_isClosedEmbedding_range_mem_nhds`:
  every interior point of a Hausdorff manifold modelled on a finite-dimensional space is in the
  interior of the image of a `Cⁿ` closed embedding of a top-dimensional simplex which is an
  immersion of the simplex, contained in a prescribed neighbourhood.
* `TauCeti.exists_isSimplexImmersion_isClosedEmbedding_range_mem_nhds_of_range_eq`: the same at
  every point, boundary points included, of a manifold whose model has range a closed half-space.
* `IsCompact.exists_finite_isSimplexImmersion_cover_of_forall_mem_nhds`: a compact set of points
  with arbitrarily small embedded immersed simplex neighbourhoods has a finite cover by their
  interiors, subordinate to prescribed neighbourhoods.
* `IsCompact.exists_finite_isSimplexImmersion_cover`,
  `IsCompact.exists_finite_isSimplexImmersion_cover_of_range_eq`: such finite covers of compact
  sets of interior points, and of arbitrary compact sets when the range of the model is a closed
  half-space.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Theorem 10.6.
-/

public section

noncomputable section

open Set Function Filter Topology Module AbstractSimplicialComplex
open scoped Manifold ContDiff

variable {ι : Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} {σ : Finset ι}

namespace TauCeti

namespace IsSimplexImmersion

variable [IsManifold I n M] [IsManifold I 1 M] {x : M}

/-- The chart expression of an immersion of a simplex into the source of an extended chart is an
immersion of the simplex into the model vector space. -/
theorem extChartAt_comp {g : StandardSimplex σ → M} (h : IsSimplexImmersion I n g)
    (hg : range g ⊆ (extChartAt I x).source) :
    IsSimplexImmersion 𝓘(ℝ, E) n (extChartAt I x ∘ g) := by
  rw [extChartAt_source] at hg
  exact h.comp_of_contMDiffOn hg contMDiffOn_extChartAt fun y hy =>
    ⟨_, (mdifferentiableAt_extChartAt (hg hy)).hasMFDerivAt.hasMFDerivWithinAt,
      (isInvertible_mfderiv_extChartAt (by rw [extChartAt_source]; exact hg hy)).injective⟩

/-- The inverse of an extended chart carries an immersion of a simplex into its target to an
immersion of the simplex into the manifold. -/
theorem extChartAt_symm_comp {g : StandardSimplex σ → E} (h : IsSimplexImmersion 𝓘(ℝ, E) n g)
    (hg : range g ⊆ (extChartAt I x).target) :
    IsSimplexImmersion I n ((extChartAt I x).symm ∘ g) :=
  h.comp_of_contMDiffOn hg (contMDiffOn_extChartAt_symm x) fun _ hy =>
    ⟨_, (mdifferentiableWithinAt_extChartAt_symm (hg hy)).hasMFDerivWithinAt.mono
      (extChartAt_target_subset_range x),
      (isInvertible_mfderivWithin_extChartAt_symm (hg hy)).injective⟩

omit [IsManifold I n M] in
/-- An immersion of a simplex, read in an extended chart whose source contains its value at a point
`w` of the simplex, is in barycentric coordinates the restriction of a map with a derivative within
the simplex at `w` that is injective on the directions of the simplex, the vectors with coordinate
sum zero. Unlike `TauCeti.IsSimplexImmersion.extChartAt_comp`, only `g w` need lie in the chart
source. -/
theorem exists_hasFDerivWithinAt_extChartAt {g : StandardSimplex σ → M}
    (h : IsSimplexImmersion I n g) {w : StandardSimplex σ} (hw : g w ∈ (extChartAt I x).source) :
    ∃ F : (σ → ℝ) → E, ∃ D : (σ → ℝ) →L[ℝ] E,
      (∀ z : StandardSimplex σ, F (fun a => z.val a) = extChartAt I x (g z)) ∧
      HasFDerivWithinAt F D (range fun t : Convexity.StdSimplex ℝ σ => ⇑t.weights)
        (fun a => w.val a) ∧
      ∀ v : σ → ℝ, ∑ a, v a = 0 → D v = 0 → v = 0 := by
  obtain ⟨G, hGg, -, hG'⟩ := isSimplexImmersion_iff.mp h
  obtain ⟨t₀, ht₀⟩ := Finset.standardSimplex_coordinates_mem_range_weights w
  replace ht₀ : ⇑t₀.weights = fun a : σ => w.val a := ht₀
  obtain ⟨G', hG't, hinj⟩ := hG' t₀
  have hsrc : G t₀.weights ∈ (extChartAt I x).source := by rwa [ht₀, hGg]
  have hφ := (mdifferentiableAt_extChartAt (I := I) (x := x)
    (by rwa [← extChartAt_source (I := I) x])).hasMFDerivAt
  refine ⟨extChartAt I x ∘ G, (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (G t₀.weights)).comp G',
    fun z => by rw [comp_apply, hGg], ?_, fun v hv hv0 => hinj v hv
      ((isInvertible_mfderiv_extChartAt hsrc).injective (hv0.trans (map_zero _).symm))⟩
  rw [← ht₀]
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp
    (HasMFDerivAt.comp_hasMFDerivWithinAt _ hφ hG't)

end IsSimplexImmersion

/-- A map of a simplex into the source of an extended chart is an immersion of the simplex exactly
when its chart expression is an immersion into the model vector space. -/
theorem isSimplexImmersion_extChartAt_comp_iff [IsManifold I n M] [IsManifold I 1 M] {x : M}
    {g : StandardSimplex σ → M} (hg : range g ⊆ (extChartAt I x).source) :
    IsSimplexImmersion 𝓘(ℝ, E) n (extChartAt I x ∘ g) ↔ IsSimplexImmersion I n g := by
  refine ⟨fun h => ?_, fun h => h.extChartAt_comp hg⟩
  have hg' : (extChartAt I x).symm ∘ (extChartAt I x ∘ g) = g :=
    funext fun y => (extChartAt I x).left_inv (hg ⟨y, rfl⟩)
  rw [← hg']
  exact h.extChartAt_symm_comp <| by
    rintro _ ⟨y, rfl⟩
    exact (extChartAt I x).map_source (hg ⟨y, rfl⟩)

end TauCeti

namespace AffineBasis

open TauCeti

/-- **Embedded simplices from simplices in a chart.** Let `b` be an affine basis of the model space
whose closed simplex lies in the target of the extended chart at `x` and is a neighbourhood of the
chart image of `x` relative to the range of the model. Then the inverse chart, read on that simplex
in barycentric coordinates, is a closed embedding of a simplex into the Hausdorff manifold `M`
which is a `Cⁿ` immersion of the simplex. Its image is a neighbourhood of `x`, the image of the
simplex of `b` under the inverse chart. -/
theorem exists_isSimplexImmersion_isClosedEmbedding_range_mem_nhds [T2Space M]
    [IsManifold I n M] [IsManifold I 1 M] (b : AffineBasis σ ℝ E) {x : M}
    (hbx : convexHull ℝ (range b) ∈ 𝓝[range I] extChartAt I x x)
    (hbt : convexHull ℝ (range b) ⊆ (extChartAt I x).target) :
    ∃ g : StandardSimplex σ → M, IsSimplexImmersion I n g ∧ IsClosedEmbedding g ∧
      range g ∈ 𝓝 x ∧ range g = (extChartAt I x).symm '' convexHull ℝ (range b) := by
  classical
  -- The simplex in `E` spanned by `b`, read in barycentric coordinates.
  let L : (σ → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ b
  let p : StandardSimplex σ → E := fun y => L fun a => y.val a
  have hL (v : σ → ℝ) (hv : ∑ a, v a = 0) (hv0 : L v = 0) : v = 0 :=
    funext fun a => b.ind.eq_zero_of_sum_eq_zero (s := Finset.univ) hv
      (by simpa [L, Fintype.linearCombination_apply] using hv0) a (Finset.mem_univ a)
  have hp : range p = convexHull ℝ (range b) := Finset.range_linearCombination_standardSimplex b
  have hpt : range p ⊆ (extChartAt I x).target := hp ▸ hbt
  have hpc : Continuous p :=
    L.continuous_of_finiteDimensional.comp (Finset.continuous_standardSimplex_coordinates σ)
  have hpi : Injective p := Finset.injective_linearCombination_standardSimplex b.ind
  refine ⟨(extChartAt I x).symm ∘ p,
    (LinearMap.isSimplexImmersion L hL).extChartAt_symm_comp hpt, ?_, ?_,
    by rw [range_comp, hp]⟩
  · refine Continuous.isClosedEmbedding
      ((continuousOn_extChartAt_symm x).comp_continuous hpc fun y => hpt (mem_range_self y))
      fun y y' hyy' => hpi ?_
    exact (extChartAt I x).symm.injOn (hpt (mem_range_self y)) (hpt (mem_range_self y')) hyy'
  · -- Every point of the chart source whose chart image lies in the simplex is in the image.
    filter_upwards [extChartAt_source_mem_nhds (I := I) x,
      extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source x) hbx]
      with y hys hyp
    obtain ⟨z, hz⟩ : extChartAt I x y ∈ range p := hp ▸ hyp
    exact ⟨z, by rw [comp_apply, hz, (extChartAt I x).left_inv hys]⟩

end AffineBasis

namespace ModelWithCorners.IsInteriorPoint

open TauCeti

/-- **Embedded simplices at interior points.** Every interior point `x` of a Hausdorff `Cⁿ`
manifold modelled on a finite-dimensional space `E` has a neighbourhood which is the image of a
closed embedding of a simplex with `finrank ℝ E + 1` vertices that is a `Cⁿ` immersion of the
simplex. It can be chosen inside any prescribed neighbourhood `s` of `x`. The simplex is the
image under the inverse chart at `x` of a small rectilinear simplex around the chart image
of `x`. -/
theorem exists_isSimplexImmersion_isClosedEmbedding_range_mem_nhds [FiniteDimensional ℝ E]
    [T2Space M] [IsManifold I n M] [IsManifold I 1 M] {x : M} (hx : I.IsInteriorPoint x)
    (hσ : σ.card = finrank ℝ E + 1) {s : Set M} (hs : s ∈ 𝓝 x) :
    ∃ g : StandardSimplex σ → M,
      IsSimplexImmersion I n g ∧ IsClosedEmbedding g ∧ range g ∈ 𝓝 x ∧ range g ⊆ s := by
  -- An affine basis of `E`, indexed by `σ`, whose closed simplex lies in the chart target and
  -- contains the chart image of `x` in its interior.
  obtain ⟨b₀, hbx, hbt⟩ := exists_mem_interior_convexHull_affineBasis
    (Filter.inter_mem
      (mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hx))
      (extChartAt_preimage_mem_nhds hs))
  let b : AffineBasis σ ℝ E := b₀.reindex (Fintype.equivOfCardEq (by simp [hσ]))
  have hb : range b = range b₀ := by
    rw [AffineBasis.coe_reindex, EquivLike.range_comp]
  rw [← hb] at hbx hbt
  obtain ⟨g, hg, hgc, hgx, hgb⟩ := b.exists_isSimplexImmersion_isClosedEmbedding_range_mem_nhds
    (n := n) (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hbx)) fun _ hz => (hbt hz).1
  refine ⟨g, hg, hgc, hgx, ?_⟩
  rw [hgb, image_subset_iff]
  exact fun _ hz => (hbt hz).2

end ModelWithCorners.IsInteriorPoint

namespace TauCeti

/-- **Embedded simplices on manifolds modelled on a half-space.** Let `M` be a Hausdorff `Cⁿ`
manifold whose model `I` has range a closed half-space `{y | c ≤ ℓ y}` of a finite-dimensional
space `E`, such as Mathlib's `𝓡∂ n`, or the whole of `E` for `ℓ = 0` and `c = 0`. Every point `x`
of `M`, in its interior or on its boundary, has a neighbourhood which is the image of a closed
embedding of a simplex with `finrank ℝ E + 1` vertices that is a `Cⁿ` immersion of the simplex. It
can be chosen inside any prescribed neighbourhood `s` of `x`. The simplex is the image under the
inverse chart at `x` of a small rectilinear simplex in the half-space which is a neighbourhood of
the chart image of `x` relative to the half-space
(`TauCeti.exists_convexHull_affineBasis_mem_nhdsWithin_setOf_le`). -/
theorem exists_isSimplexImmersion_isClosedEmbedding_range_mem_nhds_of_range_eq
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I n M] [IsManifold I 1 M]
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hI : range I = {y | c ≤ ℓ y}) (hσ : σ.card = finrank ℝ E + 1)
    (x : M) {s : Set M} (hs : s ∈ 𝓝 x) :
    ∃ g : StandardSimplex σ → M,
      IsSimplexImmersion I n g ∧ IsClosedEmbedding g ∧ range g ∈ 𝓝 x ∧ range g ⊆ s := by
  -- The points of the chart target sent into `s` form a neighbourhood relative to the range.
  have hT : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s ∈
      𝓝[range I] extChartAt I x x := by
    refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    rwa [← Filter.mem_map, map_extChartAt_symm_nhdsWithin_range]
  obtain ⟨t, ht, htT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hT
  have hxI : extChartAt I x x ∈ {y | c ≤ ℓ y} :=
    hI ▸ extChartAt_target_subset_range x (mem_extChartAt_target x)
  obtain ⟨b₀, hbx, hbt⟩ := exists_convexHull_affineBasis_mem_nhdsWithin_setOf_le hxI ht
  let b : AffineBasis σ ℝ E := b₀.reindex (Fintype.equivOfCardEq (by simp [hσ]))
  have hb : range b = range b₀ := by
    rw [AffineBasis.coe_reindex, EquivLike.range_comp]
  rw [← hb, ← hI] at hbx hbt
  obtain ⟨g, hg, hgc, hgx, hgb⟩ := b.exists_isSimplexImmersion_isClosedEmbedding_range_mem_nhds
    (n := n) hbx fun _ hz => (htT (hbt hz)).1
  refine ⟨g, hg, hgc, hgx, ?_⟩
  rw [hgb, image_subset_iff]
  exact fun _ hz => (htT (hbt hz)).2

end TauCeti

namespace IsCompact

/-- A compact set `K`, each point of which has arbitrarily small neighbourhoods which are images of
closed embeddings of a simplex that are `Cⁿ` immersions of the simplex, has a finite cover by
interiors of such images. The simplex at each selected point lies in its prescribed neighbourhood.
No compatibility between different simplices is assumed or asserted. -/
theorem exists_finite_isSimplexImmersion_cover_of_forall_mem_nhds {K : Set M} (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∀ s ∈ 𝓝 x, ∃ g : StandardSimplex σ → M,
      TauCeti.IsSimplexImmersion I n g ∧ IsClosedEmbedding g ∧ range g ∈ 𝓝 x ∧ range g ⊆ s)
    (U : M → Set M) (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ t : Finset K, ∃ g : t → StandardSimplex σ → M,
      (∀ x, TauCeti.IsSimplexImmersion I n (g x) ∧ IsClosedEmbedding (g x) ∧
        range (g x) ∈ 𝓝 (x.val : K).val ∧ range (g x) ⊆ U (x.val : K).val) ∧
      K ⊆ ⋃ x, interior (range (g x)) := by
  classical
  have hlocal (x : K) := hloc x x.property _ (hU x x.property)
  choose f hf hc hn hs using hlocal
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => interior (range (f x)))
    (fun _ => isOpen_interior) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hn ⟨x, hx⟩)⟩)
  refine ⟨t, fun x => f x.val, fun x => ⟨hf _, hc _, hn _, hs _⟩, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

/-- A compact set of interior points has a finite cover by interiors of closed embeddings of
top-dimensional simplices which are `Cⁿ` immersions of the simplex. The simplex at each
selected point lies in its prescribed neighbourhood. No
compatibility between different simplices is assumed or asserted. This supplies the finite
local cover used before fitting simplices together in a smooth triangulation. -/
theorem exists_finite_isSimplexImmersion_cover [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I n M] [IsManifold I 1 M] {K : Set M} (hK : IsCompact K)
    (hI : ∀ x ∈ K, I.IsInteriorPoint x) (hσ : σ.card = finrank ℝ E + 1)
    (U : M → Set M) (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ t : Finset K, ∃ g : t → StandardSimplex σ → M,
      (∀ x, TauCeti.IsSimplexImmersion I n (g x) ∧ IsClosedEmbedding (g x) ∧
        range (g x) ∈ 𝓝 (x.val : K).val ∧ range (g x) ⊆ U (x.val : K).val) ∧
      K ⊆ ⋃ x, interior (range (g x)) :=
  hK.exists_finite_isSimplexImmersion_cover_of_forall_mem_nhds
    (fun x hx _ hs => (hI x hx).exists_isSimplexImmersion_isClosedEmbedding_range_mem_nhds hσ hs)
    U hU

/-- On a manifold whose model has range a closed half-space, such as a manifold with boundary
modelled on Mathlib's `𝓡∂ n`, every compact set has a finite cover by interiors of closed
embeddings of top-dimensional simplices which are `Cⁿ` immersions of the simplex, boundary points
included. The simplex at each selected point lies in its prescribed neighbourhood. No
compatibility between different simplices is assumed or asserted. -/
theorem exists_finite_isSimplexImmersion_cover_of_range_eq [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I n M] [IsManifold I 1 M] {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    (hI : range I = {y | c ≤ ℓ y}) {K : Set M} (hK : IsCompact K)
    (hσ : σ.card = finrank ℝ E + 1) (U : M → Set M) (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ t : Finset K, ∃ g : t → StandardSimplex σ → M,
      (∀ x, TauCeti.IsSimplexImmersion I n (g x) ∧ IsClosedEmbedding (g x) ∧
        range (g x) ∈ 𝓝 (x.val : K).val ∧ range (g x) ⊆ U (x.val : K).val) ∧
      K ⊆ ⋃ x, interior (range (g x)) :=
  hK.exists_finite_isSimplexImmersion_cover_of_forall_mem_nhds
    (fun x _ _ hs =>
      TauCeti.exists_isSimplexImmersion_isClosedEmbedding_range_mem_nhds_of_range_eq hI hσ x hs)
    U hU

end IsCompact
