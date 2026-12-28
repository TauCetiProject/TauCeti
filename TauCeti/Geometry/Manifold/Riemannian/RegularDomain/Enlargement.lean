/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.NormalizedDefiningFunction
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet.Stability

/-!
# Slight enlargements of regular domains

For an inward normal tube around the boundary of `{f ≤ a}`, let `ρ` be a normalized defining
function agreeing with the signed distance on the inner tube of radius `b`. The enlargement
`{ρ ≥ -δ}` adds exactly the normal strip of heights in `[-δ, 0)` when `0 < δ < min b 1`.
The cutoff away from the tube matters here, since an arbitrary defining function could approach
zero at infinity.

* `TauCeti.Manifold.IsNormalizedDefiningFunction.preimage_singleton_neg_eq_image` identifies the new
  level with the parallel hypersurface.
* `TauCeti.Manifold.IsNormalizedDefiningFunction.isCompact_enlargement` gives compactness
  when the original domain is compact.
* `TauCeti.Manifold.IsNormalizedDefiningFunction.exists_isStrictlyConvexBoundary_enlargement`
  gives a uniform range of strictly convex enlargements for a compact strictly convex boundary.
  These put the original domain in the interior, allowing exit times to be studied away from
  glancing vectors of the larger domain.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), proof of Proposition 3.3.1.
-/

public section

open Bundle Filter Function Manifold Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.IsNormalizedDefiningFunction

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {i : M → N} {ν : (x : M) → TangentSpace J (i x)} {ε : M → ℝ}
  {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞}
  {f ρ : N → ℝ} {a b δ : ℝ} {W : Set N}

variable (hρ : IsNormalizedDefiningFunction f a c W ρ) (h : IsNormalTube i ν ε c)
  (hb : ∀ x, b ≤ ε x) (hW : riemannianExpAlong J i ν '' {p | |p.2| < b} ⊆ W)

variable [J.Boundaryless] [T2Space N]
  (hf : MDifferentiable J 𝓘(ℝ) f) (hi : range i = f ⁻¹' {a})
  (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0)

include hρ h hf hi hν in
/-- Every positive enlargement contains the original domain in its interior. -/
theorem subset_interior_enlargement (hδ : 0 < δ) :
    {y | f y ≤ a} ⊆ interior {y | -δ ≤ ρ y} :=
  fun _ hy ↦ lt_subset_interior_le continuous_const hρ.contMDiff.continuous
    ((neg_lt_zero.mpr hδ).trans_le ((hρ.nonneg_iff h hf hi hν).2 hy))

include hρ h hf hi hν in
private theorem exists_height_of_mem_enlargement (hδ : δ < 1) {y : N}
    (hy : a < f y) (hyδ : -δ ≤ ρ y) :
    ∃ p ∈ univ ×ˢ Ico (-δ) 0, riemannianExpAlong J i ν p = y := by
  obtain ⟨hyc, hr⟩ := hρ.neg_le_coordinate hδ hy hyδ
  have hn := not_le.mpr hy
  rw [← h.coordinate_nonneg_iff hf hi hν hyc] at hn
  obtain ⟨p, hp, rfl⟩ := h.exists_eq_riemannianExpAlong hyc
  rw [h.coordinate_riemannianExpAlong hp] at hr hn
  exact ⟨p, ⟨mem_univ _, hr, not_le.mp hn⟩, rfl⟩

include hρ h hb hW hf hi hν

/-- The enlargement adds exactly the outer half-open strip of width `δ`. -/
theorem enlargement_eq_union_image (hpos : 0 ≤ δ) (hδ : δ < min b 1) :
    {y | -δ ≤ ρ y} = {y | f y ≤ a} ∪ riemannianExpAlong J i ν '' (univ ×ˢ Ico (-δ) 0) := by
  have hd := lt_min_iff.mp hδ
  ext y
  constructor
  · intro hy
    exact or_iff_not_imp_left.mpr fun ha ↦
      hρ.exists_height_of_mem_enlargement h hf hi hν hd.2 (lt_of_not_ge ha) hy
  · rintro (hy | ⟨p, ⟨-, hp, hn⟩, rfl⟩)
    · exact le_trans (neg_nonpos.mpr hpos) ((hρ.nonneg_iff h hf hi hν).2 hy)
    · have hpb : |p.2| < b := by rw [abs_of_neg hn]; linarith [hd.1]
      have hpc : p ∈ c.source := h.mem_source_iff.mpr (hpb.trans_le (hb p.1))
      exact hp.trans_eq (hρ.apply_riemannianExpAlong h hpc (hW ⟨p, hpb, rfl⟩)).symm

/-- The level `ρ = -δ` is the parallel hypersurface at outward distance parameter `δ`. -/
theorem preimage_singleton_neg_eq_image (hpos : 0 < δ) (hδ : δ < min b 1) :
    ρ ⁻¹' {-δ} = riemannianExpAlong J i ν '' (univ ×ˢ {-δ}) := by
  have hd := lt_min_iff.mp hδ
  ext y
  rw [mem_preimage, mem_singleton_iff]
  constructor
  · intro hy
    have ha := (hρ.neg_iff h hf hi hν).mp (hy.trans_lt (neg_lt_zero.mpr hpos))
    obtain ⟨p, ⟨-, hp, hn⟩, rfl⟩ :=
      hρ.exists_height_of_mem_enlargement h hf hi hν hd.2 ha hy.ge
    have hpb : |p.2| < b := by rw [abs_of_neg hn]; linarith [hd.1]
    have hpc : p ∈ c.source := h.mem_source_iff.mpr (hpb.trans_le (hb p.1))
    have he := hρ.apply_riemannianExpAlong h hpc (hW ⟨p, hpb, rfl⟩)
    exact ⟨p, ⟨mem_univ _, he.symm.trans hy⟩, rfl⟩
  · rintro ⟨⟨x, r⟩, ⟨-, rfl⟩, rfl⟩
    have ht : |-δ| < b := by simpa [abs_of_pos hpos] using hd.1
    have hp : (x, -δ) ∈ c.source := h.mem_source_iff.mpr (ht.trans_le (hb x))
    exact hρ.apply_riemannianExpAlong h hp (hW ⟨(x, -δ), ht, rfl⟩)

/-- The level at height `-δ` is regular throughout the allowed range of positive widths,
independently of convexity or compactness. -/
theorem isRegularValue_enlargement (hpos : 0 < δ) (hδ : δ < min b 1) :
    IsRegularValue J 𝓘(ℝ) ρ (-δ) := by
  refine isRegularValue_iff.mpr fun y hy ↦ isRegularPoint_iff_mvfderiv_ne_zero.mpr ?_
  have hym : y ∈ ρ ⁻¹' {-δ} := hy
  rw [hρ.preimage_singleton_neg_eq_image h hb hW hf hi hν hpos hδ] at hym
  obtain ⟨⟨x, t⟩, ⟨-, rfl⟩, rfl⟩ := hym
  have ht : |-δ| < b := by simpa [abs_of_pos hpos] using (lt_min_iff.mp hδ).1
  have hp : (x, -δ) ∈ c.source := h.mem_source_iff.mpr (ht.trans_le (hb x))
  have ho := h.isOpen_image (S := {p | |p.2| < b})
    (isOpen_lt continuous_snd.abs continuous_const)
    fun p hpb ↦ h.mem_source_iff.mpr (lt_of_lt_of_le hpb (hb p.1))
  have he := hρ.eqOn.eventuallyEq_of_mem
    (mem_of_superset (ho.mem_nhds ⟨(x, -δ), ht, rfl⟩) hW)
  rw [he.mvfderiv_eq]
  intro hz
  have hd := NormalCollar.mvfderiv_coordinate_mfderiv (by simp) h.eqOn hp (0, 1)
  simp [hz] at hd

omit hb hW in
/-- If the domain `{f ≤ a}` is compact, then the enlargement `{ρ ≥ -δ}` is compact whenever
`δ < 1` and `δ < ε x` for every `x`. The defining function need not agree with the signed
distance throughout the added strip. -/
theorem isCompact_enlargement (hD : IsCompact {y | f y ≤ a}) (hδ : δ < 1)
    (hδε : ∀ x, δ < ε x) : IsCompact {y | -δ ≤ ρ y} := by
  have hc : IsCompact (range i) := by
    rw [hi]
    exact hD.of_isClosed_subset (isClosed_singleton.preimage hf.continuous)
      fun _ hy ↦ le_of_eq (mem_singleton_iff.mp hy)
  have : CompactSpace M :=
    isCompact_univ_iff.mp (h.isEmbedding.isCompact_iff.mpr (by simpa using hc))
  have ht := h.isCompact_image continuous_const hδε
  refine (hD.union ht).of_isClosed_subset
    (isClosed_le continuous_const hρ.contMDiff.continuous) fun y hy ↦ ?_
  refine or_iff_not_imp_left.mpr fun ha ↦ ?_
  obtain ⟨p, ⟨-, hp, hn⟩, rfl⟩ :=
    hρ.exists_height_of_mem_enlargement h hf hi hν hδ (lt_of_not_ge ha) hy
  exact ⟨p, abs_le.mpr ⟨hp, by linarith⟩, rfl⟩

omit [J.Boundaryless] [T2Space N] hρ hb hW hf hi hν in
private theorem eventually_parallel [CompactSpace M]
    (hs : IsStrictlyConcaveLevelSetOn J (-ρ) (range i)) (hr : ContMDiff J 𝓘(ℝ) 2 (-ρ)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set M),
      IsStrictlyConcaveLevelSetAt J (-ρ) (riemannianExpAlong J i ν (x, r)) := by
  refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
  have hp := h.mk_zero_mem_source x
  have he := (c.contMDiffOn_toFun.continuousOn.congr h.eqOn.symm).continuousAt
    (c.open_source.mem_nhds hp)
  have ht : Tendsto (fun p : ℝ × M ↦ riemannianExpAlong J i ν (p.2, p.1))
      (𝓝 (0, x)) (𝓝 (i x)) := by
    simpa [Function.comp_def, Prod.swap] using he.tendsto.comp
      (continuous_swap.tendsto (0, x))
  exact ht.eventually ((hs.isStrictlyConcaveLevelSetAt (mem_range_self x)).eventually (hr _))

omit hf

variable [BoundarylessManifold I M] {n : ℕ} (hs : ContMDiff J 𝓘(ℝ) ∞ f)
  (hreg : IsRegularValue J 𝓘(ℝ) f a) (hn : finrank ℝ V = n + 1)

include hs hreg hn

private theorem concave_on_range (hpos : 0 < b)
    (hconv :
      letI := scalarRegularSublevelChartedSpace (hs.of_le ENat.LEInfty.out) hreg hn
      haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hs
      letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(scalarRegularSublevelMetric hs hreg hn).toRiemannianMetric⟩
      haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hs hreg hn
      IsStrictlyConvexBoundary n {x | f x ≤ a}) :
    IsStrictlyConcaveLevelSetOn J (-ρ) (range i) := by
  let := scalarRegularSublevelChartedSpace (hs.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hs
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hs hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hs hreg hn
  let U := riemannianExpAlong J i ν '' {p | |p.2| < b}
  have ho : IsOpen U := h.isOpen_image (isOpen_lt continuous_snd.abs continuous_const)
    fun p hp ↦ h.mem_source_iff.mpr (lt_of_lt_of_le hp (hb p.1))
  have hu : range i ⊆ U := range_subset_iff.mpr fun x ↦
    ⟨(x, 0), by simpa using hpos, riemannianExpAlong_mk_zero x⟩
  have hr : IsNormalizedDefiningFunction f a c U ρ :=
    { hρ with subset_target := hW.trans hρ.subset_target, eqOn := hρ.eqOn.mono hW }
  have hd := hr.isBoundaryDefiningFunctionOn hs hreg hn h hi hν ho hu
  refine isStrictlyConcaveLevelSetOn_iff.mpr fun y hy ↦ ?_
  have hya : f y = a := hi.subset hy
  let z : {x | f x ≤ a} := ⟨y, hya.le⟩
  have hz : z ∈ (𝓡∂ (n + 1)).boundary {x | f x ≤ a} := by
    rw [boundary_scalarRegularSublevel hreg hn ENat.LEInfty.out hs]
    exact hya
  exact (hd.isStrictlyConvexAt_iff_isStrictlyConcaveLevelSetAt (ρ := ρ) (q := ⟨z, hz⟩)
    (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hs hreg hn) (mem_univ _)
    (hρ.contMDiff.of_le (by simp) _)).mp (isStrictlyConvexBoundary_iff.mp hconv _)

/-- **Strict convexity of slight enlargements.** Suppose the regular sublevel `{f ≤ a}` has
compact strictly convex boundary, parametrized by `i` with inward normal `ν`. If `ρ` agrees
with the normal coordinate throughout the inner tube of radius `b > 0`, then all sufficiently
small positive `δ` give regular sublevels `{-ρ ≤ δ}` with strictly convex boundary, for the
metric pulled back from the ambient manifold. The boundary level is described by
`preimage_singleton_neg_eq_image`. -/
theorem exists_isStrictlyConvexBoundary_enlargement [CompactSpace M] (hpos : 0 < b)
    (hconv :
      letI := scalarRegularSublevelChartedSpace (hs.of_le ENat.LEInfty.out) hreg hn
      haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hs
      letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(scalarRegularSublevelMetric hs hreg hn).toRiemannianMetric⟩
      haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hs hreg hn
      IsStrictlyConvexBoundary n {x | f x ≤ a}) :
    ∃ δ₀ ∈ Ioo 0 (min b 1), ∀ δ ∈ Ioc 0 δ₀,
      ∃ hr : IsRegularValue J 𝓘(ℝ) (-ρ) δ,
        letI := scalarRegularSublevelChartedSpace (hρ.contMDiff.neg.of_le ENat.LEInfty.out) hr hn
        haveI := isManifold_scalarRegularSublevel hr hn ENat.LEInfty.out hρ.contMDiff.neg
        letI : RiemannianBundle (fun x : {x | (-ρ) x ≤ δ} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
          ⟨(scalarRegularSublevelMetric hρ.contMDiff.neg hr hn).toRiemannianMetric⟩
        haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hρ.contMDiff.neg hr hn
        IsStrictlyConvexBoundary n {x | (-ρ) x ≤ δ} := by
  have hc := hρ.concave_on_range h hb hW hi hν hs hreg hn hpos hconv
  have he := eventually_parallel h hc (hρ.contMDiff.neg.of_le (by simp))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hr (lt_min hpos one_pos))
  have hdb := (lt_min_iff.mp hd').2
  refine ⟨d, ⟨hd, hdb⟩, fun δ hδ ↦ ?_⟩
  have hlevel : ∀ y, (-ρ) y = δ → IsStrictlyConcaveLevelSetAt J (-ρ) y := by
    intro y hy
    have hym : y ∈ ρ ⁻¹' {-δ} := neg_eq_iff_eq_neg.mp hy
    rw [hρ.preimage_singleton_neg_eq_image h hb hW (hs.mdifferentiable (by simp)) hi hν hδ.1
      (hδ.2.trans_lt hdb)] at hym
    obtain ⟨⟨x, t⟩, ⟨-, rfl⟩, rfl⟩ := hym
    have hmem : -δ ∈ Metric.closedBall (0 : ℝ) r := by
      simpa [Real.norm_eq_abs, abs_of_pos hδ.1] using hδ.2.trans (lt_min_iff.mp hd').1.le
    exact hball hmem x (mem_univ _)
  have hr' : IsRegularValue J 𝓘(ℝ) (-ρ) δ := isRegularValue_neg_iff.mpr
    (hρ.isRegularValue_enlargement h hb hW (hs.mdifferentiable (by simp)) hi hν hδ.1
      (hδ.2.trans_lt hdb))
  refine ⟨hr', ?_⟩
  let := scalarRegularSublevelChartedSpace (hρ.contMDiff.neg.of_le ENat.LEInfty.out) hr' hn
  have := isManifold_scalarRegularSublevel hr' hn ENat.LEInfty.out hρ.contMDiff.neg
  let : RiemannianBundle (fun x : {x | (-ρ) x ≤ δ} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hρ.contMDiff.neg hr' hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hρ.contMDiff.neg hr' hn
  refine isStrictlyConvexBoundary_iff.mpr fun q ↦
    (isStrictlyConvexAt_scalarRegularSublevel_iff hρ.contMDiff.neg hr' hn q).mpr (hlevel _ ?_)
  exact (boundary_scalarRegularSublevel hr' hn ENat.LEInfty.out hρ.contMDiff.neg).subset q.property

end TauCeti.Manifold.IsNormalizedDefiningFunction
