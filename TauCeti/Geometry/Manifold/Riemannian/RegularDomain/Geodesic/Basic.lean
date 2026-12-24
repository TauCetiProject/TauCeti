/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Outward
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Basic
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean

/-!
# Geodesics of a regular sublevel

Let `(N, g)` be a boundaryless smooth manifold modelled on a real space `E` of dimension `n + 1`,
with a smooth Riemannian metric, and let `D = {f ≤ a}` be the sublevel at a regular value `a` of a
smooth function `f : N → ℝ`, a Riemannian manifold with boundary for the pulled-back metric
`TauCeti.scalarRegularSublevelMetric`. Geodesics of `D` are defined intrinsically, with the
Levi-Civita connection of `D` at its boundary points. This file shows that they are exactly the
geodesics of `N` that stay in `D`, read through the inclusion `j : D → N`:

* `TauCeti.isGeodesicCurveOn_subtypeVal_comp_scalarRegularSublevel_iff`: a curve `γ` in `D` is a
  geodesic of `D` on a parameter set `s` iff `j ∘ γ` is a geodesic of `N` on `s`, and
  `TauCeti.isGeodesicCurveOnFrom_subtypeVal_comp_scalarRegularSublevel_iff` matches the initial
  data `(p, v)` with `(j p, dj v)`;
* `TauCeti.exists_isGeodesicCurveOnFrom_scalarRegularSublevel_of_mapsTo`: a geodesic of `N` that
  stays in `D` on `s` is `j ∘ γ` there for a geodesic `γ` of `D`.

The direction from `N` to `D` uses that a curve in `D` is `C²` as soon as its image in `N` is
(`TauCeti.contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff`), also where it meets the level
`f⁻¹(a)`. Consequences for `D`, from the theory of geodesics of `N`:

* `TauCeti.eqOn_inter_of_isGeodesicCurveOnFrom_scalarRegularSublevel`: two geodesics of `D` with the
  same initial data agree on the intersection of their preconnected parameter sets;
* `TauCeti.exists_isGeodesicCurveOnFrom_Ioo_scalarRegularSublevel`: from a point of the interior
  `{f < a}` there is a geodesic of `D` with any initial velocity on an open interval about `0`;
* `TauCeti.exists_isGeodesicCurveOnFrom_Ico_scalarRegularSublevel_of_isOutwardPointing_neg`: from a
  boundary point with an inward velocity there is a geodesic of `D` on some `[0, ε)`, `ε > 0`;
* `TauCeti.not_isGeodesicCurveOnFrom_Ico_scalarRegularSublevel_of_isOutwardPointing`: from a
  boundary point with an outward velocity there is none on any `[0, ε)`.

When `N` is a real inner product space with its flat metric, whose geodesics are the affine lines,
a curve `γ` in `D` on a preconnected parameter set `s` with unique derivatives containing `0` is a
geodesic of `D` with initial data `(p, v)` iff `j (γ t) = p + t • dj v` for `t ∈ s`
(`TauCeti.isGeodesicCurveOnFrom_scalarRegularSublevel_iff_eqOn_add_smul`).

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Section 3.1.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 5 (geodesics) and Chapter 2 (Riemannian manifolds with boundary).
-/

public section

open Bundle Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable {n : ℕ} {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]
  {f : N → ℝ} {a : ℝ}

variable (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : IsRegularValue I 𝓘(ℝ) f a)
  (hn : finrank ℝ E = n + 1)

/-- **Geodesics of a regular sublevel.** A curve `γ` in the regular sublevel `D = {f ≤ a}`, with
the pulled-back metric, is a geodesic of `D` on a parameter set `s` exactly when `j ∘ γ` is a
geodesic of `N` on `s`, where `j : D → N` is the inclusion. This includes the parameters at which
`γ` meets the level `f⁻¹(a)`, the boundary of `D`. -/
theorem isGeodesicCurveOn_subtypeVal_comp_scalarRegularSublevel_iff {γ : ℝ → {x | f x ≤ a}}
    {s : Set ℝ} :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    Manifold.IsGeodesicCurveOn I (Subtype.val ∘ γ) s ↔
      Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  have hj := isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn
  refine ⟨fun h ↦ ?_, hj.isGeodesicCurveOn_comp⟩
  exact (hj.isGeodesicCurveOn_comp_iff ((contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff
    hreg hn ENat.LEInfty.out hf (by simp)).1 h.contMDiffOn)).1 h

/-- **Geodesics of a regular sublevel with initial data.** A curve `γ` in the regular sublevel
`D = {f ≤ a}`, with the pulled-back metric, is a geodesic of `D` on `s` with initial data `(p, v)`
exactly when `j ∘ γ` is a geodesic of `N` on `s` with initial data `(j p, dj v)`, where
`j : D → N` is the inclusion. -/
theorem isGeodesicCurveOnFrom_subtypeVal_comp_scalarRegularSublevel_iff {γ : ℝ → {x | f x ≤ a}}
    {s : Set ℝ} {p : {x | f x ≤ a}}
    {v : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace (𝓡∂ (n + 1)) p} :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    Manifold.IsGeodesicCurveOnFrom I (Subtype.val ∘ γ) s p
        (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) p v) ↔
      Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s p v := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  have hj := isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn
  refine ⟨fun h ↦ ?_, hj.isGeodesicCurveOnFrom_comp⟩
  exact (hj.isGeodesicCurveOnFrom_comp_iff ((contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff
    hreg hn ENat.LEInfty.out hf (by simp)).1 h.isGeodesicCurveOn.contMDiffOn)
    (Subtype.val_injective h.base_eq)).1 h

/-- **Ambient geodesics in a regular sublevel.** A geodesic `c` of `N` on a parameter set `s`, with
initial data `(j p, dj v)`, which stays in the regular sublevel `D = {f ≤ a}` on `s` is `j ∘ γ` on
`s` for a geodesic `γ` of `D` with initial data `(p, v)`, where `j : D → N` is the inclusion and
`D` carries the pulled-back metric. -/
theorem exists_isGeodesicCurveOnFrom_scalarRegularSublevel_of_mapsTo {c : ℝ → N} {s : Set ℝ}
    {p : {x | f x ≤ a}}
    {v : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace (𝓡∂ (n + 1)) p}
    (hc : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      Manifold.IsGeodesicCurveOnFrom I c s p
        (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) p v))
    (hcs : MapsTo c s {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    ∃ γ : ℝ → {x | f x ≤ a}, EqOn (Subtype.val ∘ γ) c s ∧
      Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s p v := by
  let γ : ℝ → {x | f x ≤ a} := fun t ↦ if h : f (c t) ≤ a then ⟨c t, h⟩ else p
  have hγ : EqOn (Subtype.val ∘ γ) c s := fun t ht ↦ by
    simp [γ, show f (c t) ≤ a from hcs ht]
  exact ⟨γ, hγ,
    (isGeodesicCurveOnFrom_subtypeVal_comp_scalarRegularSublevel_iff hf hreg hn).1 (hc.congr hγ)⟩

/-- **Uniqueness of geodesics of a regular sublevel.** Two geodesics of the regular sublevel
`D = {f ≤ a}`, with the pulled-back metric, with the same initial data agree on the intersection
of their parameter sets, provided both are preconnected. -/
theorem eqOn_inter_of_isGeodesicCurveOnFrom_scalarRegularSublevel [T2Space N]
    {γ γ' : ℝ → {x | f x ≤ a}} {s s' : Set ℝ} {p : {x | f x ≤ a}}
    {v : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace (𝓡∂ (n + 1)) p} :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s p v →
      Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ' s' p v → IsPreconnected s →
        IsPreconnected s' → EqOn γ γ' (s ∩ s') := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  have hj := isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn
  intro hγ hγ' hs hs' t ht
  -- Both images in `N` are the maximal geodesic of `N` with initial data `(j p, dj v)`.
  exact Subtype.val_injective
    (((hj.isGeodesicCurveOnFrom_comp hγ).eqOn_maximalGeodesic_of_isPreconnected hs ht.1).symm.trans
      ((hj.isGeodesicCurveOnFrom_comp hγ').eqOn_maximalGeodesic_of_isPreconnected hs' ht.2))

/-- **Geodesics from interior points of a regular sublevel.** From a point `p` of the interior
`{f < a}` of the regular sublevel `D = {f ≤ a}`, with the pulled-back metric, there is a geodesic
of `D` with initial data `(p, v)` on an open interval about `0`, for every tangent vector `v`. -/
theorem exists_isGeodesicCurveOnFrom_Ioo_scalarRegularSublevel [T2Space N] {p : {x | f x ≤ a}}
    (hp : f p < a)
    (v : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace (𝓡∂ (n + 1)) p) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    ∃ ε > 0, ∃ γ : ℝ → {x | f x ≤ a},
      Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ (Ioo (-ε) ε) p v := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  set w := mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) p v
  set c := Manifold.maximalGeodesic I N p w
  have hc := Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := N) p w
  have hJ : Manifold.geodesicInterval I N p w ∈ 𝓝 0 :=
    Manifold.isOpen_geodesicInterval.mem_nhds Manifold.zero_mem_geodesicInterval
  -- Near `0`, the maximal geodesic of `N` stays in the open set `{f < a}`.
  have hfc : ∀ᶠ t in 𝓝 0, f (c t) < a :=
    ((hf.continuous.continuousAt.comp
      (hc.isGeodesicCurveOn.contMDiffOn.continuousOn.continuousAt hJ)).eventually
        (gt_mem_nhds (by simpa [c] using hp)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hfc.and hJ)
  have hsub : Ioo (-ε) ε ⊆ Metric.ball 0 ε := by simp [Real.ball_eq_Ioo]
  obtain ⟨γ, -, hγ⟩ := exists_isGeodesicCurveOnFrom_scalarRegularSublevel_of_mapsTo hf hreg hn
    (hc.mono (uniqueDiffOn_Ioo _ _) (fun t ht ↦ (hball t (hsub ht)).2) ⟨by linarith, hε⟩)
    fun t ht ↦ (hball t (hsub ht)).1.le
  exact ⟨ε, hε, γ, hγ⟩

/-- **Geodesics entering a regular sublevel.** From a point `p` of the level `f⁻¹(a)` with an
inward tangent vector `v` (that is, `-v` points outward) there is a geodesic of the regular
sublevel `D = {f ≤ a}`, with the pulled-back metric, with initial data `(p, v)` on `[0, ε)` for
some `ε > 0`. -/
theorem exists_isGeodesicCurveOnFrom_Ico_scalarRegularSublevel_of_isOutwardPointing_neg
    [T2Space N] {p : {x | f x ≤ a}}
    {v : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace (𝓡∂ (n + 1)) p}
    (hv : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      IsOutwardPointing p (-v)) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    ∃ ε > 0, ∃ γ : ℝ → {x | f x ≤ a},
      Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ (Ico 0 ε) p v := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  set w := mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) p v
  obtain ⟨hpa, hpos⟩ := eq_and_pos_mvfderiv_of_isOutwardPointing_scalarRegularSublevel
    (hf.of_le ENat.LEInfty.out) hn hreg hv
  have hneg : mvfderiv I f p w < 0 := by
    rw [map_neg, map_neg] at hpos
    exact neg_pos.1 hpos
  set c := Manifold.maximalGeodesic I N p w
  have hc := Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := N) p w
  have hJ : Manifold.geodesicInterval I N p w ∈ 𝓝 0 :=
    Manifold.isOpen_geodesicInterval.mem_nhds Manifold.zero_mem_geodesicInterval
  -- Along the maximal geodesic of `N`, `f` decreases from the value `a` right after `0`.
  have hd : HasDerivAt (f ∘ c) (mvfderiv I f p w) 0 := by
    have h := Manifold.hasDerivAt_comp_curve (hf.mdifferentiableAt (by simp))
      (hc.hasMFDerivAt_zero hJ)
    rwa [Manifold.maximalGeodesic_zero] at h
  have hlt := hd.hasDerivWithinAt.eventually_lt_of_neg hneg
  obtain ⟨ε, hε, hsub⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (hlt.and (nhdsWithin_le_nhds hJ))
  have hmem (t : ℝ) (ht : t ∈ Ico 0 ε) : f (c t) ≤ a ∧ t ∈ Manifold.geodesicInterval I N p w := by
    rcases ht.1.eq_or_lt with rfl | h0
    · refine ⟨?_, Manifold.zero_mem_geodesicInterval⟩
      simp only [c, Manifold.maximalGeodesic_zero]
      exact p.property
    · obtain ⟨h1, h2⟩ := hsub ⟨h0, ht.2⟩
      refine ⟨h1.le.trans ?_, h2⟩
      simp [c, hpa]
  obtain ⟨γ, -, hγ⟩ := exists_isGeodesicCurveOnFrom_scalarRegularSublevel_of_mapsTo hf hreg hn
    (hc.mono (uniqueDiffOn_Ico _ _) (fun t ht ↦ (hmem t ht).2) ⟨le_rfl, hε⟩)
    fun t ht ↦ (hmem t ht).1
  exact ⟨ε, hε, γ, hγ⟩

/-- **No geodesic leaves a regular sublevel outward.** From a point `p` of the level `f⁻¹(a)` with
an outward tangent vector `v` there is no geodesic of the regular sublevel `D = {f ≤ a}`, with the
pulled-back metric, with initial data `(p, v)` on `[0, ε)`, for any `ε`. -/
theorem not_isGeodesicCurveOnFrom_Ico_scalarRegularSublevel_of_isOutwardPointing
    {p : {x | f x ≤ a}}
    {v : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace (𝓡∂ (n + 1)) p}
    (hv : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      IsOutwardPointing p v) (γ : ℝ → {x | f x ≤ a}) (ε : ℝ) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    ¬ Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ (Ico 0 ε) p v := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  have hj := isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn
  intro hγ
  have hε : 0 < ε := hγ.zero_mem.2
  obtain ⟨hpa, hpos⟩ := eq_and_pos_mvfderiv_of_isOutwardPointing_scalarRegularSublevel
    (hf.of_le ENat.LEInfty.out) hn hreg hv
  -- Along `j ∘ γ`, `f` would increase from the value `a` right after `0`, leaving `{f ≤ a}`.
  have hd := Manifold.hasDerivWithinAt_comp_curve (hf.mdifferentiableAt (by simp))
    (hj.isGeodesicCurveOnFrom_comp hγ).hasMFDerivWithinAt_zero
  rw [Function.comp_apply, hγ.base_eq] at hd
  obtain ⟨t, ht, -⟩ := ((HasDerivWithinAt.eventually_nhdsGT_lt_of_pos
    ((HasDerivWithinAt.Ioi_iff_Ioo hε).1 (hd.mono Ioo_subset_Ico_self)) hpos).and
      (Ioo_mem_nhdsGT hε)).exists
  have h0 : ((γ 0 : {x | f x ≤ a}) : N) = p := congrArg Subtype.val hγ.base_eq
  have hγt : f (γ t) ≤ a := (γ t).property
  simp only [Function.comp_apply, h0, hpa] at ht
  linarith

section InnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {a : ℝ}

/-- **Geodesics of a regular sublevel of an inner product space are straight segments.** Let
`D = {f ≤ a}` be a regular sublevel of a real inner product space, with the flat metric pulled back
along the inclusion `j`. On a preconnected parameter set `s` with unique derivatives containing `0`,
a curve `γ` in `D` is a geodesic with initial data `(p, v)` exactly when `j (γ t) = p + t • dj v`
for every `t ∈ s`. -/
theorem isGeodesicCurveOnFrom_scalarRegularSublevel_iff_eqOn_add_smul
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hn : finrank ℝ E = n + 1) {γ : ℝ → {x | f x ≤ a}} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hs' : IsPreconnected s) (h0 : (0 : ℝ) ∈ s) {p : {x | f x ≤ a}}
    {v : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace (𝓡∂ (n + 1)) p} :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s p v ↔
      EqOn (fun t ↦ (γ t : E))
        (fun t ↦ (p : E) + t • NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x | f x ≤ a} → E) p v)) s :=
  (isGeodesicCurveOnFrom_subtypeVal_comp_scalarRegularSublevel_iff hf hreg hn).symm.trans
    (Manifold.isGeodesicCurveOnFrom_iff_eqOn_add_smul hs hs' h0)

end InnerProductSpace

end TauCeti
