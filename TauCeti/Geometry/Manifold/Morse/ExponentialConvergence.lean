/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import TauCeti.Geometry.Manifold.Morse.GradientFlow
-- The estimates use the scalar and normed-space Łojasiewicz bounds, Grönwall's inequality
-- and the length formula only inside proofs.
import TauCeti.Analysis.Calculus.Lojasiewicz
import TauCeti.Analysis.Calculus.Lojasiewicz.Comparison
import TauCeti.Analysis.Calculus.Morse.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.Riemannian.ArcLength.IntegralCurve
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Trajectory
import TauCeti.Topology.Maps.Proper.LocallyCompact
import TauCeti.Topology.Order.Interval.Basic

/-!
# Exponential convergence of a negative gradient trajectory on a manifold

Let `f` be a function on a finite-dimensional `C¹` manifold `M` carrying a continuous Riemannian
metric. Near a nondegenerate critical point `p` of `f`, the **Morse form of Łojasiewicz's
gradient inequality** holds with exponent `1 / 2` and some `lam > 0`:

`lam * |f y - f p| ≤ ‖grad f y‖ ^ 2`

(`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_mgradient_sq`). It is
transported from the normed-space inequality
`TauCeti.IsNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_fderiv_sq` for the coordinate
expression of `f` in the preferred chart at `p`: near `p` the differential of that expression is
bounded by a multiple of the Riemannian length of the gradient
(`TauCeti.Manifold.eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient`), so any
Łojasiewicz inequality in that chart gives one for the gradient
(`TauCeti.exists_mul_abs_sub_le_norm_mgradient_sq_of_fderiv_comp_extChartAt_symm` and
`TauCeti.exists_mul_abs_sub_rpow_le_norm_mgradient_of_fderiv_comp_extChartAt_symm`). The metric
need not be adapted to the chart, nor smooth.

More generally, suppose `c * |f y - f p| ^ θ ≤ ‖grad f y‖` near `p` for some `c > 0` and real
`θ`. At a nearby critical point `q`, the right-hand side vanishes, forcing `f q = f p`. Hence
`f` is constant on every preconnected set of critical points near each of which such an
inequality holds (`IsPreconnected.constant_of_subset_criticalPoints`).

## Convergence to a cluster point

Assume now that `M` is Hausdorff and `C²`, the metric is `C¹` and `f` is `C²`. Let `γ` be the
maximal integral curve of `-grad f` through `x` and `p` a cluster point of `γ t` as `t → ∞`.
**Łojasiewicz's convergence theorem**
(`ContMDiff.tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt`) gives convergence to `p`
if for some `c > 0` and `θ < 1` the following **one-sided** inequality holds near `p`:

`c * (f y - f p) ^ θ ≤ ‖grad f y‖` whenever `f p < f y`.

The inequality need not hold below the limiting energy. The theorem allows a boundary and
requires neither criticality of `p` nor assumptions on the other critical points.

There are two cases for the energy excess `e t = f (γ t) - f p`.

* If the maximal interval misses a nonnegative time, the selected curve eventually equals
  its initial point `x` (`TauCeti.maximalIntegralCurve_eventuallyEq_of_not_Ici_subset`).
  Thus `p = x` and the energy excess, tail length and distance to `p` eventually vanish.
  Earlier values of `f (γ t)` can be below `f p`.
* If the maximal interval contains `[0, ∞)`, monotonicity and the cluster-point hypothesis
  give `e t ≥ 0` for every `t ≥ 0` and `e t → 0`
  (`TauCeti.le_comp_maximalIntegralCurve_neg_mgradient`,
  `TauCeti.tendsto_comp_maximalIntegralCurve_neg_mgradient`).

In the second case, energy decay alone need not control distance to `p`. For instance, the
quadratic form of an indefinite Hessian can vanish on nonzero vectors. Instead we estimate
length. For `0 ≤ a < b`, suppose `γ` stays in the region of the inequality on `(a, b)`.
Since `e' = -‖grad f‖²`, the length of `γ` on `[a, b]` is at most `1 / (c * (1 - θ))` times
the drop of `e ^ (1 - θ)`
(`ContMDiff.pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz`, from the scalar
bound `TauCeti.integral_le_rpow_sub_rpow_of_lojasiewicz`). Once `γ a` is close enough to `p`
with `e a ^ (1 - θ)` sufficiently small, this bound prevents a first exit from the neighbourhood.
Its remaining length tends to zero, so it converges to its cluster point `p`.

## Exponential decay

Suppose `lam * (f y - f p) ≤ ‖grad f y‖ ^ 2` holds near `p` whenever `f p ≤ f y`, for some
`lam > 0`. For example, the Euclidean potential `f(u,v) = u² - v⁴` satisfies this with
`lam = 4` at the origin since `4 (u² - v⁴) ≤ 4 u² + 16 v⁶`. The two-sided inequality fails
along `u = 0`, where the ratio of squared gradient norm to absolute energy difference is
`16 v²` for `v ≠ 0`. Both forms hold at nondegenerate critical points and at points of
Morse–Bott critical submanifolds
(`SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_mul_abs_sub_le_norm_mgradient_sq`).
Taking `θ = 1 / 2` and `c = √lam` gives convergence as above. For a trajectory defined for all
nonnegative times, `e' ≤ -lam * e` once the trajectory stays in that neighbourhood. Grönwall's
inequality then gives exponential decay. In the other case `e` is eventually zero. In both cases
`ContMDiff.exists_sub_le_mul_exp_maximalIntegralCurve_neg_mgradient` gives
`e t ≤ C * exp (-μ * t)` for some `μ, C > 0` and all sufficiently large `t`, as in
`IsIntegralCurveOn.exists_sub_le_mul_exp_atTop`.

For all sufficiently large `t`, the length after `t` and the Riemannian distance from `γ t` to
`p` are bounded by a multiple of `sqrt (e t)`. Thus the distance also has an exponential upper
bound with some positive rate
(`TauCeti.exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`), as in
`IsIntegralCurveOn.exists_norm_sub_le_mul_exp_atTop`. The distance is
`Manifold.riemannianEDist`, the infimum of lengths of `C¹` paths. On a Riemannian manifold in the
sense of `IsRiemannianManifold` it is the ambient extended distance.

## Compact trapping

On a boundaryless manifold, a forward trajectory trapped in a compact set `K` exists for all
nonnegative times and has a critical cluster point in `K`. Suppose the one-sided inequality
holds near each critical point `p` in `K` for `f y > f p`, with `c > 0` and `θ < 1` allowed to
depend on `p`. Then the trajectory converges to a critical point in `K`
(`ContMDiff.exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz`), and with exponent
`1 / 2` it does so exponentially fast, in the namespace `TauCeti`
(`ContMDiff.` +
`exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_of_lojasiewicz`).
This applies when every critical point in `K` is nondegenerate
(`ContMDiff.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`). In
particular every forward negative gradient trajectory of a proper Morse function bounded below
converges exponentially fast to a critical point
(`IsMorse.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`).

## Main results

* `TauCeti.exists_mul_abs_sub_le_norm_mgradient_sq_of_fderiv_comp_extChartAt_symm`: a
  Łojasiewicz inequality with exponent `1/2` in the preferred chart at `p` gives one for the
  Riemannian gradient.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_mgradient_sq`: the
  Łojasiewicz inequality with exponent `1/2` near a nondegenerate critical point, for the
  Riemannian gradient.
* `TauCeti.IsMorse.exists_mul_abs_sub_le_norm_mgradient_sq`: the two-sided square-gradient
  inequality at every point of a Morse function, including noncritical points, on a
  finite-dimensional `C¹` manifold with a continuous metric.
* `TauCeti.exists_mul_abs_sub_rpow_le_norm_mgradient_of_fderiv_comp_extChartAt_symm`: the same
  passage from the preferred chart to the Riemannian gradient for any exponent `θ`.
* `IsPreconnected.constant_of_subset_criticalPoints`: a function is constant on a preconnected set
  of critical points near each of which a Łojasiewicz inequality with `c > 0` holds.

For maximal trajectories take a `C²` function and a `C¹` metric on a finite-dimensional Hausdorff
`C²` manifold. The one-sided power inequality at `p` is required only where `f y > f p`.
Thus a stationary solution is allowed even for `θ = 0`, when `0 ^ θ = 1`. We state the
square-gradient bound for `f y ≥ f p`, since it is automatic at equality.
The two-sided square bound implies the one-sided bound by
`TauCeti.exists_mul_sub_le_norm_mgradient_sq_of_abs`. The cluster-point estimates allow a
boundary and do not require forward existence.

* `ContMDiff.exists_sub_le_mul_exp_maximalIntegralCurve_neg_mgradient`: for a maximal trajectory
  with a cluster point `p` satisfying the square-gradient inequality (exponent `1 / 2`),
  `f (γ t) - f p ≤ C * exp (-μ * t)` for some `μ, C > 0` and all sufficiently large `t`.
* `TauCeti.exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient` and
  `TauCeti.exists_riemannianEDist_le_mul_sqrt_maximalIntegralCurve_neg_mgradient`: under the same
  square-gradient inequality, for all sufficiently large `t` the length after time `t` and the
  Riemannian distance from `γ t` to the limit are bounded by a multiple of the square root of
  the energy excess `f (γ t) - f p`.
* `TauCeti.exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`: such a
  trajectory has an exponential upper bound on the Riemannian distance to its limit for all
  sufficiently large `t`.
* `IsMIntegralCurveOn.pathELength_neg_mgradient_le_of_lojasiewicz` and
  `IsMIntegralCurveOn.pathELength_neg_mgradient_le_rpow`: for a prescribed solution on `(a, b)`
  with `a < b`, assume `f` is differentiable along `γ` there and `f ∘ γ` is continuous on `[a, b]`.
  Put `e t = f (γ t) - c` for `c ≤ f (γ b)`.
  Both theorems assume `c₀ * e t ^ θ ≤ ‖grad f (γ t)‖` for `a < t < b` with
  `c < f (γ t)`, where `c₀ > 0` and `θ < 1`. Monotonicity gives `c ≤ f (γ t)` on `[a, b]`.
  The first bounds the length by the drop of `e ^ (1 - θ)` divided by `c₀ * (1 - θ)`.
  The second gives the simpler bound `e a ^ (1 - θ) / (c₀ * (1 - θ))`.
  For `b ≤ a` the length is zero and `ENNReal.ofReal` truncates negative bounds to zero.
  Both estimates work on finite-dimensional `C¹` manifolds with pointwise metrics, allowing
  boundaries and without a Hausdorff assumption.
  The maximal-trajectory versions for a `C²` potential and a `C¹` metric are
  `ContMDiff.pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz` and
  `ContMDiff.pathELength_maximalIntegralCurve_neg_mgradient_le_rpow`.
* `ContMDiff.eventually_pathELength_maximalIntegralCurve_neg_mgradient_le_rpow` and
  `ContMDiff.eventually_riemannianEDist_maximalIntegralCurve_neg_mgradient_le_rpow`: for a curve
  with a cluster point `p` satisfying the one-sided gradient inequality with `c > 0` and `θ < 1`,
  the tail length after `t` and the distance from `γ t` to `p` are at most
  `(f (γ t) - f p) ^ (1 - θ) / (c * (1 - θ))` for all sufficiently large `t`.
* `ContMDiff.tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt`: Łojasiewicz's convergence
  theorem, a maximal trajectory converges to a cluster point near which a Łojasiewicz inequality
  holds with `c > 0` and `θ < 1`, even if the maximal interval misses a nonnegative time.

The last four results assume `BoundarylessManifold I M`.

* `ContMDiff.exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz`: a forward trajectory
  trapped in a compact set near whose critical points a Łojasiewicz inequality with some
  `c > 0` and `θ < 1` holds converges to one of them.
* `ContMDiff.` +
  `exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_of_lojasiewicz`
  in `TauCeti`: a forward trajectory trapped in a compact set `K` converges exponentially fast
  to a critical point in `K` if the square-gradient inequality (exponent `1 / 2`) holds near
  each critical point in `K`.
* `ContMDiff.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`:
  the same conclusion for a forward trajectory trapped in a compact set `K`, assuming that
  every critical point in `K` is nondegenerate. This implies the square-gradient inequality.
* `IsMorse.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`:
  every forward negative gradient trajectory of a proper Morse function bounded below converges
  exponentially fast to a critical point.

## References

* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, Éditions du CNRS, Paris, 1963, 87--89.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 2.
-/

public section

open Bundle Filter MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

section Lojasiewicz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {p : M}

/-- A two-sided square-gradient inequality gives the one-sided inequality used for forward
convergence. Only points whose energy is at least the limiting energy are relevant. -/
theorem exists_mul_sub_le_norm_mgradient_sq_of_abs
    (h : ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |f y - f p| ≤ ‖mgradient I f y‖ ^ 2) :
    ∃ lam > 0, ∀ᶠ y in 𝓝 p, f p ≤ f y → lam * (f y - f p) ≤ ‖mgradient I f y‖ ^ 2 := by
  obtain ⟨lam, hlam, hU⟩ := h
  exact ⟨lam, hlam, hU.mono fun y hy hle ↦ by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hy⟩

-- A square-gradient inequality gives the exponent 1/2 in the convergence theorem.
private theorem exists_lojasiewicz_of_sq
    (hloj : ∃ lam > 0, ∀ᶠ y in 𝓝 p, f p ≤ f y → lam * (f y - f p) ≤ ‖mgradient I f y‖ ^ 2) :
    ∃ θ < (1 : ℝ), ∃ c > 0,
      ∀ᶠ y in 𝓝 p, f p < f y → c * (f y - f p) ^ θ ≤ ‖mgradient I f y‖ := by
  obtain ⟨lam, hlam, h⟩ := hloj
  exact ⟨1 / 2, by norm_num, √lam, Real.sqrt_pos.2 hlam,
    h.mono fun z hz hlt ↦ sqrt_mul_rpow_le_of_mul_le_sq hlam.le (norm_nonneg _) (hz hlt.le)⟩

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Łojasiewicz's gradient inequality passes from the preferred chart to the Riemannian
gradient.** If near `p` the absolute energy difference `|f y - f p|` is bounded by a multiple of
the squared norm of the differential of `f` read in the preferred extended chart at `p`, then it is
bounded by a multiple of the squared Riemannian length of the gradient of `f` at `y`, for any
continuous Riemannian metric. -/
theorem exists_mul_abs_sub_le_norm_mgradient_sq_of_fderiv_comp_extChartAt_symm
    (h : ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |f y - f p| ≤
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y)‖ ^ 2) :
    ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |f y - f p| ≤ ‖mgradient I f y‖ ^ 2 := by
  obtain ⟨C, -, hbd⟩ :=
    eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient (I := I) p
  exact exists_mul_le_sq_of_eventually_le_mul h (.of_forall fun _ ↦ norm_nonneg _)
    (hbd.mono fun y hy ↦ hy f)

/-- **Łojasiewicz's gradient inequality with any exponent passes from the preferred chart to the
Riemannian gradient.** If near `p` the power `|f y - f p| ^ θ` is bounded by a multiple of the norm
of the differential of `f` read in the preferred extended chart at `p`, then it is bounded by a
multiple of the Riemannian length of the gradient of `f` at `y`, for any continuous Riemannian
metric. -/
theorem exists_mul_abs_sub_rpow_le_norm_mgradient_of_fderiv_comp_extChartAt_symm {θ : ℝ}
    (h : ∃ c > 0, ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y)‖) :
    ∃ c > 0, ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤ ‖mgradient I f y‖ := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨C, hC, hbd⟩ :=
    eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient (I := I) p
  refine ⟨c / C, div_pos hc hC, ?_⟩
  filter_upwards [h, hbd] with y hy hyC
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C]
  exact hy.trans (hyC f)

/-- **The Morse form of Łojasiewicz's gradient inequality on a Riemannian manifold.** Near a
nondegenerate critical point `p` of `f`, the absolute energy difference `|f y - f p|` is bounded by
a multiple of the squared Riemannian length of the gradient of `f` at `y`, for any continuous
Riemannian metric. -/
theorem IsManifoldNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_mgradient_sq
    (hp : IsManifoldNondegenerateCriticalPoint I f p) :
    ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |f y - f p| ≤ ‖mgradient I f y‖ ^ 2 := by
  obtain ⟨lam, hlam, hloj⟩ :=
    ((isManifoldNondegenerateCriticalPoint_iff I).1 hp).exists_mul_abs_sub_le_norm_fderiv_sq
  refine exists_mul_abs_sub_le_norm_mgradient_sq_of_fderiv_comp_extChartAt_symm ⟨lam, hlam, ?_⟩
  filter_upwards [(continuousAt_extChartAt (I := I) p).eventually hloj,
    extChartAt_source_mem_nhds (I := I) p] with y hy hys
  simpa only [Function.comp_apply, (extChartAt I p).left_inv hys,
    (extChartAt I p).left_inv (mem_extChartAt_source p)] using hy

/-- **Square-gradient inequality at every point of a Morse function.** For any continuous
Riemannian metric on a finite-dimensional `C¹` manifold, the absolute energy difference from
`f p` is locally bounded by a multiple of the squared gradient norm. At a noncritical point
the inequality with constant one is strict at `p`, hence holds nearby. -/
theorem IsMorse.exists_mul_abs_sub_le_norm_mgradient_sq (hf : IsMorse I f) (p : M) :
    ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |f y - f p| ≤ ‖mgradient I f y‖ ^ 2 := by
  by_cases hcrit : p ∈ criticalPoints I f
  · exact (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      hcrit).exists_mul_abs_sub_le_norm_mgradient_sq
  have hne : mgradient I f p ≠ 0 := by rwa [Ne, mgradient_eq_zero_iff, ← mem_criticalPoints]
  refine ⟨1, one_pos, ?_⟩
  have hsub := hf.contMDiff.continuous.sub (continuous_const (y := f p))
  have hlt := hsub.abs.continuousAt.eventually_lt
    (continuous_norm_sq_mgradient (hf.contMDiff.of_le (by norm_cast))).continuousAt
    (y₀ := p) (by
      simpa only [Pi.sub_apply, sub_self, abs_zero] using pow_pos (norm_pos_iff.2 hne) 2)
  exact hlt.mono fun _ hy ↦ by simpa only [one_mul, Pi.sub_apply] using hy.le

end Lojasiewicz

/-! ### Constancy on critical sets -/

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → ℝ}

/-- **A function is constant on a preconnected set of critical points at which it satisfies
Łojasiewicz inequalities.** If near each point `p` of a preconnected set `K` of critical points of
`f` there are `c > 0` and `θ` with `c |f y - f p| ^ θ ≤ ‖grad f y‖`, then `f` takes the same value
at all points of `K`. In particular this applies to every connected component of the critical set
of a function satisfying a Łojasiewicz inequality near each of its critical points. -/
theorem _root_.IsPreconnected.constant_of_subset_criticalPoints {K : Set M} (hK : IsPreconnected K)
    (hKc : K ⊆ criticalPoints I f)
    (hL : ∀ p ∈ K, ∃ c > 0, ∃ θ : ℝ, ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤ ‖mgradient I f y‖)
    {x y : M} (hx : x ∈ K) (hy : y ∈ K) : f x = f y := by
  -- `f` is locally constant on `K`: near a point `p` of `K`, the inequality at another critical
  -- point `q` reads `c |f q - f p| ^ θ ≤ 0`.
  have hloc : IsLocallyConstant fun q : K ↦ f q := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_
    obtain ⟨c, hc, θ, hp⟩ := hL p p.property
    filter_upwards [(continuous_subtypeVal.tendsto p).eventually hp] with q hq
    have h0 : mgradient I f q = 0 := by simpa [mgradient_eq_zero_iff] using hKc q.property
    rw [h0, norm_zero] at hq
    have hpow : |f q - f p| ^ θ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hq hc) (Real.rpow_nonneg (abs_nonneg _) _)
    exact sub_eq_zero.1 (abs_eq_zero.1 ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _)).1 hpow).1)
  have := isPreconnected_iff_preconnectedSpace.1 hK
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

end Constant

end TauCeti

/-! ### Length of a prescribed gradient trajectory -/

namespace IsMIntegralCurveOn

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {γ : ℝ → M} {a b c θ c₀ : ℝ}
  (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ioo a b))
  (hfc : ContinuousOn (f ∘ γ) (Icc a b))
  (hf : ∀ t ∈ Ioo a b, MDifferentiableAt I 𝓘(ℝ) f (γ t))
  (hθ : θ < 1) (hc₀ : 0 < c₀) (hc : a < b → c ≤ f (γ b))
  (hloj : ∀ t ∈ Ioo a b, c < f (γ t) → c₀ * (f (γ t) - c) ^ θ ≤ ‖mgradient I f (γ t)‖)
include hγ hfc hf hθ hc₀ hc hloj

/-- **Łojasiewicz's length bound on a solution segment.** Let `γ` solve the negative gradient
equation on `(a, b)`, with `f ∘ γ` continuous on `[a, b]`. Put `e t = f (γ t) - c`.
For `a < b`, assume `c ≤ f (γ b)` and
`c₀ * e t ^ θ ≤ ‖grad f (γ t)‖` when `a < t < b` and `c < f (γ t)`, with `c₀ > 0` and `θ < 1`.
The length is at most
`(e a ^ (1 - θ) - e b ^ (1 - θ)) / (c₀ * (1 - θ))`. For `b ≤ a` the length is zero and
`ENNReal.ofReal` truncates any negative right-hand side to zero.

Differentiability of the potential along the open segment suffices, even for a pointwise metric.
The energy identity makes the squared speed integrable without assuming its continuity. -/
theorem pathELength_neg_mgradient_le_of_lojasiewicz :
    Manifold.pathELength I γ a b ≤ ENNReal.ofReal
      (((f (γ a) - c) ^ (1 - θ) - (f (γ b) - c) ^ (1 - θ)) / (c₀ * (1 - θ))) := by
  rcases lt_or_ge a b with hab | hba
  case inr => simp [pathELength_eq_zero_of_le hba]
  set e : ℝ → ℝ := fun t ↦ f (γ t) - c
  set g : ℝ → ℝ := fun t ↦ ‖mgradient I f (γ t)‖
  have hec : ContinuousOn e (Icc a b) := hfc.sub continuousOn_const
  have hd : ∀ t ∈ Ioo a b, HasDerivWithinAt e (-g t ^ 2) (Ici t) t := by
    intro t ht
    have he := hasDerivWithinAt_comp_curve (hf t ht) (hγ t ht)
    rw [Pi.neg_apply, mvfderiv_apply_neg_mgradient] at he
    exact ((he.hasDerivAt (isOpen_Ioo.mem_nhds ht)).sub_const c).hasDerivWithinAt
  have hint := hec.integrableOn_of_hasDerivWithinAt_neg_sq hd fun _ _ ↦ norm_nonneg _
  have hspeed : EqOn (fun t ↦ ‖curveVelocity I γ t‖ₑ) (fun t ↦ ENNReal.ofReal (g t)) (Ioo a b) := by
    intro t ht
    have hU := isOpen_Ioo.mem_nhds ht
    simp only [g, ← ofReal_norm, ← curveVelocityWithin_of_mem_nhds hU,
      curveVelocityWithin_eq_of_hasMFDerivWithinAt (hγ t ht)
        (uniqueDiffWithinAt_of_mem_nhds hU), Pi.neg_apply, norm_neg]
  rw [pathELength_eq_setLIntegral_enorm_curveVelocity_Ioo,
    setLIntegral_congr_fun measurableSet_Ioo hspeed, restrict_Ioo_eq_restrict_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrable
      (Eventually.of_forall fun _ ↦ norm_nonneg _),
    ← intervalIntegral.integral_of_le hab.le]
  exact ENNReal.ofReal_le_ofReal
    (integral_le_rpow_sub_rpow_of_lojasiewicz hab.le hc₀ hθ hec hd
      (fun h ↦ sub_nonneg.mpr (hc h)) fun t ht hpos ↦ hloj t ht (sub_pos.mp hpos))

/-- For a prescribed negative gradient solution on `(a, b)` with `a < b` and `f ∘ γ` continuous
on `[a, b]`, suppose `c ≤ f (γ b)`
and `c₀ * (f (γ t) - c) ^ θ ≤ ‖grad f (γ t)‖` when `a < t < b` and `c < f (γ t)`, with `c₀ > 0`
and `θ < 1`. If `f` is differentiable along the solution, its length is at most
`(f (γ a) - c) ^ (1 - θ) / (c₀ * (1 - θ))`.
The level `c` need not be attained. For `b ≤ a` the length is zero and `ENNReal.ofReal`
truncates any negative right-hand side to zero. -/
theorem pathELength_neg_mgradient_le_rpow :
    Manifold.pathELength I γ a b ≤ ENNReal.ofReal ((f (γ a) - c) ^ (1 - θ) / (c₀ * (1 - θ))) := by
  rcases lt_or_ge a b with hab | hba
  case inr => simp [pathELength_eq_zero_of_le hba]
  refine (hγ.pathELength_neg_mgradient_le_of_lojasiewicz hfc hf hθ hc₀ hc hloj).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr (hc hab)) _))
    (mul_pos hc₀ (sub_pos.mpr hθ)).le

end IsMIntegralCurveOn

section Maximal

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x p : M}

namespace ContMDiff

/-! ### Length on a finite interval of the maximal trajectory -/

/-- **Łojasiewicz's length bound.** Let `f` be `C²` and let the maximal integral curve `γ` of
`-grad f` through `x` be defined on `[a, b]`. For `a < b`, assume `c ≤ f (γ b)` and
`c₀ * (f (γ t) - c) ^ θ ≤ ‖grad f (γ t)‖` when `a < t < b` and `c < f (γ t)`, with `c₀ > 0`
and `θ < 1`.
Then the Riemannian length of `γ` on `[a, b]` is at most
`((f (γ a) - c) ^ (1 - θ) - (f (γ b) - c) ^ (1 - θ)) / (c₀ * (1 - θ))`.
For `b ≤ a` the length is zero and `ENNReal.ofReal` truncates any negative right-hand side
to zero. -/
theorem pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {a b c θ c₀ : ℝ} (hθ : θ < 1) (hc₀ : 0 < c₀)
    (hsub : Icc a b ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
    (hc : a < b → c ≤ f (maximalIntegralCurve (-mgradient I f) x b))
    (hloj : ∀ t ∈ Ioo a b, c < f (maximalIntegralCurve (-mgradient I f) x t) →
      c₀ * (f (maximalIntegralCurve (-mgradient I f) x t) - c) ^ θ ≤
        ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x t)‖) :
    Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) a b ≤
      ENNReal.ofReal (((f (maximalIntegralCurve (-mgradient I f) x a) - c) ^ (1 - θ) -
        (f (maximalIntegralCurve (-mgradient I f) x b) - c) ^ (1 - θ)) / (c₀ * (1 - θ))) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hγ := (isMIntegralCurveOn_maximalIntegralCurve (contMDiff_neg_mgradient_one hf)).mono hsub
  exact (hγ.mono Ioo_subset_Icc_self).pathELength_neg_mgradient_le_of_lojasiewicz
    (hf.continuous.comp_continuousOn hγ.continuousOn)
    (fun _ _ ↦ hf.mdifferentiable two_ne_zero _) hθ hc₀ hc hloj

/-- **Length bound above an energy level.** Let `f` be `C²` and let the maximal trajectory `γ` of
`-grad f` exist on `[a, b]`. For `a < b`, assume `c ≤ f (γ b)` and
`c₀ * (f (γ t) - c) ^ θ ≤ ‖grad f (γ t)‖` when `a < t < b` and `c < f (γ t)`, where `c₀ > 0`
and `θ < 1`.
Then its length is at most `(f (γ a) - c) ^ (1 - θ) / (c₀ * (1 - θ))`.
The level `c` need not be attained. For `b ≤ a` the length is zero and `ENNReal.ofReal`
truncates any negative right-hand side to zero. -/
theorem pathELength_maximalIntegralCurve_neg_mgradient_le_rpow
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {a b c θ c₀ : ℝ} (hθ : θ < 1) (hc₀ : 0 < c₀)
    (hsub : Icc a b ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
    (hc : a < b → c ≤ f (maximalIntegralCurve (-mgradient I f) x b))
    (hloj : ∀ t ∈ Ioo a b, c < f (maximalIntegralCurve (-mgradient I f) x t) →
      c₀ * (f (maximalIntegralCurve (-mgradient I f) x t) - c) ^ θ ≤
        ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x t)‖) :
    Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) a b ≤
      ENNReal.ofReal
        ((f (maximalIntegralCurve (-mgradient I f) x a) - c) ^ (1 - θ) / (c₀ * (1 - θ))) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hγ := (isMIntegralCurveOn_maximalIntegralCurve (contMDiff_neg_mgradient_one hf)).mono hsub
  exact (hγ.mono Ioo_subset_Icc_self).pathELength_neg_mgradient_le_rpow
    (hf.continuous.comp_continuousOn hγ.continuousOn)
    (fun _ _ ↦ hf.mdifferentiable two_ne_zero _) hθ hc₀ hc hloj

/-! ### Convergence to an ω-limit point with a Łojasiewicz inequality -/

/-- **A trajectory cannot leave a Łojasiewicz ball once it is deep inside.** Let `f` stay above
`f p` along the forward trajectory `γ` of `-grad f`, and let the one-sided Łojasiewicz inequality
hold on the Riemannian ball of radius `r` about `p` where `f > f p`. If at some time `t₀ ≥ 0`
the point `γ t₀` lies within `r / 2` of `p` and the length bound
`(f (γ t₀) - f p) ^ (1 - θ) / (c * (1 - θ))` is at most `r / 2`, then `γ` stays in the ball after
`t₀`. At a first exit time `τ`, the length of `γ` on `[t₀, τ]` would be at most `r / 2`, which
keeps `γ τ` inside the ball. -/
private theorem riemannianEDist_lt_of_lojasiewicz (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
    (hle : ∀ t ∈ Ici (0 : ℝ), f p ≤ f (maximalIntegralCurve (-mgradient I f) x t))
    {θ c : ℝ} (hθ : θ < 1) (hc : 0 < c) {r : ℝ≥0}
    (hrU : ∀ y, Manifold.riemannianEDist I p y < r → f p < f y →
      c * (f y - f p) ^ θ ≤ ‖mgradient I f y‖)
    {t₀ : ℝ} (ht₀0 : 0 ≤ t₀)
    (ht₀ : Manifold.riemannianEDist I p (maximalIntegralCurve (-mgradient I f) x t₀) < r / 2)
    (hL : ENNReal.ofReal ((f (maximalIntegralCurve (-mgradient I f) x t₀) - f p) ^ (1 - θ) /
      (c * (1 - θ))) ≤ r / 2)
    {s : ℝ} (hs : t₀ ≤ s) :
    Manifold.riemannianEDist I p (maximalIntegralCurve (-mgradient I f) x s) < r := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  set γ := maximalIntegralCurve (-mgradient I f) x
  have hγ₀ : ∀ {s}, CMDiff[Icc t₀ s] 1 γ :=
    (hf.contMDiffOn_maximalIntegralCurve_neg_mgradient.of_le one_le_two).mono
      (Icc_subset_Ici_self.trans ((Ici_subset_Ici.2 ht₀0).trans hx))
  by_contra! hsr
  -- The first time `τ ∈ [t₀, s]` at which `γ` is outside the ball.
  obtain ⟨τ, hτ, -, hτV, -, hin⟩ :=
    (Manifold.isOpen_setOfPred_riemannianEDist_lt I p r).exists_first_exit hγ₀.continuousOn
      (ht₀.trans_le ENNReal.half_le_self) ⟨s, ⟨hs, le_rfl⟩, not_lt.2 hsr⟩
  -- Before `τ` the trajectory stays in the ball, so its length on `[t₀, τ]` is at most `r / 2`.
  have hdist : Manifold.riemannianEDist I (γ t₀) (γ τ) ≤ r / 2 :=
    (Manifold.riemannianEDist_le_pathELength hγ₀ rfl rfl hτ.1).trans
      ((hf.pathELength_maximalIntegralCurve_neg_mgradient_le_rpow hθ hc
        (fun u hu ↦ hx (ht₀0.trans hu.1)) (fun htτ ↦ hle τ (ht₀0.trans htτ.le))
        fun u hu ↦ hrU _ (hin u (Ioo_subset_Ico_self hu))).trans hL)
  refine hτV ?_
  calc Manifold.riemannianEDist I p (γ τ)
      ≤ Manifold.riemannianEDist I p (γ t₀) + Manifold.riemannianEDist I (γ t₀) (γ τ) :=
        Manifold.riemannianEDist_triangle
    _ < r / 2 + r / 2 :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by finiteness) hdist) ht₀ hdist
    _ = r := ENNReal.add_halves _

/-- **Łojasiewicz's convergence theorem.** If the maximal integral curve `γ` of `-grad f` through
`x` has a cluster point `p` as `t → ∞` near which
`c * (f y - f p) ^ θ ≤ ‖grad f y‖` whenever `f p < f y`, for some `θ < 1` and `c > 0`, then `γ`
converges to `p`.
If the maximal interval misses a nonnegative time, the curve is eventually constant.

The inequality holds with `θ = 1 / 2` near a nondegenerate critical point
(`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_mgradient_sq`) and near
a point of a Morse–Bott critical submanifold
(`SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_mul_abs_sub_le_norm_mgradient_sq`),
where the critical points need not be isolated. -/
theorem tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt
    (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hp : MapClusterPt p atTop (maximalIntegralCurve (-mgradient I f) x))
    (hloj : ∃ θ < (1 : ℝ), ∃ c > 0,
      ∀ᶠ y in 𝓝 p, f p < f y → c * (f y - f p) ^ θ ≤ ‖mgradient I f y‖) :
    Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) := by
  by_cases hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x
  case neg =>
    have heq := maximalIntegralCurve_eventuallyEq_of_not_Ici_subset hx
    have hpx : p ∈ ({x} : Set M) := isClosed_singleton.mem_of_mapClusterPt hp
      (heq.mono fun _ ht ↦ mem_singleton_iff.mpr ht)
    rw [mem_singleton_iff.mp hpx]
    exact tendsto_const_nhds.congr' heq.symm
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  set γ := maximalIntegralCurve (-mgradient I f) x
  obtain ⟨θ, hθ, c, hc, hU⟩ := hloj
  have hle : ∀ t ∈ Ici (0 : ℝ), f p ≤ f (γ t) := fun t ht ↦
    le_comp_maximalIntegralCurve_neg_mgradient hf hx hp ht
  -- The bound on the length of `γ` after time `t` tends to `0`, since `f (γ t) → f p`.
  have hL0 : Tendsto (fun t ↦ ENNReal.ofReal ((f (γ t) - f p) ^ (1 - θ) / (c * (1 - θ)))) atTop
      (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ f (γ t) - f p) atTop (𝓝 (f p - f p)) :=
      (tendsto_comp_maximalIntegralCurve_neg_mgradient hf hx hp).sub_const _
    rw [sub_self] at hlim
    have h := ENNReal.tendsto_ofReal (((Real.continuousAt_rpow_const 0 (1 - θ)
      (Or.inr (sub_pos.2 hθ).le)).tendsto.comp hlim).div_const (c * (1 - θ)))
    rwa [Real.zero_rpow (sub_pos.2 hθ).ne', zero_div, ENNReal.ofReal_zero] at h
  -- Choose a radius `r` such that the Riemannian ball of radius `r` about `p` lies where the
  -- Łojasiewicz inequality holds, then a time `t₀ ≥ 0` at which `γ` is within `r / 2` of `p` and
  -- after which the length bound is at most `r / 2`. After `t₀` the trajectory stays in the ball.
  obtain ⟨r, hr, hrU⟩ := setOfPred_riemannianEDist_lt_subset_nhds I hU
  have hr2 : (0 : ℝ≥0∞) < (r : ℝ≥0∞) / 2 := ENNReal.half_pos (by exact_mod_cast hr.ne')
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((ENNReal.tendsto_nhds_zero.1 hL0 _ hr2).and (eventually_ge_atTop 0))
  obtain ⟨t₀, ht₀, ht₀T⟩ := ((hp.frequently (eventually_riemannianEDist_lt I p hr2)).and_eventually
    (eventually_ge_atTop T)).exists
  have hstay : ∀ s ≥ t₀, Manifold.riemannianEDist I p (γ s) < r := fun s hs ↦
    hf.riemannianEDist_lt_of_lojasiewicz hx hle hθ hc (fun y hy ↦ hrU hy) (hT t₀ ht₀T).2 ht₀
      (hT t₀ ht₀T).1 hs
  -- Hence the tail lengths of `γ` after `t₀` tend to `0`.
  refine Manifold.tendsto_of_mapClusterPt_of_forall_pathELength_le
    ((hf.contMDiffOn_maximalIntegralCurve_neg_mgradient.of_le one_le_two).mono hx) hp
    fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop t₀, ENNReal.tendsto_nhds_zero.1 hL0 ε hε] with t ht hLt s
  have ht0 := (hT t₀ ht₀T).2.trans ht
  exact (hf.pathELength_maximalIntegralCurve_neg_mgradient_le_rpow hθ hc
    (fun u hu ↦ hx (ht0.trans hu.1)) (fun hts ↦ hle s (ht0.trans hts.le))
    fun u hu ↦ hrU (hstay u (ht.trans hu.1.le))).trans hLt

/-! ### Decay estimates at a cluster point -/

/-- **The energy relative to a cluster point with a square-gradient inequality decays
exponentially.** If the maximal integral curve `γ` of `-grad f` through `x` has a cluster point `p`
near which `lam * (f y - f p) ≤ ‖grad f y‖ ^ 2` whenever `f p ≤ f y`, for some `lam > 0`, then
`f (γ t) - f p ≤ C * exp (-μ * t)` for some `μ, C > 0` and all large `t`. The inequality holds near
a nondegenerate critical point
(`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_mgradient_sq`) and near a
point of a Morse–Bott critical submanifold
(`SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_mul_abs_sub_le_norm_mgradient_sq`).
-/
theorem exists_sub_le_mul_exp_maximalIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hloj : ∃ lam > 0, ∀ᶠ y in 𝓝 p, f p ≤ f y → lam * (f y - f p) ≤ ‖mgradient I f y‖ ^ 2)
    (hp : MapClusterPt p atTop (maximalIntegralCurve (-mgradient I f) x)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
      f (maximalIntegralCurve (-mgradient I f) x t) - f p ≤ C * Real.exp (-(μ * t)) := by
  have hconv := hf.tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt hp
    (exists_lojasiewicz_of_sq hloj)
  by_cases hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x
  case neg =>
    have heq := maximalIntegralCurve_eventuallyEq_of_not_Ici_subset hx
    have hxp : x = p := tendsto_const_nhds_iff.mp (hconv.congr' heq)
    refine ⟨1, one_pos, 1, one_pos, ?_⟩
    filter_upwards [heq] with t ht
    rw [ht, hxp, sub_self]
    positivity
  set γ := maximalIntegralCurve (-mgradient I f) x
  obtain ⟨lam, hlam, hloj⟩ := hloj
  -- After some time `T ≥ 0` the trajectory stays where the Łojasiewicz inequality holds.
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hconv.eventually hloj).and (eventually_ge_atTop 0))
  let g : ℝ → ℝ := fun s ↦ f (γ s) - f p
  have hg : ∀ s ∈ Ici T, HasDerivAt g (-‖mgradient I f (γ s)‖ ^ 2) s := fun s hs ↦
    (hasDerivAt_comp_maximalIntegralCurve_neg_mgradient hf
      (hx ((hT T le_rfl).2.trans hs))).sub_const _
  -- On `[T, ∞)` the energy `g` satisfies `g' = -‖grad f‖² ≤ -lam * g`, so it decays exponentially.
  refine ⟨lam, hlam, exists_le_mul_exp_atTop_of_hasDerivAt_le_neg_mul (lam := lam) hg ?_⟩
  intro s hs
  rw [neg_mul]
  exact neg_le_neg ((hT s hs).1 (le_comp_maximalIntegralCurve_neg_mgradient hf hx hp (hT s hs).2))

/-- **Łojasiewicz's tail-length bound at a cluster point.** Suppose the maximal integral curve
`γ` of `-grad f` through `x` has a cluster point `p` near which
`c * (f y - f p) ^ θ ≤ ‖grad f y‖` whenever `f p < f y`,
with `c > 0` and `θ < 1`. Then for large `t` each piece of `γ` starting at time `t` has Riemannian
length at most `(f (γ t) - f p) ^ (1 - θ) / (c * (1 - θ))`. If the same `c` and `θ` work near
each point of a set of limits relative to its own value of `f`, the same coefficient works for
all these trajectories. The starting time may depend on the trajectory. -/
theorem eventually_pathELength_maximalIntegralCurve_neg_mgradient_le_rpow
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {θ c : ℝ} (hθ : θ < 1)
    (hc : 0 < c) (hloj : ∀ᶠ y in 𝓝 p, f p < f y → c * (f y - f p) ^ θ ≤ ‖mgradient I f y‖)
    (hp : MapClusterPt p atTop (maximalIntegralCurve (-mgradient I f) x)) :
    ∀ᶠ t in atTop, ∀ s,
      Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) t s ≤
        ENNReal.ofReal
          ((f (maximalIntegralCurve (-mgradient I f) x t) - f p) ^ (1 - θ) / (c * (1 - θ))) := by
  by_cases hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x
  case neg =>
    filter_upwards [eventually_pathELength_maximalIntegralCurve_eq_zero hx] with t ht s
    simp [ht s]
  have hconv := hf.tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt hp
    ⟨θ, hθ, c, hc, hloj⟩
  -- After some time `T ≥ 0` the trajectory stays where the Łojasiewicz inequality holds.
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hconv.eventually hloj).and (eventually_ge_atTop 0))
  filter_upwards [eventually_ge_atTop T] with t ht s
  have ht0 := (hT t ht).2
  exact hf.pathELength_maximalIntegralCurve_neg_mgradient_le_rpow hθ hc
    (fun u hu ↦ hx (ht0.trans hu.1))
    (fun hts ↦ le_comp_maximalIntegralCurve_neg_mgradient hf hx hp (ht0.trans hts.le))
    fun u hu ↦ (hT u (ht.trans hu.1.le)).1

-- Transfer either tail-length bound to the limit. When the maximal interval is bounded
-- above, the limiting point agrees with the default value of the trajectory.
private theorem eventually_riemannianEDist_le_of_tail_length
    (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hconv : Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p))
    {L : ℝ → ℝ≥0∞}
    (hlen : ∀ᶠ t in atTop, ∀ s,
      Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) t s ≤ L t) :
    ∀ᶠ t in atTop,
      Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤ L t := by
  by_cases hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x
  case neg =>
    have heq := maximalIntegralCurve_eventuallyEq_of_not_Ici_subset hx
    have hxp : x = p := tendsto_const_nhds_iff.mp (hconv.congr' heq)
    filter_upwards [heq] with t ht
    rw [ht, hxp, Manifold.riemannianEDist_self]
    exact bot_le
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  filter_upwards [hlen, eventually_ge_atTop 0] with t ht ht0
  exact Manifold.riemannianEDist_le_of_tendsto_of_forall_pathELength_le
    ((hf.contMDiffOn_maximalIntegralCurve_neg_mgradient.of_le one_le_two).mono
      fun u hu ↦ hx (ht0.trans hu)) hconv ht

/-- **Łojasiewicz's distance bound at a cluster point.** Suppose the maximal integral curve
`γ` of `-grad f` through `x` has a cluster point `p` near which
`c * (f y - f p) ^ θ ≤ ‖grad f y‖` whenever `f p < f y`,
with `c > 0` and `θ < 1`. Then for large `t` the Riemannian distance from `γ t` to `p` is at most
`(f (γ t) - f p) ^ (1 - θ) / (c * (1 - θ))`. -/
theorem eventually_riemannianEDist_maximalIntegralCurve_neg_mgradient_le_rpow
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {θ c : ℝ} (hθ : θ < 1)
    (hc : 0 < c) (hloj : ∀ᶠ y in 𝓝 p, f p < f y → c * (f y - f p) ^ θ ≤ ‖mgradient I f y‖)
    (hp : MapClusterPt p atTop (maximalIntegralCurve (-mgradient I f) x)) :
    ∀ᶠ t in atTop, Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
      ENNReal.ofReal
        ((f (maximalIntegralCurve (-mgradient I f) x t) - f p) ^ (1 - θ) / (c * (1 - θ))) :=
  hf.eventually_riemannianEDist_le_of_tail_length
    (hf.tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt hp ⟨θ, hθ, c, hc, hloj⟩)
    (hf.eventually_pathELength_maximalIntegralCurve_neg_mgradient_le_rpow hθ hc hloj hp)

end ContMDiff

namespace TauCeti

section Square

variable (hloj : ∃ lam > 0, ∀ᶠ y in 𝓝 p, f p ≤ f y → lam * (f y - f p) ≤ ‖mgradient I f y‖ ^ 2)
  (hp : MapClusterPt p atTop (maximalIntegralCurve (-mgradient I f) x))
include hloj hp

/-- **The tail length of a trajectory with a square-gradient inequality at a cluster point
is controlled by the square root of its energy.** If the maximal integral curve `γ` of `-grad f`
through `x` has a cluster point `p` near which
`lam * (f y - f p) ≤ ‖grad f y‖ ^ 2` whenever `f p ≤ f y`, for
some `lam > 0`, then for some `K > 0` and all large `t`, every piece of `γ` starting at time `t`
has Riemannian length at most `K * sqrt (f (γ t) - f p)`. -/
theorem exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ K > 0, ∀ᶠ t in atTop, ∀ s,
      Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) t s ≤
        ENNReal.ofReal (K * √(f (maximalIntegralCurve (-mgradient I f) x t) - f p)) := by
  obtain ⟨lam, hlam, hloj⟩ := hloj
  -- Take exponent `1 / 2` and constant `√lam` in the general bound.
  refine ⟨(√lam * (1 / 2))⁻¹, by positivity, ?_⟩
  filter_upwards [hf.eventually_pathELength_maximalIntegralCurve_neg_mgradient_le_rpow
    (by norm_num : (1 / 2 : ℝ) < 1) (Real.sqrt_pos.2 hlam)
    (hloj.mono fun y hy hlt ↦ sqrt_mul_rpow_le_of_mul_le_sq hlam.le (norm_nonneg _) (hy hlt.le)) hp]
    with t ht s
  refine (ht s).trans_eq ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, div_eq_inv_mul]

/-- **The Riemannian distance from a trajectory to its limit is controlled by the square root of
its energy.** If the maximal integral curve `γ` of `-grad f` through `x` has a cluster point `p`
near which `lam * (f y - f p) ≤ ‖grad f y‖ ^ 2` whenever `f p ≤ f y`, for some `lam > 0`, then
for some `K > 0` and all large `t`, the Riemannian distance from `γ t` to `p` is at most
`K * sqrt (f (γ t) - f p)`. -/
theorem exists_riemannianEDist_le_mul_sqrt_maximalIntegralCurve_neg_mgradient
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ K > 0, ∀ᶠ t in atTop,
      Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
        ENNReal.ofReal (K * √(f (maximalIntegralCurve (-mgradient I f) x t) - f p)) := by
  obtain ⟨K, hK, hlen⟩ := exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient
    hloj hp hf
  have hconv := hf.tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt hp
    (exists_lojasiewicz_of_sq hloj)
  exact ⟨K, hK, hf.eventually_riemannianEDist_le_of_tail_length hconv hlen⟩

/-- **A trajectory with a square-gradient inequality at a cluster point converges
exponentially fast in the Riemannian distance.** If the maximal integral curve `γ` of `-grad f`
through `x` has a cluster point `p` near which
`lam * (f y - f p) ≤ ‖grad f y‖ ^ 2` whenever `f p ≤ f y`, for some `lam > 0`, then the Riemannian
distance from `γ t` to `p` is at most `C * exp (-μ * t)` for some `μ, C > 0` and all large `t`.
This applies at nondegenerate critical points and points of Morse–Bott critical submanifolds.
This is the manifold counterpart, for an arbitrary `C¹` metric, of the vector-space theorem
`IsIntegralCurveOn.exists_norm_sub_le_mul_exp_atTop`. -/
theorem exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
      Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
        ENNReal.ofReal (C * Real.exp (-(μ * t))) := by
  obtain ⟨K, hK, hdist⟩ := exists_riemannianEDist_le_mul_sqrt_maximalIntegralCurve_neg_mgradient
    hloj hp hf
  obtain ⟨μ, hμ, C, hC, henergy⟩ :=
    hf.exists_sub_le_mul_exp_maximalIntegralCurve_neg_mgradient hloj hp
  refine ⟨μ / 2, by positivity, K * √C, by positivity, ?_⟩
  filter_upwards [hdist, henergy] with t ht hte
  refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
  calc K * √(f (maximalIntegralCurve (-mgradient I f) x t) - f p)
      ≤ K * √(C * Real.exp (-(μ * t))) := by gcongr
    _ = K * √C * Real.exp (-(μ / 2 * t)) := by
        rw [Real.sqrt_mul hC.le, ← Real.exp_half, mul_assoc]
        ring_nf

end Square

end TauCeti

/-! ### Trapped trajectories and proper Morse functions -/

variable [BoundarylessManifold I M]

namespace ContMDiff

/-- **A trapped trajectory converges to a critical point with a Łojasiewicz inequality.** If the
forward part of the maximal integral curve `γ` of `-grad f` through `x` stays in a compact set `K`,
and near every critical point `y` of `f` in `K` the inequality `c * (f z - f y) ^ θ ≤ ‖grad f z‖`
holds whenever `f y < f z`, for some `θ < 1` and `c > 0`, then `γ` converges to a critical point
in `K`. The critical points need not be isolated, and the exponent can vary with the point. -/
theorem exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz {K : Set M}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hK : IsCompact K)
    (hmem : MapsTo (maximalIntegralCurve (-mgradient I f) x)
      (maximalIntegralCurveInterval (-mgradient I f) x ∩ Ici 0) K)
    (hloj : ∀ y ∈ criticalPoints I f ∩ K,
      ∃ θ < (1 : ℝ), ∃ c > 0,
        ∀ᶠ z in 𝓝 y, f y < f z → c * (f z - f y) ^ θ ≤ ‖mgradient I f z‖) :
    ∃ p ∈ criticalPoints I f ∩ K,
      Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) := by
  have hx := Ici_subset_maximalIntegralCurveInterval_neg_mgradient hK hmem hf
  -- The trajectory has a cluster point in `K`, which is critical.
  obtain ⟨p, hpK, hp⟩ := hK.exists_mapClusterPt (f := atTop)
    (u := maximalIntegralCurve (-mgradient I f) x) (tendsto_principal.2
      (by filter_upwards [eventually_ge_atTop 0] with t ht using hmem ⟨hx ht, ht⟩))
  have hpc : p ∈ criticalPoints I f ∩ K :=
    ⟨mem_criticalPoints_of_mapClusterPt_maximalIntegralCurve_neg_mgradient hK hmem hf hp, hpK⟩
  exact ⟨p, hpc, hf.tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt hp (hloj p hpc)⟩

/-- **A trapped trajectory converges exponentially fast to a critical point under a square-gradient
inequality.** If the forward part of the maximal integral curve `γ` of `-grad f` through `x` stays
in a compact set `K`, and near every critical point `y` of `f` in `K` the inequality
`lam * (f z - f y) ≤ ‖grad f z‖ ^ 2` holds whenever `f y ≤ f z`, for some `lam > 0`, then `γ`
converges to a critical point `p` in `K`. The Riemannian distance from `γ t` to `p` is at most
`C * exp (-μ * t)` for some `μ, C > 0` and all large `t`. The critical points in `K` need not be
isolated. -/
theorem
    exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_of_lojasiewicz
    {K : Set M} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hK : IsCompact K)
    (hmem : MapsTo (maximalIntegralCurve (-mgradient I f) x)
      (maximalIntegralCurveInterval (-mgradient I f) x ∩ Ici 0) K)
    (hloj : ∀ y ∈ criticalPoints I f ∩ K,
      ∃ lam > 0, ∀ᶠ z in 𝓝 y, f y ≤ f z → lam * (f z - f y) ≤ ‖mgradient I f z‖ ^ 2) :
    ∃ p ∈ criticalPoints I f ∩ K,
      Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) ∧
        ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
          Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
            ENNReal.ofReal (C * Real.exp (-(μ * t))) := by
  obtain ⟨p, hpc, hconv⟩ :=
    hf.exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz hK hmem fun y hy ↦
      exists_lojasiewicz_of_sq (hloj y hy)
  exact ⟨p, hpc, hconv,
    exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient (hloj p hpc)
      hconv.mapClusterPt hf⟩

/-- **A trapped trajectory converges exponentially fast.** If the forward part of the maximal
integral curve `γ` of `-grad f` through `x` stays in a compact set `K` all of whose critical points
are nondegenerate, then `γ` converges to a critical point `p` in `K`, and the Riemannian distance
from `γ t` to `p` is at most `C * exp (-μ * t)` for some `μ, C > 0` and all large `t`. The metric is
an arbitrary `C¹` metric, `M` need not be compact, and the limit may be a saddle. -/
theorem exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient
    {K : Set M} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hK : IsCompact K)
    (hmem : MapsTo (maximalIntegralCurve (-mgradient I f) x)
      (maximalIntegralCurveInterval (-mgradient I f) x ∩ Ici 0) K)
    (hnd : ∀ y ∈ criticalPoints I f ∩ K, IsManifoldNondegenerateCriticalPoint I f y) :
    ∃ p ∈ criticalPoints I f ∩ K,
      Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) ∧
        ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
          Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
            ENNReal.ofReal (C * Real.exp (-(μ * t))) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  exact
    exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_of_lojasiewicz
      hf hK hmem fun y hy ↦
        exists_mul_sub_le_norm_mgradient_sq_of_abs
          (hnd y hy).exists_mul_abs_sub_le_norm_mgradient_sq

end ContMDiff

namespace TauCeti

/-- **Negative gradient trajectories of a proper Morse function converge exponentially fast.** If
`f` is a proper Morse function bounded below, the maximal integral curve of `-grad f` through any
point `x` converges to a critical point `p` of `f`, and the Riemannian distance from its value at
time `t` to `p` is at most `C * exp (-μ * t)` for some `μ, C > 0` and all large `t`, for any `C¹`
Riemannian metric. -/
theorem IsMorse.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient
    (hf : IsMorse I f) (hp : IsProperMap f) (hbdd : BddBelow (range f)) (x : M) :
    ∃ p ∈ criticalPoints I f,
      Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) ∧
        ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
          Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
            ENNReal.ofReal (C * Real.exp (-(μ * t))) := by
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.contMDiff.of_le (by norm_cast)
  -- The forward trajectory stays in the compact sublevel set `f ≤ f x`.
  obtain ⟨p, hp, h⟩ :=
    hf2.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient
      (hp.isCompact_preimage_Iic hbdd (f x))
      ((hf2.mdifferentiable two_ne_zero).mapsTo_maximalIntegralCurve_neg_mgradient_preimage_Iic
        |>.mono_left inter_subset_right)
      fun _ hy ↦ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hy.1
  exact ⟨p, hp.1, h⟩

end TauCeti

end Maximal
