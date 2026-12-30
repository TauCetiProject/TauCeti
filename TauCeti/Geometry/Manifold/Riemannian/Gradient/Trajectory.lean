/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.CriticalPoints
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Negative gradient trajectories

With a `C¹` metric on a `C²` manifold, a negative gradient trajectory on a preconnected
time set through a critical point of `f` is constant if `f` is `C²` at that point. This
includes critical points reached at an endpoint and gives zero length for every subinterval.
Along a trajectory through a noncritical point, `f` strictly decreases if it is `C²` at any
critical points the trajectory meets. Neither assertion requires a Hausdorff manifold or a
boundaryless model.

On the same time sets, differentiability of `f` along the trajectory suffices for weak
monotonicity. This uses only a `C¹` atlas and a pointwise metric. For a differentiable
potential, each forward value of the maximal curve lies in the initial sublevel, even
without uniqueness. If the squared gradient norm is bounded below by `c` on the band
`f⁻¹[a, f x]`, the forward value at any time `t` in the domain with `c * t > f x - a` is below
`a`. This uses only the solution giving that value. For a lower bound just along the selected
maximal curve, we compare its choices at intermediate times only if the endpoint still lies
above the proposed final level.

Suppose a forward curve for a `C¹` metric on a Hausdorff manifold has a cluster point `p` as
time tends to infinity. Assume `f` is lower semicontinuous at `p` and `C²` at the critical points
on the curve. Equilibrium and strict decrease give a dichotomy. Either the curve
is constant at `p` with zero length, or its energy `f (γ t) - f p` and Riemannian distance
to `p` are positive at every time in its domain.

## Main results

* `IsMIntegralCurveOn.apply_eq_of_mem_criticalPoints_neg_mgradient` and
  `IsMIntegralCurve.apply_eq_of_mem_criticalPoints_neg_mgradient` give constancy.
* `IsMIntegralCurveOn.pathELength_eq_zero_of_mem_criticalPoints_neg_mgradient` gives zero length.
* `IsMIntegralCurveOn.notMem_criticalPoints_neg_mgradient` propagates noncriticality.
* `IsMIntegralCurveOn.strictAntiOn_comp_neg_mgradient` and
  `IsMIntegralCurve.strictAnti_comp_neg_mgradient` give strict decrease.
* `IsMIntegralCurveOn.antitoneOn_comp_neg_mgradient` and
  `IsMIntegralCurve.antitone_comp_neg_mgradient` give weak monotonicity.
* `IsMIntegralCurve.comap_nhds_le_nhds_neg_mgradient`: a trajectory passes near a noncritical
  point only at nearby times.
* `IsMIntegralCurve.apply_eq_of_tendsto_atTop_of_tendsto_atBot_neg_mgradient`: a trajectory with
  the same limit at both ends is constant.
* `MDifferentiable.mapsTo_maximalIntegralCurve_neg_mgradient_preimage_Iic` gives the initial
  sublevel bound at every nonnegative time.
* `IsMIntegralCurveOn.comp_neg_mgradient_le_sub_mul` and
  `IsMIntegralCurveOn.comp_neg_mgradient_lt` give linear decrease and band crossing.
* `MDifferentiable.comp_maximalIntegralCurve_neg_mgradient_lt` gives band crossing for the
  maximal curve. `MDifferentiable.exists_forall_comp_maximalIntegralCurve_neg_mgradient_lt`
  gives a uniform time on a compact regular band when the squared gradient norm is lower
  semicontinuous there.
* `MDifferentiable.comp_maximalIntegralCurve_neg_mgradient_le_sub_mul` gives linear decrease
  for a bound along the chosen curve on a Hausdorff manifold with a `C¹` field at points of
  the half-open band `f x - c * t < f y ≤ f x`.
* `IsMIntegralCurveOn.forall_eq_or_forall_pos_of_mapClusterPt_neg_mgradient` gives the
  dichotomy for forward trajectories.
-/

public section

open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {γ : ℝ → M}

section Monotonicity

variable [IsManifold I 1 M]

/-- **Weak energy monotonicity.** On a preconnected time set, the potential does not increase
along a negative gradient trajectory if it is differentiable at each point of the trajectory.
A pointwise metric suffices, with no regularity assumption on the metric. -/
theorem IsMIntegralCurveOn.antitoneOn_comp_neg_mgradient {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) s) (hs : IsPreconnected s)
    (hf : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) f (γ t)) : AntitoneOn (f ∘ γ) s := by
  have hd (t : ℝ) (ht : t ∈ s) := hasDerivWithinAt_comp_curve (hf t ht) (hγ t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos hs.ordConnected.convex
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t _ ↦ ?_
  rw [Pi.neg_apply, mvfderiv_apply_neg_mgradient, neg_nonpos]
  positivity

/-- On a negative gradient trajectory defined for all time, differentiability of the potential
along the trajectory suffices for weak monotonicity, even for a pointwise metric. -/
theorem IsMIntegralCurve.antitone_comp_neg_mgradient
    (hγ : IsMIntegralCurve γ (-mgradient I f))
    (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t)) : Antitone (f ∘ γ) :=
  antitoneOn_univ.mp <| (hγ.isMIntegralCurveOn univ).antitoneOn_comp_neg_mgradient
    isPreconnected_univ fun t _ ↦ hf t

/-- **A gradient trajectory passes near a regular point only at nearby times.** Let the potential
be differentiable along a negative gradient trajectory `γ`. If `γ s` is not a critical point, then
`γ t → γ s` forces `t → s`. A pointwise metric suffices. -/
theorem IsMIntegralCurve.comap_nhds_le_nhds_neg_mgradient
    (hγ : IsMIntegralCurve γ (-mgradient I f)) (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    {s : ℝ} (hs : γ s ∉ criticalPoints I f) : comap γ (𝓝 (γ s)) ≤ 𝓝 s := by
  refine hγ.comap_nhds_le_nhds_of_mvfderiv_apply_lt_zero hf (fun t ↦ ?_) ?_
  · rw [Pi.neg_apply, mvfderiv_apply_neg_mgradient, neg_nonpos]
    positivity
  · rw [Pi.neg_apply, map_neg, neg_lt_zero, mvfderiv_apply_mgradient_pos_iff]
    exact fun h0 ↦ hs (mem_criticalPoints.2 h0)

/-- **A negative gradient trajectory has no homoclinic orbits.** If a negative gradient trajectory
defined for all time converges forward and backward in time to the same point `p`, `f` is
differentiable along it and continuous at `p`, then it is constant at `p`. A pointwise metric
suffices, and `p` may be a degenerate critical point. -/
theorem IsMIntegralCurve.apply_eq_of_tendsto_atTop_of_tendsto_atBot_neg_mgradient {p : M}
    (hγ : IsMIntegralCurve γ (-mgradient I f)) (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hfp : ContinuousAt f p) (htop : Tendsto γ atTop (𝓝 p)) (hbot : Tendsto γ atBot (𝓝 p))
    (t : ℝ) : γ t = p := by
  refine hγ.apply_eq_of_tendsto_atTop_of_tendsto_atBot (f := -f) (fun s ↦ (hf s).neg)
    (fun s hs ↦ ?_) hfp.neg htop hbot t
  rw [Pi.neg_apply, neg_ne_zero] at hs
  rw [mvfderiv_neg, Pi.neg_apply, neg_apply, map_neg, neg_neg]
  exact mvfderiv_apply_mgradient_pos_iff.2 (mgradient_eq_zero_iff.not.1 hs)

/-- **The forward maximal curve stays in its initial sublevel.** For a differentiable potential
and a pointwise metric, the value at each nonnegative time in the domain comes from a solution
along which the potential is nonincreasing. The solutions chosen at different times need not
agree. Outside the domain the maximal curve returns the initial point. -/
theorem MDifferentiable.mapsTo_maximalIntegralCurve_neg_mgradient_preimage_Iic {x : M}
    (hf : MDifferentiable I 𝓘(ℝ) f) :
    MapsTo (maximalIntegralCurve (-mgradient I f) x) (Ici 0) (f ⁻¹' Iic (f x)) := by
  intro s hs
  rw [mem_preimage, mem_Iic]
  by_cases ht : s ∈ maximalIntegralCurveInterval (-mgradient I f) x
  · obtain ⟨γ, a, b, hγ, hx, h₀, hₛ, he⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    rw [he, ← hx]
    exact hγ.antitoneOn_comp_neg_mgradient isPreconnected_Ioo (fun _ _ ↦ hf _) h₀ hₛ hs
  · rw [maximalIntegralCurve_eq_of_not_mem ht]

/-! ### Crossing a band -/

/-- **Linear decrease along a solution.** Suppose the potential is differentiable along a
negative gradient trajectory from time `s` to `t`. A lower bound `c` on the squared gradient norm
at the interior times forces a drop of at least `c * (t - s)` over the whole interval. -/
theorem IsMIntegralCurveOn.comp_neg_mgradient_le_sub_mul {s t c : ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Icc s t)) (hst : s ≤ t)
    (hf : ∀ u ∈ Icc s t, MDifferentiableAt I 𝓘(ℝ) f (γ u))
    (hc : ∀ u ∈ Ioo s t, c ≤ ‖mgradient I f (γ u)‖ ^ 2) :
    f (γ t) ≤ f (γ s) - c * (t - s) := by
  have hd (u : ℝ) (hu : u ∈ interior (Icc s t)) :=
    hasDerivAt_comp_curve (hf u (interior_subset hu))
      (hγ.isMIntegralCurveAt (mem_interior_iff_mem_nhds.mp hu)).hasMFDerivAt
  have h := (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le (f := f ∘ γ) (C := -c)
    (fun u hu ↦ (hasDerivWithinAt_comp_curve (hf u hu) (hγ u hu)).continuousWithinAt)
    (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [(hd u hu).deriv, Pi.neg_apply, mvfderiv_apply_neg_mgradient, neg_le_neg_iff]
      exact hc u (by rwa [interior_Icc] at hu))
    s (left_mem_Icc.2 hst) t (right_mem_Icc.2 hst) hst
  rw [neg_mul, sub_le_iff_le_add', ← sub_eq_add_neg] at h
  exact h

/-- **Crossing a band along a solution.** If the squared gradient norm is at least `c` at the
interior times in the band `f⁻¹[a, f (γ s)]`, then the trajectory ends below `a` once `c` times
the elapsed time exceeds the initial height above `a`. -/
theorem IsMIntegralCurveOn.comp_neg_mgradient_lt {s t a c : ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Icc s t)) (hst : s ≤ t)
    (hf : ∀ u ∈ Icc s t, MDifferentiableAt I 𝓘(ℝ) f (γ u))
    (hc : ∀ u ∈ Ioo s t, a ≤ f (γ u) → f (γ u) ≤ f (γ s) →
      c ≤ ‖mgradient I f (γ u)‖ ^ 2)
    (hct : f (γ s) - a < c * (t - s)) : f (γ t) < a := by
  by_contra! h
  have hanti := hγ.antitoneOn_comp_neg_mgradient isPreconnected_Icc hf
  have hband (u : ℝ) (hu : u ∈ Ioo s t) : c ≤ ‖mgradient I f (γ u)‖ ^ 2 :=
    have hbounds := hanti.mapsTo_Icc (Ioo_subset_Icc_self hu)
    hc u hu (h.trans hbounds.1) hbounds.2
  exact h.not_gt ((hγ.comp_neg_mgradient_le_sub_mul hst hf hband).trans_lt (sub_lt_comm.mp hct))

/-- **Crossing a band without uniqueness.** Suppose `‖grad f‖² ≥ c` on the band `f⁻¹[a, f x]`.
At each nonnegative time `t` in its domain with `c * t > f x - a`, the maximal curve of `-grad f`
through `x` lies strictly below level `a`. A single solution through the chosen endpoint suffices,
even if the choices at different times disagree. -/
theorem MDifferentiable.comp_maximalIntegralCurve_neg_mgradient_lt {a c t : ℝ} {x : M}
    (hf : MDifferentiable I 𝓘(ℝ) f)
    (hc : ∀ y, a ≤ f y → f y ≤ f x → c ≤ ‖mgradient I f y‖ ^ 2)
    (ht : t ∈ maximalIntegralCurveInterval (-mgradient I f) x) (ht0 : 0 ≤ t)
    (hct : f x - a < c * t) :
    f (maximalIntegralCurve (-mgradient I f) x t) < a := by
  obtain ⟨γ, u, v, hγ, h₀, hz, ht', he⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  rw [he]
  refine (hγ.mono (ordConnected_Ioo.out hz ht')).comp_neg_mgradient_lt ht0
    (fun _ _ ↦ hf _) (c := c) ?_ (by rwa [h₀, sub_zero])
  exact fun _ _ ha hb ↦ hc _ ha (by rwa [h₀] at hb)

/-- **Crossing a compact band without critical points.** If the squared gradient norm is lower
semicontinuous on a compact band free of critical points, it has a positive lower bound there.
Thus one time `T ≥ 0` suffices for all starting points at or below the upper level, at every time
`t ≥ T` in the domain. For a `C¹` function and continuous metric one may use
`TauCeti.Manifold.continuous_norm_sq_mgradient` for the semicontinuity hypothesis. -/
theorem MDifferentiable.exists_forall_comp_maximalIntegralCurve_neg_mgradient_lt {a b : ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) f) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hlsc : LowerSemicontinuousOn (fun y ↦ ‖mgradient I f y‖ ^ 2) (f ⁻¹' Icc a b))
    (hreg : ∀ y, a ≤ f y → f y ≤ b → mfderiv I 𝓘(ℝ) f y ≠ 0) :
    ∃ T ≥ 0, ∀ x, f x ≤ b → ∀ t ∈ maximalIntegralCurveInterval (-mgradient I f) x, T ≤ t →
      f (maximalIntegralCurve (-mgradient I f) x t) < a := by
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ y, a ≤ f y → f y ≤ b → c ≤ ‖mgradient I f y‖ ^ 2 := by
    rcases (f ⁻¹' Icc a b).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y ha hb ↦ (he.subset (mem_preimage.2 ⟨ha, hb⟩)).elim⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hlsc.exists_isMinOn hne hcompact
    have hne₀ : mgradient I f y₀ ≠ 0 := by
      rw [Ne, mgradient_eq_zero_iff, ← mem_criticalPoints, mem_criticalPoints_iff_mfderiv_eq_zero]
      exact hreg y₀ hy₀.1 hy₀.2
    exact ⟨_, pow_pos (norm_pos_iff.2 hne₀) 2, fun y ha hb ↦ isMinOn_iff.1 hmin y ⟨ha, hb⟩⟩
  obtain ⟨T, hT⟩ := exists_gt (max 0 ((b - a) / c))
  obtain ⟨hT0, hT'⟩ := max_lt_iff.mp hT
  refine ⟨T, hT0.le, fun x hx t ht hTt ↦ hf.comp_maximalIntegralCurve_neg_mgradient_lt
    (c := c) (fun y ha hy ↦ hc y ha (hy.trans hx)) ht (hT0.le.trans hTt) ?_⟩
  exact (sub_le_sub hx (le_refl a)).trans_lt ((div_lt_iff₀' hc0).1 (hT'.trans_le hTt))

/-- **Linear decrease along the maximal curve.** Suppose `‖grad f‖² ≥ c` on the chosen curve at
times in `(0, t)` and the negative gradient field is `C¹` at points of the half-open band
`f x - c * t < f y ≤ f x` on a Hausdorff manifold. At time `t ≥ 0` in the domain the value of
`f` is at most `f x - c * t`. No agreement of solutions is needed after reaching that level. -/
theorem MDifferentiable.comp_maximalIntegralCurve_neg_mgradient_le_sub_mul [T2Space M]
    {x : M} {t c : ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hv : ∀ y, f x - c * t < f y → f y ≤ f x →
      CMDiffAt 1 (fun z ↦ (⟨z, -mgradient I f z⟩ : TangentBundle I M)) y)
    (ht : t ∈ maximalIntegralCurveInterval (-mgradient I f) x) (ht0 : 0 ≤ t)
    (hc : ∀ s ∈ Ioo 0 t, c ≤ ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x s)‖ ^ 2) :
    f (maximalIntegralCurve (-mgradient I f) x t) ≤ f x - c * t := by
  obtain ⟨γ, u, v, hγ, h₀, hz, ht', he⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  rw [he]
  by_contra! h
  have hseg := hγ.mono (ordConnected_Ioo.out hz ht')
  have hanti := hseg.antitoneOn_comp_neg_mgradient isPreconnected_Icc (fun _ _ ↦ hf _)
  -- Under the contrary assumption the entire solution remains in the band of uniqueness.
  have hreg (r : ℝ) (hr : r ∈ Icc 0 t) :=
    have hbounds := hanti.mapsTo_Icc hr
    hv (γ r) (h.trans_le hbounds.1) (hbounds.2.trans_eq (congrArg f h₀))
  have heq := hseg.eqOn_maximalIntegralCurve_of_contMDiffAt isPreconnected_Icc
    (fun r hr ↦ hreg r hr.1) (left_mem_Icc.2 ht0) h₀
  have hsub := ordConnected_maximalIntegralCurveInterval.out
    (zero_mem_maximalIntegralCurveInterval_of_mem ht) ht
  have hbound (r : ℝ) (hr : r ∈ Ioo 0 t) : c ≤ ‖mgradient I f (γ r)‖ ^ 2 := by
    rw [← heq ⟨Ioo_subset_Icc_self hr, hsub (Ioo_subset_Icc_self hr)⟩]
    exact hc r hr
  have hle := hseg.comp_neg_mgradient_le_sub_mul ht0 (fun _ _ ↦ hf _) hbound
  rw [h₀, sub_zero] at hle
  exact h.not_ge hle

end Monotonicity

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **A trajectory through a critical point is constant.** For a `C¹` metric, if `f` is `C²` at a
critical point reached at `t₀` in a preconnected time set `s`, the negative gradient trajectory
stays there throughout `s`. Either time may be an endpoint. -/
theorem IsMIntegralCurveOn.apply_eq_of_mem_criticalPoints_neg_mgradient {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) s) (hs : IsPreconnected s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t₀))
    (hcrit : γ t₀ ∈ criticalPoints I f) (ht : t ∈ s) : γ t = γ t₀ :=
  hγ.apply_eq_of_eq_zero hs ht₀ hf.neg_mgradient_one
    (neg_mgradient_eq_zero_of_mem_criticalPoints hcrit) ht

/-- For a `C¹` metric, a negative gradient trajectory through one noncritical point avoids
all critical points on a preconnected time set if `f` is `C²` at any critical points reached. -/
theorem IsMIntegralCurveOn.notMem_criticalPoints_neg_mgradient {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) s) (hs : IsPreconnected s)
    (hf : ∀ t ∈ s, γ t ∈ criticalPoints I f → ContMDiffAt I 𝓘(ℝ) 2 f (γ t))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (h₀ : γ t₀ ∉ criticalPoints I f) (ht : t ∈ s) :
    γ t ∉ criticalPoints I f := fun h ↦ h₀ <| by
  rwa [hγ.apply_eq_of_mem_criticalPoints_neg_mgradient hs ht (hf t ht h) h ht₀]

/-- **Off the equilibria, `f` strictly decreases.** A negative gradient trajectory with one
noncritical point on a preconnected time set `s` avoids all critical points throughout `s`,
provided the metric is `C¹` and `f` is `C²` at any critical point it meets. Then `f` has derivative
`-‖grad f‖²` along the trajectory at interior times. -/
theorem IsMIntegralCurveOn.strictAntiOn_comp_neg_mgradient {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) s) (hs : IsPreconnected s)
    (hf : ∀ t ∈ s, γ t ∈ criticalPoints I f → ContMDiffAt I 𝓘(ℝ) 2 f (γ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h₀ : γ t₀ ∉ criticalPoints I f) : StrictAntiOn (f ∘ γ) s := by
  have h (t : ℝ) (ht : t ∈ s) :
      mvfderiv I f (γ t) ((-mgradient I f) (γ t)) < 0 := by
    rw [Pi.neg_apply, map_neg, neg_lt_zero, mvfderiv_apply_mgradient_pos_iff]
    exact fun he ↦ hγ.notMem_criticalPoints_neg_mgradient hs hf ht₀ h₀ ht (mem_criticalPoints.2 he)
  exact hγ.strictAntiOn_comp hs.ordConnected.convex
    (fun t ht ↦ mdifferentiableAt_of_mvfderiv_apply_ne_zero (h t ht).ne)
    fun t ht ↦ h t (interior_subset ht)

/-- **A trajectory through a critical point is constant.** For a `C¹` metric, a negative gradient
trajectory meeting a critical point at which `f` is `C²` stays there for all time. -/
theorem IsMIntegralCurve.apply_eq_of_mem_criticalPoints_neg_mgradient
    (hγ : IsMIntegralCurve γ (-mgradient I f)) {t₀ : ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t₀))
    (hcrit : γ t₀ ∈ criticalPoints I f) (t : ℝ) : γ t = γ t₀ :=
  (hγ.isMIntegralCurveOn univ).apply_eq_of_mem_criticalPoints_neg_mgradient
    isPreconnected_univ (mem_univ t₀) hf hcrit (mem_univ t)

/-- **Off the equilibria, `f` strictly decreases along a trajectory.** For a `C¹` metric, if `f`
is `C²` at each critical point on a negative gradient trajectory, one noncritical point suffices
for strict decrease on the whole line. -/
theorem IsMIntegralCurve.strictAnti_comp_neg_mgradient
    (hγ : IsMIntegralCurve γ (-mgradient I f))
    (hf : ∀ t, γ t ∈ criticalPoints I f → ContMDiffAt I 𝓘(ℝ) 2 f (γ t))
    {t₀ : ℝ} (h₀ : γ t₀ ∉ criticalPoints I f) : StrictAnti (f ∘ γ) :=
  strictAntiOn_univ.mp <| (hγ.isMIntegralCurveOn univ).strictAntiOn_comp_neg_mgradient
    isPreconnected_univ (fun t _ ↦ hf t) (mem_univ t₀) h₀

/-- **The equilibrium has length zero.** For a `C¹` metric, if a negative gradient trajectory on a
preconnected time set `s` meets a critical point at which `f` is `C²`, its length from `a` to `b`
vanishes whenever `(a, b) ⊆ s`. -/
theorem IsMIntegralCurveOn.pathELength_eq_zero_of_mem_criticalPoints_neg_mgradient {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) s) (hs : IsPreconnected s)
    {t₀ a b : ℝ} (ht₀ : t₀ ∈ s) (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t₀))
    (hcrit : γ t₀ ∈ criticalPoints I f) (hab : Ioo a b ⊆ s) :
    Manifold.pathELength I γ a b = 0 := by
  rw [Manifold.pathELength_congr_Ioo (γ' := fun _ ↦ γ t₀) fun _ hu ↦
    hγ.apply_eq_of_mem_criticalPoints_neg_mgradient hs ht₀ hf hcrit (hab hu)]
  simp [Manifold.pathELength_eq_lintegral_mfderiv_Icc, mfderiv_const]

variable [T2Space M] {p : M}

/-- **Equilibrium or positive energy.** For a `C¹` metric, let a negative gradient trajectory
on an upper set of times, such as `[0, ∞)`, have cluster point `p` as time tends to infinity.
Assume `f` is lower semicontinuous at `p` and `C²` at each critical point reached.
Either the trajectory is constant at `p`, or at every time in its domain both its energy
`f (γ t) - f p` and its Riemannian distance to `p` are positive. At the equilibrium the energy,
the tail length (`IsMIntegralCurveOn.pathELength_eq_zero_of_mem_criticalPoints_neg_mgradient`)
and the distance to `p` all vanish. -/
theorem IsMIntegralCurveOn.forall_eq_or_forall_pos_of_mapClusterPt_neg_mgradient {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) s) (hs : IsUpperSet s)
    (hf : ∀ t ∈ s, γ t ∈ criticalPoints I f → ContMDiffAt I 𝓘(ℝ) 2 f (γ t))
    (hfp : LowerSemicontinuousAt f p) (hp : MapClusterPt p atTop γ) :
    (∀ t ∈ s, γ t = p) ∨
      ∀ t ∈ s, 0 < f (γ t) - f p ∧ 0 < Manifold.riemannianEDist I (γ t) p := by
  by_cases h : ∃ t ∈ s, γ t ∈ criticalPoints I f
  · obtain ⟨t, ht, hcrit⟩ := h
    have hconst {u} (hu : u ∈ s) := hγ.apply_eq_of_mem_criticalPoints_neg_mgradient
      hs.ordConnected.isPreconnected ht (hf t ht hcrit) hcrit hu
    have heq : p ∈ {γ t} := isClosed_singleton.mem_of_mapClusterPt hp <| by
      filter_upwards [eventually_ge_atTop t] with u hu using hconst (hs hu ht)
    exact .inl fun u hu ↦ (hconst hu).trans (mem_singleton_iff.mp heq).symm
  · refine .inr fun t ht ↦ ?_
    have hanti := hγ.strictAntiOn_comp_neg_mgradient hs.ordConnected.isPreconnected hf ht
      fun hcrit ↦ h ⟨t, ht, hcrit⟩
    have ht1 := hs (lt_add_one t).le ht
    -- The tail lies below the energy at the later time, hence so does the cluster point.
    have hle : f p ≤ f (γ (t + 1)) := hfp.frequently _ <| hp.frequently' <|
      eventually_map.mpr <| (eventually_ge_atTop (t + 1)).mono fun _ hu ↦
        hanti.antitoneOn ht1 (hs hu ht1) hu
    have hE : 0 < f (γ t) - f p := sub_pos.mpr (hle.trans_lt (hanti ht ht1 (lt_add_one t)))
    refine ⟨hE, ?_⟩
    -- The Riemannian distance is positive between the distinct points `γ t` and `p`.
    have : IsManifold I 1 M := IsManifold.of_le one_le_two
    have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    exact Manifold.riemannianEDist_pos.2 fun h ↦ by rw [h, sub_self] at hE; exact hE.false
