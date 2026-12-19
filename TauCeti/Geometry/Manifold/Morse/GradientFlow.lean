/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Geometry.Manifold.IntegralCurve.Flow
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Riemannian.Energy
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.OmegaLimit
import TauCeti.Topology.Order.Monotone.Convergence

/-!
# Convergence of negative gradient trajectories trapped in a compact set

Let `f` be a `C²` function on a boundaryless finite-dimensional manifold `M` carrying a `C¹`
Riemannian metric, and let `γ` be the maximal integral curve of the negative gradient `-grad f`
through a point `x`. Neither `M` nor the sublevels of `f` need be compact, and the metric need not
be complete. Along `γ` the function `f` decreases with derivative `-‖grad f‖²`
(`TauCeti.hasDerivAt_comp_maximalIntegralCurve_neg_mgradient`); this is the energy dissipation
identity, whose integrated form identifies the total energy `∫ ‖grad f (γ t)‖² dt` with the drop
of `f` (`TauCeti.integral_Ioi_norm_mgradient_sq_maximalIntegralCurve`).

Suppose that the forward trajectory of `x` stays in a compact set `K`. Then it exists for all
positive time, every cluster point of `γ t` as `t → ∞` is a critical point of `f`, and if `K`
contains only finitely many critical points the trajectory converges to one of them
(`TauCeti.exists_tendsto_maximalIntegralCurve_neg_mgradient`). This is the manifold counterpart,
for an arbitrary Riemannian metric, of the vector-space theorem
`IsIntegralCurveOn.exists_tendsto_atTop`. The ω-limit set of the trajectory is nonempty,
connected and invariant under the local flow, and `f` is constant on it, so the gradient vanishes
there.

A trajectory cannot linger where the gradient is long. If `‖grad f‖² ≥ c` along `γ` on `[0, t]`,
then `f (γ t) ≤ f x - c t` (`TauCeti.comp_maximalIntegralCurve_neg_mgradient_le_sub_mul`). Hence
if `‖grad f‖² ≥ c` on a band `f⁻¹[a, b]` and `f x ≤ b`, then `f (γ t) < a` as soon as
`c t > b - a` (`TauCeti.comp_maximalIntegralCurve_neg_mgradient_lt`). On a compact band without
critical points `‖grad f‖²` has a positive lower bound, so the trajectories of all points of
`{f ≤ b}` pass below `a` within a common time
(`TauCeti.exists_forall_comp_maximalIntegralCurve_neg_mgradient_lt`). No nondegeneracy is
involved: only the critical points in the band matter, not their type elsewhere.

A proper Morse function bounded below traps each forward trajectory in its initial compact
sublevel, so every forward negative gradient trajectory of such a function converges to a critical
point (`TauCeti.IsMorse.exists_tendsto_maximalIntegralCurve_neg_mgradient`). The metric is
arbitrary: it need not be adapted to the Morse charts of `f`.

## Main declarations

* `TauCeti.contMDiffOn_maximalIntegralCurve_neg_mgradient`: a negative gradient trajectory is
  `C¹` on its interval of definition.
* `TauCeti.curveVelocity_maximalIntegralCurve_neg_mgradient`: the velocity of a negative
  gradient trajectory is `-grad f`.
* `TauCeti.maximalIntegralCurve_neg_mgradient_neg`: a global negative gradient trajectory of `f`
  run backwards is the negative gradient trajectory of `-f`.
* `TauCeti.maximalIntegralCurve_neg_mgradient_neg_of_nonpos`: the same for negative times, when
  the trajectory of `f` is only defined for all positive time.
* `TauCeti.hasDerivAt_comp_maximalIntegralCurve_neg_mgradient` and
  `TauCeti.antitoneOn_comp_maximalIntegralCurve_neg_mgradient`: energy dissipation and
  monotonicity along a negative gradient trajectory.
* `TauCeti.energy_maximalIntegralCurve_neg_mgradient`: over a bounded time interval the energy
  `½ ∫ ‖γ'‖²` of a negative gradient trajectory is half the drop of `f`.
* `TauCeti.integrableOn_Ioi_norm_mgradient_sq_maximalIntegralCurve` and
  `TauCeti.integral_Ioi_norm_mgradient_sq_maximalIntegralCurve`: the energy of a forward
  trajectory along which `f` has a limit is finite, and equals the drop of `f`.
* `TauCeti.comp_maximalIntegralCurve_neg_mgradient_le_sub_mul`,
  `TauCeti.comp_maximalIntegralCurve_neg_mgradient_lt` and
  `TauCeti.exists_forall_comp_maximalIntegralCurve_neg_mgradient_lt`: a trajectory crosses a band
  on which the gradient is bounded away from zero in bounded time.
* `TauCeti.mapsTo_maximalIntegralCurve_neg_mgradient_preimage_Iic`: a forward trajectory stays in
  the sublevel of its initial point.
* `TauCeti.neg_mgradient_eq_zero_of_mem_criticalPoints`: critical points are zeros of `-grad f`.
* `TauCeti.apply_eq_maximalIntegralCurve_neg_mgradient`,
  `TauCeti.apply_eq_self_of_mem_criticalPoints_of_isMIntegralCurve_neg_mgradient` and
  `TauCeti.antitone_comp_apply_of_isMIntegralCurve_neg_mgradient`: the orbits of a flow `φ` of
  `-grad f`, such as `TauCeti.globalFlow` on a compact manifold, are the negative gradient
  trajectories, critical points are rest points of `φ`, and `f` decreases along its orbits.
* `TauCeti.Ici_subset_maximalIntegralCurveInterval_neg_mgradient_of_tendsto`: a forward
  trajectory converging to a critical point exists for all positive time.
* `TauCeti.le_comp_maximalIntegralCurve_neg_mgradient` and
  `TauCeti.tendsto_comp_maximalIntegralCurve_neg_mgradient`: along a forward trajectory, `f` stays
  above and tends to its value at any ω-limit point.
* `TauCeti.Ici_subset_maximalIntegralCurveInterval_neg_mgradient`: a trapped forward trajectory
  exists for all positive time.
* `TauCeti.mem_criticalPoints_of_mapClusterPt_maximalIntegralCurve_neg_mgradient`: the ω-limit
  points of a trapped forward trajectory are critical.
* `TauCeti.exists_tendsto_maximalIntegralCurve_neg_mgradient`: a trapped forward trajectory
  converges to a critical point when only finitely many critical points lie in the trap.
* `TauCeti.IsMorse.exists_tendsto_maximalIntegralCurve_neg_mgradient`: every forward negative
  gradient trajectory of a proper Morse function bounded below converges to a critical point.
* `TauCeti.maximalIntegralCurve_neg_mgradient_eq_self`: the trajectory through a critical point is
  constant.
* `TauCeti.negGradientStableSet`: the stable set of a set `C`, the points whose trajectory
  converges to a point of `C`; `TauCeti.limUnder_mem_of_mem_negGradientStableSet` and
  `TauCeti.tendsto_limUnder_of_mem_negGradientStableSet` describe the limit of such a trajectory,
  and `TauCeti.subset_negGradientStableSet` shows that a set of critical points lies in its own
  stable set; `TauCeti.mem_negGradientStableSet_of_tendsto` places a point in the stable set of
  `C` from the convergence of its trajectory to a critical point in `C`, and stable sets of
  disjoint sets are disjoint
  (`TauCeti.disjoint_negGradientStableSet`).
* `TauCeti.le_comp_maximalIntegralCurve_neg_mgradient_of_mem_closure_negGradientStableSet` and
  `TauCeti.le_apply_of_mapClusterPt_of_mem_closure_negGradientStableSet`: if `f ≥ b` on `C`, then
  `f ≥ b` along the forward trajectories through the closure of the stable set of `C` and at their
  ω-limit points.

## References

* M. W. Hirsch, S. Smale and R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, second edition, Academic Press, 2004, Chapter 9 (gradient systems).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Proposition 2.1.6.
-/

public section

open Bundle Filter Function MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x : M} {K : Set M} {t : ℝ}

/-- The maximal integral curve of `-grad f` is `C¹` on its interval of definition. -/
theorem contMDiffOn_maximalIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ContMDiffOn 𝓘(ℝ) I 1 (maximalIntegralCurve (-mgradient I f) x)
      (maximalIntegralCurveInterval (-mgradient I f) x) :=
  (contMDiffOn_two_of_isMIntegralCurveOn
    (isMIntegralCurveOn_maximalIntegralCurve (contMDiff_neg_mgradient_one hf))
    fun _ _ ↦ (contMDiff_neg_mgradient_one hf).contMDiffAt).of_le one_le_two

/-- **Reversing time in a global negative gradient trajectory.** If the maximal integral curve of
`-grad f` through `x` is defined for all time, then run backwards it is the maximal integral curve
of `-grad (-f)` through `x`. -/
theorem maximalIntegralCurve_neg_mgradient_neg (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hγ : IsMIntegralCurve (maximalIntegralCurve (-mgradient I f) x) (-mgradient I f)) :
    maximalIntegralCurve (-mgradient I (-f)) x =
      maximalIntegralCurve (-mgradient I f) x ∘ (· * -1) := by
  have hrev : IsMIntegralCurve (maximalIntegralCurve (-mgradient I f) x ∘ (· * -1))
      (-mgradient I (-f)) := by
    convert hγ.comp_mul (-1) using 1
    funext y
    simp [mgradient_neg]
  funext t
  simpa only [Function.comp_apply, zero_mul, maximalIntegralCurve_zero] using
    hrev.maximalIntegralCurve_eq (contMDiff_neg_mgradient_one (f := -f) hf.neg) t

/-- **Reversing time in a forward negative gradient trajectory.** If the maximal integral curve of
`-grad f` through `x` is defined for all positive time, then for `t ≤ 0` the maximal integral curve
of `-grad (-f)` through `x` at time `t` is the trajectory of `-grad f` at time `-t`. Unlike
`TauCeti.maximalIntegralCurve_neg_mgradient_neg`, the flow of `-grad f` need not be complete. -/
theorem maximalIntegralCurve_neg_mgradient_neg_of_nonpos (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x) (ht : t ≤ 0) :
    maximalIntegralCurve (-mgradient I (-f)) x t =
      maximalIntegralCurve (-mgradient I f) x (-t) := by
  -- The trajectory of `-grad f` is defined on a ray `(l, ∞)` with `l < 0`.
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (isOpen_maximalIntegralCurveInterval.mem_nhds (hx (le_refl (0 : ℝ))))
  have hray : Ioi l ⊆ maximalIntegralCurveInterval (-mgradient I f) x := fun s hs ↦
    (lt_or_ge s u).elim (fun hsu ↦ hlu ⟨hs, hsu⟩) fun hsu ↦ hx (hu.le.trans hsu)
  -- Reversing time turns it into an integral curve of `-grad (-f)` through `x` on `(-∞, -l)`.
  have hcurve : IsMIntegralCurveOn (maximalIntegralCurve (-mgradient I f) x ∘ (· * -1))
      (-mgradient I (-f)) (Iio (-l)) := by
    have h := ((isMIntegralCurveOn_maximalIntegralCurve
      (contMDiff_neg_mgradient_one hf)).mono hray).comp_mul (-1)
    have h2 : (-1 : ℝ) • -mgradient I f = -mgradient I (-f) := by
      funext y
      simp [mgradient_neg]
    rw [h2] at h
    exact h.mono fun s hs ↦ by rw [mem_ofPred_eq, mem_Ioi]; linarith [mem_Iio.1 hs]
  have h := (hcurve.mono (Ioo_subset_Iio_self (a := t - 1) (b := -l))).eqOn_maximalIntegralCurve
    (x := x) (contMDiff_neg_mgradient_one (f := -f) hf.neg) ⟨by linarith, by linarith⟩
    (by simp [maximalIntegralCurve_zero])
    (show t ∈ Ioo (t - 1) (-l) from ⟨by linarith, by linarith⟩)
  simpa only [Function.comp_apply, mul_neg_one] using h

/-! ### Energy dissipation -/

/-- **Energy dissipation along a negative gradient trajectory.** Along the maximal integral curve
`γ` of `-grad f`, the function `f` has derivative `-‖grad f (γ t)‖²`. -/
theorem hasDerivAt_comp_maximalIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (ht : t ∈ maximalIntegralCurveInterval (-mgradient I f) x) :
    HasDerivAt (fun s ↦ f (maximalIntegralCurve (-mgradient I f) x s))
      (-‖mgradient I f (maximalIntegralCurve (-mgradient I f) x t)‖ ^ 2) t := by
  have hγ := ((isMIntegralCurveOn_maximalIntegralCurve
    (contMDiff_neg_mgradient_one hf)).isMIntegralCurveAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds ht)).hasMFDerivAt
  have h := hasDerivAt_comp_curve ((hf.mdifferentiable (by norm_num)) _) hγ
  rwa [Pi.neg_apply, mvfderiv_apply_neg_mgradient] at h

/-- **Energy monotonicity.** The function `f` is antitone along the maximal integral curve of its
negative gradient. -/
theorem antitoneOn_comp_maximalIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    AntitoneOn (fun s ↦ f (maximalIntegralCurve (-mgradient I f) x s))
      (maximalIntegralCurveInterval (-mgradient I f) x) := by
  have hderiv := fun s (hs : s ∈ maximalIntegralCurveInterval (-mgradient I f) x) ↦
    hasDerivAt_comp_maximalIntegralCurve_neg_mgradient hf hs
  have hint : interior (maximalIntegralCurveInterval (-mgradient I f) x) =
      maximalIntegralCurveInterval (-mgradient I f) x :=
    isOpen_maximalIntegralCurveInterval.interior_eq
  refine antitoneOn_of_deriv_nonpos ordConnected_maximalIntegralCurveInterval.convex
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [hint]
  · exact fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hderiv s hs).deriv, neg_nonpos]
    positivity

/-- **A forward trajectory stays in the sublevel of its initial point.** The forward part of the
maximal integral curve of `-grad f` through `x` lies in the sublevel `{y | f y ≤ f x}`. -/
theorem mapsTo_maximalIntegralCurve_neg_mgradient_preimage_Iic (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    MapsTo (maximalIntegralCurve (-mgradient I f) x)
      (maximalIntegralCurveInterval (-mgradient I f) x ∩ Ici 0) (f ⁻¹' Iic (f x)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rintro s ⟨hs, hs0⟩
  have h0 := zero_mem_maximalIntegralCurveInterval (x := x)
    (contMDiff_neg_mgradient_one hf).contMDiffAt
  have h : f (maximalIntegralCurve (-mgradient I f) x s) ≤
      f (maximalIntegralCurve (-mgradient I f) x 0) :=
    antitoneOn_comp_maximalIntegralCurve_neg_mgradient hf h0 hs hs0
  rwa [maximalIntegralCurve_zero] at h

omit [T2Space M] [IsManifold I 2 M] [BoundarylessManifold I M]
  [IsContMDiffRiemannianBundle I 1 E fun x : M ↦ TangentSpace I x] in
/-- **Critical points are zeros of the negative gradient.** -/
theorem neg_mgradient_eq_zero_of_mem_criticalPoints [IsManifold I 1 M] {p : M}
    (hp : p ∈ criticalPoints I f) : (-mgradient I f) p = 0 := by
  rwa [Pi.neg_apply, neg_eq_zero, mgradient_eq_zero_iff, ← mem_criticalPoints]

section Flow

variable {φ : Flow ℝ M}

/-- **The orbits of a flow of `-grad f` are the negative gradient trajectories.** If the orbits
`t ↦ φ t x` of a flow `φ` are integral curves of `-grad f`, then they are the maximal integral
curves of `-grad f`. -/
theorem apply_eq_maximalIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hφ : ∀ x, IsMIntegralCurve (fun t ↦ φ t x) (-mgradient I f)) (t : ℝ) (x : M) :
    φ t x = maximalIntegralCurve (-mgradient I f) x t :=
  Flow.apply_eq_maximalIntegralCurve (contMDiff_neg_mgradient_one hf) hφ t x

omit [T2Space M] [BoundarylessManifold I M] in
/-- A critical point is fixed by a flow if its orbit is an integral curve of the negative
gradient. -/
theorem apply_eq_self_of_mem_criticalPoints_of_isMIntegralCurve_neg_mgradient
    {p : M} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hφ : IsMIntegralCurve (fun t ↦ φ t p) (-mgradient I f)) (hp : p ∈ criticalPoints I f)
    (t : ℝ) : φ t p = p :=
  Flow.apply_eq_self_of_eq_zero (contMDiff_neg_mgradient_one hf).contMDiffAt hφ
    (neg_mgradient_eq_zero_of_mem_criticalPoints hp) t

/-- **Energy monotonicity along a flow of `-grad f`.** If the orbits of a flow `φ` are integral
curves of `-grad f`, then `f` decreases along them. -/
theorem antitone_comp_apply_of_isMIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hφ : ∀ x, IsMIntegralCurve (fun t ↦ φ t x) (-mgradient I f)) (x : M) :
    Antitone fun t ↦ f (φ t x) := by
  have h := antitoneOn_comp_maximalIntegralCurve_neg_mgradient (x := x) hf
  rw [(hφ x).maximalIntegralCurveInterval_eq_univ (Flow.map_zero_apply φ x), antitoneOn_univ] at h
  simpa only [apply_eq_maximalIntegralCurve_neg_mgradient hf hφ] using h

end Flow

/-- The function `-f` increases along a negative gradient trajectory at rate `‖grad f‖²`. -/
private theorem hasDerivAt_neg_comp_maximalIntegralCurve_neg_mgradient
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (ht : t ∈ maximalIntegralCurveInterval (-mgradient I f) x) :
    HasDerivAt (fun s ↦ -f (maximalIntegralCurve (-mgradient I f) x s))
      (‖mgradient I f (maximalIntegralCurve (-mgradient I f) x t)‖ ^ 2) t := by
  have h := (hasDerivAt_comp_maximalIntegralCurve_neg_mgradient hf ht).neg
  rw [neg_neg] at h
  exact h

/-- The velocity of the maximal integral curve of `-grad f` is `-grad f`. -/
theorem curveVelocity_maximalIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (ht : t ∈ maximalIntegralCurveInterval (-mgradient I f) x) :
    curveVelocity I (maximalIntegralCurve (-mgradient I f) x) t =
      -mgradient I f (maximalIntegralCurve (-mgradient I f) x t) := by
  rw [← curveVelocityWithin_univ]
  exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
    ((isMIntegralCurveOn_maximalIntegralCurve (contMDiff_neg_mgradient_one hf)).isMIntegralCurveAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds ht)).hasMFDerivAt.hasMFDerivWithinAt
    uniqueDiffWithinAt_univ

/-- **The energy identity on a bounded time interval.** Between two times `a` and `b` of its
interval of definition, the energy `½ ∫ ‖γ'‖²` of the maximal integral curve `γ` of `-grad f` is
half the drop `f (γ a) - f (γ b)`. -/
theorem energy_maximalIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f) {a b : ℝ}
    (hab : uIcc a b ⊆ maximalIntegralCurveInterval (-mgradient I f) x) :
    energy I (maximalIntegralCurve (-mgradient I f) x) a b =
      (f (maximalIntegralCurve (-mgradient I f) x a) -
        f (maximalIntegralCurve (-mgradient I f) x b)) / 2 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  set γ := maximalIntegralCurve (-mgradient I f) x
  -- the speed `‖γ'‖ = ‖grad f ∘ γ‖` is continuous, as the norm of a continuous section along `γ`
  have hcont : ContinuousOn (fun s ↦ ‖curveVelocity I γ s‖ ^ 2) (uIcc a b) := by
    refine (((continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp_continuousOn
      ((contMDiff_neg_mgradient_one hf).continuous.comp_continuousOn
        (isMIntegralCurveOn_maximalIntegralCurve
          (contMDiff_neg_mgradient_one hf)).continuousOn)).pow 2).congr ?_ |>.mono hab
    intro s hs
    simp [γ, curveVelocity_maximalIntegralCurve_neg_mgradient hf hs]
  rw [energy_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -f (γ s))
    (fun s hs ↦ ?_) hcont.intervalIntegrable]
  · ring
  rw [curveVelocity_maximalIntegralCurve_neg_mgradient hf (hab hs), norm_neg]
  exact hasDerivAt_neg_comp_maximalIntegralCurve_neg_mgradient hf (hab hs)

/-! ### Crossing a band -/

/-- **Linear decrease where the gradient is long.** If `‖grad f‖² ≥ c` along the maximal integral
curve `γ` of `-grad f` through `x` at all times of `[0, t]`, then `f (γ t) ≤ f x - c t`. -/
theorem comp_maximalIntegralCurve_neg_mgradient_le_sub_mul (hf : ContMDiff I 𝓘(ℝ) 2 f) {c : ℝ}
    (ht : t ∈ maximalIntegralCurveInterval (-mgradient I f) x) (ht0 : 0 ≤ t)
    (hc : ∀ s ∈ Icc 0 t,
      c ≤ ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x s)‖ ^ 2) :
    f (maximalIntegralCurve (-mgradient I f) x t) ≤ f x - c * t := by
  set γ := maximalIntegralCurve (-mgradient I f) x
  have hsub : Icc 0 t ⊆ maximalIntegralCurveInterval (-mgradient I f) x :=
    ordConnected_maximalIntegralCurveInterval.out (zero_mem_maximalIntegralCurveInterval_of_mem ht)
      ht
  -- On `[0, t]` the derivative `-‖grad f (γ s)‖²` of `s ↦ f (γ s)` is at most `-c`.
  have hderiv : ∀ s ∈ Icc 0 t, HasDerivAt (fun s ↦ f (γ s)) (-‖mgradient I f (γ s)‖ ^ 2) s :=
    fun s hs ↦ hasDerivAt_comp_maximalIntegralCurve_neg_mgradient hf (hsub hs)
  have h := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le (C := -c)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hderiv s (interior_subset hs)).deriv]
      linarith [hc s (interior_subset hs)])
    0 ⟨le_rfl, ht0⟩ t ⟨ht0, le_rfl⟩ ht0
  simp only [γ, maximalIntegralCurve_zero] at h
  linarith

/-- **Crossing a band where the gradient is long.** Suppose that `‖grad f‖² ≥ c` on the band
`f⁻¹[a, b]` and that `f x ≤ b`. Then at every time `t ≥ 0` of its interval with `c t > b - a`, the
maximal integral curve of `-grad f` through `x` lies strictly below the level `a`: it cannot stay
in the band for that long, since there `f` decreases at rate at least `c` along it. -/
theorem comp_maximalIntegralCurve_neg_mgradient_lt (hf : ContMDiff I 𝓘(ℝ) 2 f) {a b c : ℝ}
    (hc : ∀ y, a ≤ f y → f y ≤ b → c ≤ ‖mgradient I f y‖ ^ 2) (hx : f x ≤ b)
    (ht : t ∈ maximalIntegralCurveInterval (-mgradient I f) x) (ht0 : 0 ≤ t)
    (hct : b - a < c * t) :
    f (maximalIntegralCurve (-mgradient I f) x t) < a := by
  have hsub : Icc 0 t ⊆ maximalIntegralCurveInterval (-mgradient I f) x :=
    ordConnected_maximalIntegralCurveInterval.out (zero_mem_maximalIntegralCurveInterval_of_mem ht)
      ht
  by_contra! h
  -- Up to the time `t` the trajectory stays in the band `f⁻¹[a, b]`, since `f` decreases along it.
  have hband : ∀ s ∈ Icc 0 t,
      c ≤ ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x s)‖ ^ 2 := by
    intro s hs
    have hle : f (maximalIntegralCurve (-mgradient I f) x s) ≤ f x :=
      mapsTo_maximalIntegralCurve_neg_mgradient_preimage_Iic hf ⟨hsub hs, hs.1⟩
    exact hc _ (h.trans (antitoneOn_comp_maximalIntegralCurve_neg_mgradient hf (hsub hs) ht hs.2))
      (hle.trans hx)
  linarith [comp_maximalIntegralCurve_neg_mgradient_le_sub_mul hf ht ht0 hband]

/-- **Crossing a compact band without critical points.** If the band `f⁻¹[a, b]` is compact and
contains no critical point of `f`, there is a time `T` such that, for every point `x` with
`f x ≤ b`, the maximal integral curve of `-grad f` through `x` lies strictly below the level `a` at
every time `t ≥ T` of its interval. The time is uniform in `x`: on the band, `‖grad f‖²` is bounded
below by a positive constant `c`, and any `T > max 0 ((b - a) / c)` will do. -/
theorem exists_forall_comp_maximalIntegralCurve_neg_mgradient_lt (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {a b : ℝ} (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ y, a ≤ f y → f y ≤ b → mfderiv I 𝓘(ℝ) f y ≠ 0) :
    ∃ T, ∀ x, f x ≤ b → ∀ t ∈ maximalIntegralCurveInterval (-mgradient I f) x, T ≤ t →
      f (maximalIntegralCurve (-mgradient I f) x t) < a := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  -- On the compact band, `‖grad f‖²` attains a positive minimum `c`.
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ y, a ≤ f y → f y ≤ b → c ≤ ‖mgradient I f y‖ ^ 2 := by
    rcases (f ⁻¹' Icc a b).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y ha hb ↦ (he.subset (mem_preimage.2 ⟨ha, hb⟩)).elim⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hcompact.exists_isMinOn hne
      (continuous_norm_sq_mgradient (hf.of_le one_le_two)).continuousOn
    have hne₀ : mgradient I f y₀ ≠ 0 := by
      rw [Ne, mgradient_eq_zero_iff, ← mem_criticalPoints, mem_criticalPoints_iff_mfderiv_eq_zero]
      exact hreg y₀ hy₀.1 hy₀.2
    exact ⟨_, pow_pos (norm_pos_iff.2 hne₀) 2, fun y ha hb ↦ isMinOn_iff.1 hmin y ⟨ha, hb⟩⟩
  refine ⟨max 0 ((b - a) / c) + 1, fun x hx t ht hTt ↦
    comp_maximalIntegralCurve_neg_mgradient_lt hf hc hx ht ?_ ?_⟩
  · linarith [le_max_left 0 ((b - a) / c)]
  · exact (div_lt_iff₀' hc0).1 (by linarith [le_max_right 0 ((b - a) / c)])

variable (hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x) {c : ℝ}
  (hc : Tendsto (fun s ↦ f (maximalIntegralCurve (-mgradient I f) x s)) atTop (𝓝 c))
include hx hc

/-- **The energy of a forward trajectory is finite.** If the maximal integral curve of `-grad f`
through `x` exists for all positive time and `f` has a limit along it, then `‖grad f‖²` is
integrable along it on `(0, ∞)`. -/
theorem integrableOn_Ioi_norm_mgradient_sq_maximalIntegralCurve (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    IntegrableOn (fun s ↦ ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x s)‖ ^ 2)
      (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (g := fun s ↦ -f (maximalIntegralCurve (-mgradient I f) x s))
    (fun _ hs ↦ hasDerivAt_neg_comp_maximalIntegralCurve_neg_mgradient hf (hx hs))
    (fun _ _ ↦ by positivity) hc.neg

/-- **The energy identity.** If the maximal integral curve of `-grad f` through `x` exists for all
positive time and `f` tends to `c` along it, then `∫₀^∞ ‖grad f (γ t)‖² dt = f x - c`. -/
theorem integral_Ioi_norm_mgradient_sq_maximalIntegralCurve (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∫ s in Ioi 0, ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x s)‖ ^ 2 = f x - c := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun s ↦ -f (maximalIntegralCurve (-mgradient I f) x s))
    (fun _ hs ↦ hasDerivAt_neg_comp_maximalIntegralCurve_neg_mgradient hf (hx hs))
    (fun _ _ ↦ by positivity) hc.neg, maximalIntegralCurve_zero]
  ring

omit hx hc

omit [T2Space M] [IsManifold I 2 M] [BoundarylessManifold I M]
  [IsContMDiffRiemannianBundle I 1 E fun x : M ↦ TangentSpace I x] in
/-- **A forward trajectory converging to a critical point exists for all positive time.** If the
maximal integral curve of `-grad f` through `x` converges to a critical point `p` of `f`, it is
defined on `[0, ∞)`, since `p` is a zero of `-grad f`. -/
theorem Ici_subset_maximalIntegralCurveInterval_neg_mgradient_of_tendsto [IsManifold I 1 M]
    {p : M} (hp : p ∈ criticalPoints I f)
    (hconv : Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p)) :
    Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x :=
  Ici_subset_maximalIntegralCurveInterval_of_tendsto
    (neg_mgradient_eq_zero_of_mem_criticalPoints hp) hconv

/-- **The value at an ω-limit point bounds `f` from below along the trajectory.** If the maximal
integral curve `γ` of `-grad f` through `x` exists for all positive time and `z` is a cluster point
of `γ t` as `t → ∞`, then `f z ≤ f (γ t)` for every `t ≥ 0`, since `f` decreases along `γ`. -/
theorem le_comp_maximalIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x) {z : M}
    (hz : MapClusterPt z atTop (maximalIntegralCurve (-mgradient I f) x)) (ht : 0 ≤ t) :
    f z ≤ f (maximalIntegralCurve (-mgradient I f) x t) :=
  (isClosed_le hf.continuous continuous_const).mem_of_mapClusterPt hz <| by
    filter_upwards [eventually_ge_atTop t] with s hs
    exact antitoneOn_comp_maximalIntegralCurve_neg_mgradient hf (hx ht) (hx (ht.trans hs)) hs

/-- **Along a forward trajectory, `f` tends to its value at every ω-limit point.** If the maximal
integral curve `γ` of `-grad f` through `x` exists for all positive time and `z` is a cluster point
of `γ t` as `t → ∞`, then `f (γ t)` tends to `f z`. -/
theorem tendsto_comp_maximalIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x) {z : M}
    (hz : MapClusterPt z atTop (maximalIntegralCurve (-mgradient I f) x)) :
    Tendsto (fun s ↦ f (maximalIntegralCurve (-mgradient I f) x s)) atTop (𝓝 (f z)) := by
  set γ := maximalIntegralCurve (-mgradient I f) x
  -- The function `f` is antitone along the forward trajectory and bounded below by `f z`.
  have hg := tendsto_atTop_ciInf_of_antitoneOn_Ici
    ((antitoneOn_comp_maximalIntegralCurve_neg_mgradient hf).mono hx)
    ⟨f z, by rintro _ ⟨s, hs, rfl⟩; exact le_comp_maximalIntegralCurve_neg_mgradient hf hx hz hs⟩
  -- The limit is the value of `f` at the cluster point `z`.
  have hne : NeBot (𝓝 (f z) ⊓ 𝓝 (⨅ s : Ici (0 : ℝ), f (γ s))) :=
    NeBot.mono (hz.continuousAt_comp hf.continuous.continuousAt) (inf_le_inf_left _ hg)
  rwa [eq_of_nhds_neBot hne]

/-! ### Trapped trajectories -/

variable (hK : IsCompact K)
  (hmem : MapsTo (maximalIntegralCurve (-mgradient I f) x)
    (maximalIntegralCurveInterval (-mgradient I f) x ∩ Ici 0) K)
include hK hmem

/-- **A trapped forward trajectory exists for all positive time.** If the forward part of the
maximal integral curve of `-grad f` through `x` stays in a compact set, it is defined on `[0, ∞)`.
-/
theorem Ici_subset_maximalIntegralCurveInterval_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x :=
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo
    (contMDiff_neg_mgradient_one hf) hK hmem

/-- **The ω-limit points of a trapped trajectory are critical.** If the forward part of the
maximal integral curve of `-grad f` through `x` stays in a compact set, every cluster point of this
curve as `t → ∞` is a critical point of `f`. -/
theorem mem_criticalPoints_of_mapClusterPt_maximalIntegralCurve_neg_mgradient
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {z : M}
    (hz : MapClusterPt z atTop (maximalIntegralCurve (-mgradient I f) x)) :
    z ∈ criticalPoints I f := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hx := Ici_subset_maximalIntegralCurveInterval_neg_mgradient hK hmem hf
  have hlim := tendsto_comp_maximalIntegralCurve_neg_mgradient hf hx hz
  -- The ω-limit set is invariant under the local flow and `f` is constant on it, so `f` is
  -- constant along the trajectory through `z` near time `0`.
  have hz0 := zero_mem_maximalIntegralCurveInterval (x := z)
    (contMDiff_neg_mgradient_one hf).contMDiffAt
  have hconst : (fun s ↦ f (maximalIntegralCurve (-mgradient I f) z s)) =ᶠ[𝓝 0] fun _ ↦ f z := by
    filter_upwards [isOpen_maximalIntegralCurveInterval.mem_nhds hz0] with s hs
    exact tendsto_nhds_unique (tendsto_comp_maximalIntegralCurve_neg_mgradient hf hx
      (mapClusterPt_atTop_maximalIntegralCurve (contMDiff_neg_mgradient_one hf) hx hz hs)) hlim
  -- Hence the derivative `-‖grad f z‖²` of `f` along that trajectory at time `0` vanishes.
  have hderiv := hasDerivAt_comp_maximalIntegralCurve_neg_mgradient hf hz0
  rw [maximalIntegralCurve_zero] at hderiv
  have h0 := hderiv.unique ((hasDerivAt_const 0 (f z)).congr_of_eventuallyEq hconst)
  rw [neg_eq_zero, sq_eq_zero_iff, norm_eq_zero, mgradient_eq_zero_iff] at h0
  exact mem_criticalPoints.mpr h0

/-- **Convergence of a trapped negative gradient trajectory.** If the forward part of the maximal
integral curve of `-grad f` through `x` stays in a compact set `K` containing only finitely many
critical points of `f`, the trajectory converges to one of these critical points. That it exists for
all positive time is `TauCeti.Ici_subset_maximalIntegralCurveInterval_neg_mgradient`. -/
theorem exists_tendsto_maximalIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hfin : (criticalPoints I f ∩ K).Finite) :
    ∃ p ∈ criticalPoints I f ∩ K,
      Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) := by
  set γ := maximalIntegralCurve (-mgradient I f) x
  have hx := Ici_subset_maximalIntegralCurveInterval_neg_mgradient hK hmem hf
  have hmaps : MapsTo γ (Ici 0) K := fun s hs ↦ hmem ⟨hx hs, hs⟩
  -- The ω-limit set consists of critical points in `K`, of which there are finitely many.
  refine exists_tendsto_atTop_of_setOf_mapClusterPt_subset hK
    ((isMIntegralCurveOn_maximalIntegralCurve
      (contMDiff_neg_mgradient_one hf)).continuousOn.mono hx)
    hmaps hfin fun z hz ↦
      ⟨mem_criticalPoints_of_mapClusterPt_maximalIntegralCurve_neg_mgradient hK hmem hf hz,
        hK.isClosed.mem_of_mapClusterPt hz
          (by filter_upwards [eventually_ge_atTop 0] with s hs using hmaps hs)⟩

omit hK hmem

/-- **Negative gradient trajectories of a proper Morse function converge.** If `f` is a proper
Morse function bounded below, the maximal integral curve of `-grad f` through any point converges
to a critical point of `f`, for any `C¹` Riemannian metric. -/
theorem IsMorse.exists_tendsto_maximalIntegralCurve_neg_mgradient
    (hf : IsMorse I f) (hp : IsProperMap f) (hbdd : BddBelow (range f)) (x : M) :
    ∃ p ∈ criticalPoints I f, Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) := by
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.contMDiff.of_le (by norm_cast)
  obtain ⟨m, hm⟩ := hbdd
  -- The forward trajectory stays in the compact band `m ≤ f ≤ f x`.
  have hmem : MapsTo (maximalIntegralCurve (-mgradient I f) x)
      (maximalIntegralCurveInterval (-mgradient I f) x ∩ Ici 0) (f ⁻¹' Icc m (f x)) :=
    fun s hs ↦
      ⟨hm (mem_range_self _), mapsTo_maximalIntegralCurve_neg_mgradient_preimage_Iic hf2 hs⟩
  obtain ⟨p, hp, htend⟩ := TauCeti.exists_tendsto_maximalIntegralCurve_neg_mgradient
    (hp.isCompact_preimage isCompact_Icc) hmem hf2
    (hf.finite_criticalPoints_inter (hp.isCompact_preimage isCompact_Icc))
  exact ⟨p, hp.1, htend⟩

omit [T2Space M] [BoundarylessManifold I M] in
/-- **The trajectory through a critical point is constant.** For a `C²` function and a `C¹`
metric, the maximal integral curve of `-grad f` through a critical point `p` of `f` stays at `p`. -/
theorem maximalIntegralCurve_neg_mgradient_eq_self (hf : ContMDiff I 𝓘(ℝ) 2 f) {p : M}
    (hp : p ∈ criticalPoints I f) (t : ℝ) : maximalIntegralCurve (-mgradient I f) p t = p := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  rw [maximalIntegralCurve_eq_const_of_eq_zero (contMDiff_neg_mgradient_one hf).contMDiffAt
    (neg_mgradient_eq_zero_of_mem_criticalPoints hp)]

/-! ### The stable set of a set for the negative gradient flow -/

section StableSet

omit [T2Space M] [IsManifold I 2 M] [BoundarylessManifold I M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable [IsManifold I 1 M] {C : Set M}

variable (I) in
/-- The **stable set** of a set `C` for the negative gradient flow of `f`: the points whose maximal
integral curve of `-grad f` exists for all positive time and converges to a point of `C`. -/
def negGradientStableSet (f : M → ℝ) (C : Set M) : Set M :=
  {x | Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x ∧
    ∃ p ∈ C, Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p)}

@[simp]
theorem mem_negGradientStableSet :
    x ∈ negGradientStableSet I f C ↔ Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x ∧
      ∃ p ∈ C, Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) :=
  Iff.rfl

/-- Enlarging `C` enlarges its stable set. -/
@[gcongr]
theorem negGradientStableSet_mono {C' : Set M} (h : C ⊆ C') :
    negGradientStableSet I f C ⊆ negGradientStableSet I f C' := fun _ ⟨hx, p, hp, hxp⟩ ↦
  ⟨hx, p, h hp, hxp⟩

/-- The limit of the trajectory through a point of the stable set of `C` lies in `C`. -/
theorem limUnder_mem_of_mem_negGradientStableSet [T2Space M] [Nonempty M]
    (hx : x ∈ negGradientStableSet I f C) :
    limUnder atTop (maximalIntegralCurve (-mgradient I f) x) ∈ C := by
  obtain ⟨-, p, hp, hxp⟩ := hx
  rwa [hxp.limUnder_eq]

/-- The trajectory through a point of the stable set of `C` converges to its limit. -/
theorem tendsto_limUnder_of_mem_negGradientStableSet [Nonempty M]
    (hx : x ∈ negGradientStableSet I f C) :
    Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop
      (𝓝 (limUnder atTop (maximalIntegralCurve (-mgradient I f) x))) := by
  obtain ⟨-, p, -, hxp⟩ := hx
  exact tendsto_nhds_limUnder ⟨p, hxp⟩

/-- A point whose trajectory of `-grad f` converges to a critical point `p ∈ C` lies in the stable
set of `C`: the trajectory exists for all positive time. -/
theorem mem_negGradientStableSet_of_tendsto {p : M} (hpC : p ∈ C)
    (hp : p ∈ criticalPoints I f)
    (hconv : Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p)) :
    x ∈ negGradientStableSet I f C :=
  mem_negGradientStableSet.2
    ⟨Ici_subset_maximalIntegralCurveInterval_neg_mgradient_of_tendsto hp hconv, p, hpC, hconv⟩

/-- The stable sets of two disjoint sets are disjoint: a trajectory has at most one limit. -/
theorem disjoint_negGradientStableSet [T2Space M] {D : Set M} (h : Disjoint C D) :
    Disjoint (negGradientStableSet I f C) (negGradientStableSet I f D) :=
  Set.disjoint_left.2 fun _ ⟨_, _, hp, hxp⟩ ⟨_, _, hq, hxq⟩ ↦
    Set.disjoint_left.1 h hp (tendsto_nhds_unique hxp hxq ▸ hq)

end StableSet

omit [T2Space M] [BoundarylessManifold I M] in
/-- For a `C²` function and a `C¹` metric, a set of critical points of `f` lies in its own stable
set: the trajectory through a critical point is constant. -/
theorem subset_negGradientStableSet (hf : ContMDiff I 𝓘(ℝ) 2 f) {C : Set M}
    (hC : C ⊆ criticalPoints I f) : C ⊆ negGradientStableSet I f C := fun p hp ↦
  have hconv : Tendsto (maximalIntegralCurve (-mgradient I f) p) atTop (𝓝 p) :=
    tendsto_const_nhds.congr fun t ↦ (maximalIntegralCurve_neg_mgradient_eq_self hf (hC hp) t).symm
  ⟨Ici_subset_maximalIntegralCurveInterval_of_tendsto
    (neg_mgradient_eq_zero_of_mem_criticalPoints (hC hp)) hconv, p, hp, hconv⟩

/-- **Trajectories through the closure of a stable set stay above its level.** For a `C²` function
`f` and a `C¹` metric, if `f ≥ b` on `C`, then along the trajectory of `-grad f` through any point
of the closure of the stable set of `C`, `f` stays at least `b` at every nonnegative time where
the trajectory is defined. -/
theorem le_comp_maximalIntegralCurve_neg_mgradient_of_mem_closure_negGradientStableSet
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {C : Set M} {b : ℝ} (hb : ∀ p ∈ C, b ≤ f p)
    (hx : x ∈ closure (negGradientStableSet I f C))
    (ht : t ∈ maximalIntegralCurveInterval (-mgradient I f) x) (ht₀ : 0 ≤ t) :
    b ≤ f (maximalIntegralCurve (-mgradient I f) x t) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- The value of `f` at time `t` depends continuously on the initial point, the maximal flow
  -- being continuous on its open domain.
  have hcont : ContinuousAt (fun y ↦ f (maximalIntegralCurve (-mgradient I f) y t)) x :=
    hf.continuous.continuousAt.comp <|
      (continuousAt_maximalIntegralCurve (contMDiff_neg_mgradient_one hf) (p := (x, t)) ht).comp
        (f := fun y ↦ (y, t)) (by fun_prop)
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine ge_of_tendsto (hcont.tendsto.mono_left
    (nhdsWithin_le_nhds (s := negGradientStableSet I f C)))
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  -- On the stable set, `f` decreases along the trajectory towards its value at a point of `C`.
  obtain ⟨hyI, p, hp, hyp⟩ := hy
  exact (hb p hp).trans (le_comp_maximalIntegralCurve_neg_mgradient hf hyI hyp.mapClusterPt ht₀)

/-- **The limits of trajectories through the closure of a stable set lie above its level.** For a
`C²` function `f` and a `C¹` metric, if `f ≥ b` on `C`, then every ω-limit point `z` of a forward
trajectory of `-grad f` starting in the closure of the stable set of `C` has `f z ≥ b`. -/
theorem le_apply_of_mapClusterPt_of_mem_closure_negGradientStableSet
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {C : Set M} {b : ℝ} (hb : ∀ p ∈ C, b ≤ f p)
    (hx : x ∈ closure (negGradientStableSet I f C))
    (hxI : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x) {z : M}
    (hz : MapClusterPt z atTop (maximalIntegralCurve (-mgradient I f) x)) : b ≤ f z :=
  ge_of_tendsto (tendsto_comp_maximalIntegralCurve_neg_mgradient hf hxI hz) <| by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact le_comp_maximalIntegralCurve_neg_mgradient_of_mem_closure_negGradientStableSet hf hb hx
      (hxI ht) ht

end TauCeti
