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
without uniqueness.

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
* `MDifferentiable.mapsTo_maximalIntegralCurve_neg_mgradient_preimage_Iic` gives the initial
  sublevel bound at every nonnegative time.
* `IsMIntegralCurveOn.forall_eq_or_forall_pos_of_mapClusterPt_neg_mgradient` gives the
  dichotomy for forward trajectories.
-/

public section

open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped Manifold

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
