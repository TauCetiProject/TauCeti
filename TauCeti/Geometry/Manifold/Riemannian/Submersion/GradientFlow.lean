/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Geometry.Manifold.Morse.ExponentialConvergence
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength.IntegralCurve
import TauCeti.Analysis.Calculus.Lojasiewicz
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Trajectory
import TauCeti.Topology.MapClusterPt
import TauCeti.Topology.Order.Interval.Basic

/-!
# Negative gradient trajectories of a pullback along a Riemannian submersion

Let `f : M → N` be a Riemannian submersion between finite-dimensional `C¹` manifolds and
`g : N → ℝ` a potential. Wherever `g` is differentiable, the gradient of `g ∘ f` is the horizontal
lift of the gradient of `g`
(`TauCeti.IsRiemannianSubmersion.mgradient_comp`). This file draws the consequences for the
negative gradient fields `V = -grad (g ∘ f)` on `M` and `W = -grad g` on `N`. One application is
to a smooth fibre bundle with projection `f` and a Morse function `g` on its base. The critical
submanifolds of the Morse–Bott function `g ∘ f` are the fibres over the critical points of `g`,
used to compare Morse–Bott and Morse homology of fibre bundles.

## Standing assumptions

* For projection of solutions and inclusion of maximal intervals, pointwise Riemannian metrics
  suffice. Neither continuity of the metrics nor the Hausdorff property is required.
* For comparison of maximal trajectories and projection of limits, assume in addition that
  the base `N` is Hausdorff and `C²` with a `C¹` metric. This gives uniqueness downstairs
  wherever `g` is `C²`.
* For length estimates, the global lifting equivalence, convergence of trapped lifts and the
  stable and unstable set identities, assume both manifolds are Hausdorff and `C²` with `C¹`
  metrics. The trapped convergence and decay theorems and the set identities also assume
  that `M` is boundaryless. All other results allow boundaries on both sides, and the base may
  always have boundary.

The local gradient inequalities at a base limit or cluster point `x` are one-sided. In forward
time put `e y = g y - g x`. In backward time put `e y = g x - g y`, the energy difference for
the reversed potential `-g`. In either direction require the power inequality only near `x` at
image points `y` where `e y > 0`, so that even `θ = 0` allows stationary solutions.
The square-gradient inequality is stated for `e y ≥ 0` and is automatic at equality.

## Main results

* **Projection.** If `g` is differentiable along the projected curve, `f` maps an integral curve
  of `V` to one of `W` (`TauCeti.IsRiemannianSubmersion.isMIntegralCurveOn_comp`).
* **Comparison.** Assume `g` is `C²` along the projection of each solution segment from time
  zero to the time under consideration, for times in the lifted domain. The maximal
  trajectories agree after projection whenever existence on the base implies existence of
  the lift, including times outside both intervals
  (`TauCeti.IsRiemannianSubmersion.apply_maximalIntegralCurve`). If a prescribed base
  trajectory `c` is defined on an interval containing zero and `c 0 = f z`, it agrees with the
  projection of the lifted trajectory through `z` on their common interval. The curve `c` must
  be continuous on the interval and solve the gradient equation on its interior together with
  zero. Each projected segment needs regularity up to, but excluding, its terminal time
  (`TauCeti.IsRiemannianSubmersion.eqOn_comp_maximalIntegralCurve_of_isMIntegralCurveOn`).
* **Length.** Check `C²` regularity of `g` along projections of solution segments from zero
  to times inside the open integration interval where the lift exists. Its length is
  the integral of the base speed over this intersection
  (`TauCeti.IsRiemannianSubmersion.pathELength_maximalIntegralCurve_eq_setLIntegral`).
  In particular the lengths agree when the lift exists at every interior time where the base
  trajectory does (`TauCeti.IsRiemannianSubmersion.pathELength_maximalIntegralCurve`).
* **Lifting.** Suppose `g` is `C²` at every point of the image of `f` and each lift starting
  over a global trajectory of `W` exists for all time.
  Then global trajectories of `V` correspond bijectively to pairs of a global trajectory `c`
  of `W` and a point over `c 0` (`TauCeti.IsRiemannianSubmersion.liftIntegralCurveEquiv`).
  The correspondence sends `γ` to `(f ∘ γ, γ 0)`. The lift of `(c, z)` is the maximal trajectory
  of `V` through `z`.
* **Convergence of trapped lifts.** Suppose `M` is boundaryless, `g` is `C²` at each image point
  and the base trajectory has a cluster point `x` in forward or backward time. Assume the
  one-sided Łojasiewicz inequality `c * (e y) ^ θ ≤ ‖grad g y‖` with `c > 0` and `θ < 1`. A lift
  trapped in a compact set in that time direction converges to a point of the fibre over `x`
  (`TauCeti.IsRiemannianSubmersion.exists_tendsto_maximalIntegralCurve_neg_mgradient_comp`,
  `TauCeti.IsRiemannianSubmersion.exists_tendsto_atBot_maximalIntegralCurve_neg_mgradient_comp`).
  Compactness gives a cluster point of the lift over `x`. The gradient norms agree, so the
  inequality pulls back.
* **Exponential decay.** In the trapped setting, if the one-sided square-gradient inequality
  `λ * e y ≤ ‖grad g y‖²` holds for some `λ > 0`, the Riemannian distance to the limit has an
  exponential upper bound for all sufficiently large positive times in the forward case and
  all sufficiently negative times in the backward case. This applies in particular at a
  nondegenerate critical point
  (`TauCeti.IsRiemannianSubmersion.` +
  `exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp`,
  `TauCeti.IsRiemannianSubmersion.` +
  `exists_tendsto_atBot_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp`).
* **Tail length.** Suppose the base trajectory converges to `x`. For all sufficiently large
  times in the lifted domain, assume `g` is `C²` along projections of solution segments from
  zero to that time. Assume lower semicontinuity at `x` within the image and the forward
  one-sided inequality there with `c > 0` and `θ < 1`. These bound the length after `t` for all
  sufficiently large `t`. If the lift misses a nonnegative time, this length eventually vanishes.
  Neither manifold needs to be compact
  (`TauCeti.IsRiemannianSubmersion.` +
  `eventually_pathELength_maximalIntegralCurve_neg_mgradient_comp_le_rpow`). For `θ = 1 / 2`
  the length after `t` is at most a constant times the square root of the positive part of
  the energy excess at `t` for all sufficiently large `t`
  (`TauCeti.IsRiemannianSubmersion.` +
  `exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient_comp`).
* **Stable and unstable sets.** Suppose `M` is boundaryless, `g` is `C²` at each image point
  and the one-sided inequality with `c > 0` and `θ < 1` holds at `x` in the chosen direction.
  Require a compact trap for each lift over a trajectory that exists on the entire time ray
  and converges to `x`. The stable and unstable sets of the fibre are the preimages of those
  of `x`. Membership requires existence on the corresponding ray on both sides
  (`TauCeti.IsRiemannianSubmersion.negGradientStableSet_comp`,
  `TauCeti.IsRiemannianSubmersion.` +
  `setOf_Iic_subset_and_exists_tendsto_atBot_maximalIntegralCurve_neg_mgradient_comp`).
* **Default extensions.** If the base trajectory misses a time on that ray, both selected
  curves eventually equal their initial points. To compare convergence alone, assume also
  that for points over `x`, eventually in the chosen direction, existence on the base implies
  existence of the lift
  (`TauCeti.IsRiemannianSubmersion.setOf_exists_tendsto_maximalIntegralCurve_neg_mgradient_comp`,
  `TauCeti.IsRiemannianSubmersion.` +
  `setOf_exists_tendsto_atBot_maximalIntegralCurve_neg_mgradient_comp`).

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the Morse–Bott function pulled back from the base of a
  fibre bundle).
* B. O'Neill, *The fundamental equations of a submersion*, Michigan Math. J. 13 (1966),
  459–469, §1.
-/

public section

open Bundle Filter Function MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti

namespace IsRiemannianSubmersion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {g : N → ℝ}

/-- The pullback is `C²` if the function is `C²` at the points of the image. -/
private theorem contMDiff_comp (h : IsRiemannianSubmersion I J f)
    (hg : ∀ x, ContMDiffAt J 𝓘(ℝ) 2 g (f x)) :
    ContMDiff I 𝓘(ℝ) 2 (g ∘ f) :=
  fun x ↦ (hg x).comp x (h.isSubmersion.contMDiff.of_le (by simp) x)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-! ### Projection of trajectories -/

section Projection

variable [IsManifold I 1 M] [IsManifold J 1 N] (h : IsRiemannianSubmersion I J f)
include h

/-- **Trajectories project to trajectories.** A Riemannian submersion `f` maps every integral
curve of `-grad (g ∘ f)` to an integral curve of `-grad g` if `g` is differentiable at the
points of the projected curve. -/
theorem isMIntegralCurveOn_comp {γ : ℝ → M} {s : Set ℝ}
    (hg : ∀ t ∈ s, MDifferentiableAt J 𝓘(ℝ) g (f (γ t)))
    (hγ : IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) s) :
    IsMIntegralCurveOn (f ∘ γ) (-mgradient J g) s :=
  hγ.map_of_mfderiv_eq (W := -mgradient J g)
    (fun _ _ ↦ h.isSubmersion.contMDiff.mdifferentiableAt (by simp))
    fun t ht ↦ h.mfderiv_neg_mgradient_comp (hg t ht)

/-- A Riemannian submersion `f` maps a global integral curve of `-grad (g ∘ f)` to a global
integral curve of `-grad g` if `g` is differentiable along the projected curve. -/
theorem isMIntegralCurve_comp {γ : ℝ → M}
    (hg : ∀ t, MDifferentiableAt J 𝓘(ℝ) g (f (γ t)))
    (hγ : IsMIntegralCurve γ (-mgradient I (g ∘ f))) :
    IsMIntegralCurve (f ∘ γ) (-mgradient J g) :=
  isMIntegralCurve_iff_isMIntegralCurveOn.2
    (h.isMIntegralCurveOn_comp (fun t _ ↦ hg t) (isMIntegralCurve_iff_isMIntegralCurveOn.1 hγ))

/-- The lifted trajectory through `z` exists at most as long as the trajectory through `f z`.
It suffices that `g` be differentiable along the projection of each solution through `z`
on an open interval containing zero. -/
theorem maximalIntegralCurveInterval_subset {z : M}
    (hg : ∀ {γ : ℝ → M} {a b : ℝ}, IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) (Ioo a b) →
      γ 0 = z → 0 ∈ Ioo a b → ∀ t ∈ Ioo a b, MDifferentiableAt J 𝓘(ℝ) g (f (γ t))) :
    maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ⊆
      maximalIntegralCurveInterval (-mgradient J g) (f z) := by
  intro t ht
  obtain ⟨γ, a, b, hγ, hz, h0, ht', -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  exact (h.isMIntegralCurveOn_comp (hg hγ hz h0) hγ).subset_maximalIntegralCurveInterval
    h0 (congrArg f hz) ht'

-- After finite escape downstairs both default extensions return to their starting points.
private theorem exists_tendsto_of_not_subset_maximalIntegralCurveInterval
    (hg : ∀ z, MDifferentiableAt J 𝓘(ℝ) g (f z))
    {s : Set ℝ} {l : Filter ℝ} [l.NeBot]
    {x : N} {z : M} (hconv : Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) l (𝓝 x))
    (hray : ¬ s ⊆ maximalIntegralCurveInterval (-mgradient J g) (f z))
    (hbase : maximalIntegralCurve (-mgradient J g) (f z) =ᶠ[l] fun _ ↦ f z)
    (hlift : ¬ s ⊆ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z →
      maximalIntegralCurve (-mgradient I (g ∘ f)) z =ᶠ[l] fun _ ↦ z) :
    ∃ p ∈ f ⁻¹' {x}, Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) l (𝓝 p) := by
  have hsub := h.maximalIntegralCurveInterval_subset (g := g) (z := z)
    fun {γ _ _} _ _ _ t _ ↦ hg (γ t)
  have : T1Space N := J.t1Space N
  have hzx := tendsto_const_nhds_iff.mp (hconv.congr' hbase)
  have heq := hlift fun hfull ↦ hray (hfull.trans hsub)
  exact ⟨z, mem_preimage.mpr (mem_singleton_iff.mpr hzx), tendsto_const_nhds.congr' heq.symm⟩

end Projection

section Flow

variable [IsManifold J 2 N] [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [T2Space N] (h : IsRiemannianSubmersion I J f)
include h

-- Extend regularity just past the segment to compare both values and velocities.
private theorem exists_regular_projection [IsManifold I 1 M] {z : M} {t : ℝ}
    (hmem : t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z)
    (hseg : ∀ γ : ℝ → M, IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) (uIcc 0 t) → γ 0 = z →
      ∀ u ∈ uIcc 0 t, ContMDiffAt J 𝓘(ℝ) 2 g (f (γ u))) :
    ∃ γ : ℝ → M, ∃ a b : ℝ, IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) (Ioo a b) ∧
      γ 0 = z ∧ 0 ∈ Ioo a b ∧ t ∈ Ioo a b ∧ maximalIntegralCurve (-mgradient I (g ∘ f)) z t = γ t ∧
      (∀ u ∈ Ioo a b, ContMDiffAt J 𝓘(ℝ) 2 g (f (γ u))) ∧
      IsMIntegralCurveOn (f ∘ γ) (-mgradient J g) (Ioo a b) ∧
      EqOn (maximalIntegralCurve (-mgradient J g) (f z)) (f ∘ γ) (Ioo a b) := by
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  obtain ⟨γ, a, b, hγ, hzero, h0, ht', heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq hmem
  have hsub := ordConnected_Ioo.uIcc_subset h0 ht'
  have hg := hseg γ (hγ.mono hsub) hzero
  -- The C² locus is open. Thus the projected solution extends slightly past both endpoints,
  -- even if the target has boundary and the potential is singular off this segment.
  let U := {y | ContMDiffAt J 𝓘(ℝ) 2 g y}
  have hU : IsOpen U := isOpen_setOfPred_contMDiffAt (by simp)
  have hopen : IsOpen (Ioo a b ∩ (f ∘ γ) ⁻¹' U) :=
    (h.isSubmersion.contMDiff.continuous.comp_continuousOn hγ.continuousOn).isOpen_inter_preimage
      isOpen_Ioo hU
  obtain ⟨r, s, hseg', hrs⟩ := hopen.exists_Ioo_subset_of_uIcc_subset
    (subset_inter hsub (fun u hu ↦ hg u hu))
  have hreg : ∀ u ∈ Ioo r s, ContMDiffAt J 𝓘(ℝ) 2 g (f (γ u)) := fun _ hu ↦ (hrs hu).2
  have hp := h.isMIntegralCurveOn_comp (fun u hu ↦ (hreg u hu).mdifferentiableAt two_ne_zero)
    (hγ.mono (hrs.trans inter_subset_left))
  have h0' := hseg' left_mem_uIcc
  exact ⟨γ, r, s, hγ.mono (hrs.trans inter_subset_left), hzero, h0',
    hseg' right_mem_uIcc, heq, hreg, hp, hp.eqOn_maximalIntegralCurve
      (fun u hu ↦ (hreg u hu).neg_mgradient_one) h0' (congrArg f hzero)⟩

section

variable [IsManifold I 1 M]

/-- **Projection of a trajectory at one time.** Assume `g` is `C²` along projections of solution
segments from zero to `t`. It suffices that existence downstairs at `t` implies existence upstairs.
If both trajectories are undefined at `t`, they take their initial values and no regularity
is needed. -/
theorem apply_maximalIntegralCurve {z : M} {t : ℝ}
    (hseg : t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z →
      ∀ γ : ℝ → M, IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) (uIcc 0 t) → γ 0 = z →
        ∀ u ∈ uIcc 0 t, ContMDiffAt J 𝓘(ℝ) 2 g (f (γ u)))
    (ht : t ∈ maximalIntegralCurveInterval (-mgradient J g) (f z) →
      t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    f (maximalIntegralCurve (-mgradient I (g ∘ f)) z t) =
      maximalIntegralCurve (-mgradient J g) (f z) t := by
  by_cases hmem : t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z
  case neg =>
    rw [maximalIntegralCurve_eq_of_not_mem hmem, maximalIntegralCurve_eq_of_not_mem (mt ht hmem)]
  obtain ⟨γ, a, b, -, -, -, ht', heq, -, -, hproj⟩ :=
    h.exists_regular_projection hmem (hseg hmem)
  rw [heq, hproj ht', comp_apply]

/-- **Projection at all times.** A lift projects to the base trajectory if it exists throughout
the base interval and `g` is `C²` along projected solution segments in the lift's interval. -/
theorem comp_maximalIntegralCurve {z : M}
    (hseg : ∀ t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z,
      ∀ γ : ℝ → M, IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) (uIcc 0 t) → γ 0 = z →
        ∀ u ∈ uIcc 0 t, ContMDiffAt J 𝓘(ℝ) 2 g (f (γ u)))
    (hz : maximalIntegralCurveInterval (-mgradient J g) (f z) ⊆
      maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    f ∘ maximalIntegralCurve (-mgradient I (g ∘ f)) z =
      maximalIntegralCurve (-mgradient J g) (f z) :=
  funext fun t ↦ h.apply_maximalIntegralCurve (hseg t) (fun ht ↦ hz ht)

/-- Let `c` be continuous on an interval `s` containing zero, with `c 0 = f z`. Suppose `c`
solves the negative gradient equation on `insert 0 (interior s)`. The lifted trajectory through
`z` projects to `c` on their common interval, including any nonzero endpoint of `s` in the
lifted domain. We require `g` to be `C²` along projected solution segments in the common
interval, excluding each segment’s terminal time `t`. -/
theorem eqOn_comp_maximalIntegralCurve_of_isMIntegralCurveOn
    {z : M} {c : ℝ → N} {s : Set ℝ}
    (hseg : ∀ t ∈ s ∩ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z,
      ∀ γ : ℝ → M, IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) (uIcc 0 t) → γ 0 = z →
        ∀ u ∈ uIcc 0 t \ {t}, ContMDiffAt J 𝓘(ℝ) 2 g (f (γ u)))
    (hc : IsMIntegralCurveOn c (-mgradient J g) (insert 0 (interior s))) (hcont : ContinuousOn c s)
    (hs : IsPreconnected s) (h₀ : 0 ∈ s) (hz : f z = c 0) :
    EqOn (f ∘ maximalIntegralCurve (-mgradient I (g ∘ f)) z) c
      (s ∩ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) := by
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  intro t ht
  rcases eq_or_ne (0 : ℝ) t with rfl | ht0
  · rw [comp_apply, maximalIntegralCurve_zero, hz]
  obtain ⟨γ, a, b, hγ, hzero, h0, hmem, heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht.2
  rw [comp_apply, heq]
  have hγ' := hγ.mono (ordConnected_Ioo.uIcc_subset h0 hmem)
  have hsub := hs.ordConnected.uIcc_subset h₀ ht.1
  have hg := hseg t ht γ hγ' hzero
  -- Uniqueness holds on the half-open segment. Continuity suffices at its last point.
  obtain ⟨hpre, hcl, hins⟩ : IsPreconnected (uIcc 0 t \ {t}) ∧
      closure (uIcc 0 t \ {t}) = uIcc 0 t ∧
      uIcc 0 t \ {t} = insert 0 (interior (uIcc 0 t)) := by
    rcases ht0.lt_or_gt with hlt | hgt
    · rw [uIcc_of_le hlt.le, Icc_sdiff_right, closure_Ico ht0, interior_Icc, insert_left_Ioo hlt]
      exact ⟨isPreconnected_Ico, rfl, rfl⟩
    · rw [uIcc_of_ge hgt.le, Icc_sdiff_left, closure_Ioc ht0.symm, interior_Icc,
        insert_right_Ioo hgt]
      exact ⟨isPreconnected_Ioc, rfl, rfl⟩
  have hc' := hc.mono (hins.le.trans (insert_subset_insert (interior_mono hsub)))
  have hp := h.isMIntegralCurveOn_comp (fun u hu ↦ (hg u hu).mdifferentiableAt two_ne_zero)
    (hγ'.mono sdiff_subset)
  have heq' := hp.eqOn_of_isPreconnected hc' hpre
    (by simp [ht0]) (fun u hu ↦ (hg u hu).neg_mgradient_one) ((congrArg f hzero).trans hz)
  exact heq'.of_subset_closure
    (h.isSubmersion.contMDiff.continuous.comp_continuousOn hγ'.continuousOn)
    (hcont.mono hsub) sdiff_subset hcl.ge right_mem_uIcc

/-- **Lifting through a point of the fibre.** Let `c` be a global trajectory of `-grad g` and
`z` a point of the fibre over `c 0`. If the trajectory of `-grad (g ∘ f)` through `z` exists
for all time and `g` is `C²` along each projected solution segment from zero to `t` excluding
`t`, it lies over `c`. -/
theorem comp_maximalIntegralCurve_of_isMIntegralCurve
    {z : M} (hseg : ∀ t, ∀ γ : ℝ → M,
      IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) (uIcc 0 t) → γ 0 = z →
        ∀ u ∈ uIcc 0 t \ {t}, ContMDiffAt J 𝓘(ℝ) 2 g (f (γ u)))
    (hdom : maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z = univ)
    {c : ℝ → N} (hc : IsMIntegralCurve c (-mgradient J g)) (hz : f z = c 0) :
    f ∘ maximalIntegralCurve (-mgradient I (g ∘ f)) z = c := by
  have heq := h.eqOn_comp_maximalIntegralCurve_of_isMIntegralCurveOn (fun t _ ↦ hseg t)
    (hc.isMIntegralCurveOn _) (hc.isMIntegralCurveOn univ).continuousOn isPreconnected_univ
    (mem_univ _) hz
  simpa only [hdom, inter_univ, eqOn_univ] using heq

/-- **Limits of lifted trajectories project to limits on the base.** Both the existence
implication and `C²` regularity along the projected segments need only hold eventually. -/
theorem tendsto_maximalIntegralCurve_of_tendsto
    {l : Filter ℝ} {z z' : M}
    (hseg : ∀ᶠ t in l, t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z →
      ∀ γ : ℝ → M, IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) (uIcc 0 t) → γ 0 = z →
        ∀ u ∈ uIcc 0 t, ContMDiffAt J 𝓘(ℝ) 2 g (f (γ u)))
    (hdom : ∀ᶠ t in l, t ∈ maximalIntegralCurveInterval (-mgradient J g) (f z) →
      t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z)
    (hγ : Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) l (𝓝 z')) :
    Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) l (𝓝 (f z')) := by
  refine ((h.isSubmersion.contMDiff.continuous.tendsto z').comp hγ).congr' ?_
  filter_upwards [hseg, hdom] with t hs ht
  rw [comp_apply, h.apply_maximalIntegralCurve hs ht]

-- On a full ray the lift supplies both the domain and the limit downstairs.
private theorem subset_and_tendsto_maximalIntegralCurve
    (hg : ∀ z, ContMDiffAt J 𝓘(ℝ) 2 g (f z))
    {l : Filter ℝ} {s : Set ℝ} {z p : M} (hs : s ∈ l)
    (hfull : s ⊆ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z)
    (hp : Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) l (𝓝 p)) :
    s ⊆ maximalIntegralCurveInterval (-mgradient J g) (f z) ∧
      Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) l (𝓝 (f p)) := by
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  refine ⟨hfull.trans (h.maximalIntegralCurveInterval_subset
    fun {γ _ _} _ _ _ t _ ↦ (hg (γ t)).mdifferentiableAt two_ne_zero), ?_⟩
  exact h.tendsto_maximalIntegralCurve_of_tendsto
    (Eventually.of_forall fun _ _ γ _ _ u _ ↦ hg (γ u))
    (mem_of_superset hs fun _ ht _ ↦ hfull ht) hp

-- Only points starting in the fibre can converge into it by taking their default value.
private theorem setOf_exists_tendsto_subset_preimage (hg : ∀ z, ContMDiffAt J 𝓘(ℝ) 2 g (f z))
    {l : Filter ℝ} {x : N}
    (hdom : ∀ z, f z = x → ∀ᶠ t in l, t ∈ maximalIntegralCurveInterval (-mgradient J g) x →
      t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    {z | ∃ z' ∈ f ⁻¹' {x},
        Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) l (𝓝 z')} ⊆
      f ⁻¹' {y | Tendsto (maximalIntegralCurve (-mgradient J g) y) l (𝓝 x)} := by
  rintro z ⟨z', hz', hγ⟩
  rw [mem_preimage, mem_singleton_iff] at hz'
  rw [mem_preimage, mem_ofPred_eq]
  subst x
  refine h.tendsto_maximalIntegralCurve_of_tendsto
    (Eventually.of_forall fun _ _ γ _ _ u _ ↦ hg (γ u)) ?_ hγ
  by_cases he : z' = z
  · subst z'
    exact hdom z rfl
  have : T1Space M := I.t1Space M
  filter_upwards [hγ.eventually_ne he] with t ht _
  exact not_not.mp (mt maximalIntegralCurve_eq_of_not_mem ht)

end

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

section Length

variable {z : M} {a b : ℝ}
  (hseg : ∀ t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ∩ Ioo a b,
    ∀ γ : ℝ → M, IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) (uIcc 0 t) → γ 0 = z →
      ∀ u ∈ uIcc 0 t, ContMDiffAt J 𝓘(ℝ) 2 g (f (γ u)))
include hseg

/-- The length of the lifted trajectory is the integral of the base speed over the intersection
of the lift's maximal interval with `(a, b)`. Neither trajectory needs to exist throughout that
interval. We require `g` to be `C²` only along projected solution segments from zero to
times in this intersection. -/
theorem pathELength_maximalIntegralCurve_eq_setLIntegral :
    Manifold.pathELength I (maximalIntegralCurve (-mgradient I (g ∘ f)) z) a b =
      ∫⁻ t in maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ∩ Ioo a b,
        ‖curveVelocity J (maximalIntegralCurve (-mgradient J g) (f z)) t‖ₑ := by
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  rw [Manifold.pathELength_maximalIntegralCurve_eq_setLIntegral]
  apply setLIntegral_congr_fun (isOpen_maximalIntegralCurveInterval.measurableSet.inter
    measurableSet_Ioo)
  intro t ht
  obtain ⟨γ, u, v, hγ, hz, h0, ht', -, hreg, hp, htgt⟩ :=
    h.exists_regular_projection ht.1 (hseg t ht)
  -- Both selected curves agree locally with the witness or its projection.
  have hsrc := hγ.eqOn_maximalIntegralCurve (fun s hs ↦ ((hreg s hs).comp (γ s)
    (h.isSubmersion.contMDiff.of_le (by simp) _)).neg_mgradient_one) h0 hz
  have hU := isOpen_Ioo.mem_nhds ht'
  have hdiff : UniqueDiffWithinAt ℝ (Ioo u v) t := uniqueDiffWithinAt_of_mem_nhds hU
  simp only [← ofReal_norm, (eventuallyEq_of_mem hU hsrc).norm_curveVelocity_eq,
    (eventuallyEq_of_mem hU htgt).norm_curveVelocity_eq]
  simp only [← curveVelocityWithin_of_mem_nhds hU,
    curveVelocityWithin_eq_of_hasMFDerivWithinAt (hγ t ht') hdiff,
    curveVelocityWithin_eq_of_hasMFDerivWithinAt (hp t ht') hdiff, Pi.neg_apply, norm_neg,
    comp_apply, h.norm_mgradient_comp ((hreg t ht').mdifferentiableAt two_ne_zero)]

/-- **A lifted trajectory has the length of its projection.** Assume `g` is `C²` along projected
solution segments from zero to interior times in the lifted domain. The lift need only exist
at interior times where the base trajectory exists. Neither endpoint need be in the domain. -/
theorem pathELength_maximalIntegralCurve
    (hab : ∀ t ∈ Ioo a b, t ∈ maximalIntegralCurveInterval (-mgradient J g) (f z) →
      t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    Manifold.pathELength I (maximalIntegralCurve (-mgradient I (g ∘ f)) z) a b =
      Manifold.pathELength J (maximalIntegralCurve (-mgradient J g) (f z)) a b := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  rw [h.pathELength_maximalIntegralCurve_eq_setLIntegral hseg,
    Manifold.pathELength_maximalIntegralCurve_eq_setLIntegral]
  congr 2
  refine Subset.antisymm ?_ (fun t ht ↦ ⟨hab t ht.2 ht.1, ht.2⟩)
  intro t ht
  obtain ⟨γ, u, v, -, hz, h0, ht', -, -, hp, -⟩ := h.exists_regular_projection ht.1 (hseg t ht)
  exact ⟨hp.subset_maximalIntegralCurveInterval h0 (congrArg f hz) ht', ht.2⟩

end Length

/-! ### Lifting trajectories -/

variable (hg : ∀ x, ContMDiffAt J 𝓘(ℝ) 2 g (f x))
include hg

variable (hV : ∀ {c : ℝ → N}, IsMIntegralCurve c (-mgradient J g) → ∀ {z}, f z = c 0 →
  maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z = univ)

/-- **Horizontal lifting of trajectories.** Suppose `M` and `N` are Hausdorff and `g` is `C²` at
every point of the image of `f`. Assume the lift exists for all time through any point over
the start of a global trajectory.
Each global trajectory `γ` of `-grad (g ∘ f)` corresponds to its projection `f ∘ γ` and initial
point `γ 0`. Conversely a global trajectory `c` of `-grad g` and a point `z` of the fibre over
`c 0` determine the maximal trajectory through `z`, which lies over `c`. -/
def liftIntegralCurveEquiv :
    {γ : ℝ → M // IsMIntegralCurve γ (-mgradient I (g ∘ f))} ≃
      Σ c : {c : ℝ → N // IsMIntegralCurve c (-mgradient J g)}, f ⁻¹' {c.val 0} where
  toFun γ := ⟨⟨f ∘ γ.val, by
    have : IsManifold J 1 N := IsManifold.of_le one_le_two
    have : IsManifold I 1 M := IsManifold.of_le one_le_two
    exact h.isMIntegralCurve_comp (fun t ↦ (hg (γ.val t)).mdifferentiableAt two_ne_zero)
      γ.property⟩,
    ⟨γ.val 0, mem_preimage.mpr (mem_singleton_iff.mpr comp_apply.symm)⟩⟩
  invFun p := ⟨maximalIntegralCurve (-mgradient I (g ∘ f)) p.2,
    have : IsManifold I 1 M := IsManifold.of_le one_le_two
    isMIntegralCurve_maximalIntegralCurve_of_eq_univ
      (contMDiff_neg_mgradient_one (h.contMDiff_comp hg))
      (hV p.1.property (mem_singleton_iff.mp (mem_preimage.mp p.2.property)))⟩
  left_inv γ := by
    have : IsManifold I 1 M := IsManifold.of_le one_le_two
    exact Subtype.ext (funext (γ.property.maximalIntegralCurve_eq
      fun _ ↦ (contMDiff_neg_mgradient_one (h.contMDiff_comp hg)).contMDiffAt))
  right_inv p := by
    have hz := mem_singleton_iff.mp (mem_preimage.mp p.2.property)
    exact Sigma.subtype_ext
      (Subtype.ext
        (h.comp_maximalIntegralCurve_of_isMIntegralCurve (fun _ γ _ _ u _ ↦ hg (γ u))
          (hV p.1.property hz) p.1.property hz))
      maximalIntegralCurve_zero

/-- The trajectory on the base attached to a lifted trajectory is its projection. -/
@[simp]
theorem coe_liftIntegralCurveEquiv_fst
    (γ : {γ : ℝ → M // IsMIntegralCurve γ (-mgradient I (g ∘ f))}) :
    ((h.liftIntegralCurveEquiv hg hV γ).1 : ℝ → N) = f ∘ γ :=
  (rfl)

/-- The fibre point attached to a lifted trajectory is its value at time `0`. -/
@[simp]
theorem coe_liftIntegralCurveEquiv_snd
    (γ : {γ : ℝ → M // IsMIntegralCurve γ (-mgradient I (g ∘ f))}) :
    ((h.liftIntegralCurveEquiv hg hV γ).2 : M) = γ.val 0 :=
  (rfl)

/-- The lift of a trajectory `c` on the base through a point `z` of the fibre over `c 0` is the
maximal trajectory of `-grad (g ∘ f)` through `z`. -/
@[simp]
theorem coe_liftIntegralCurveEquiv_symm
    (p : Σ c : {c : ℝ → N // IsMIntegralCurve c (-mgradient J g)}, f ⁻¹' {c.val 0}) :
    ((h.liftIntegralCurveEquiv hg hV).symm p : ℝ → M) =
      maximalIntegralCurve (-mgradient I (g ∘ f)) p.2 :=
  (rfl)

end Flow

/-! ### Tail length without a compact trap -/

section TailLength

variable [IsManifold J 2 N] [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [T2Space N] [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] (h : IsRiemannianSubmersion I J f)
  {z : M} {x : N}
  (hseg : ∀ᶠ t in atTop, t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z →
    ∀ γ : ℝ → M, IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) (uIcc 0 t) → γ 0 = z →
      ∀ u ∈ uIcc 0 t, ContMDiffAt J 𝓘(ℝ) 2 g (f (γ u)))
  (hx : LowerSemicontinuousWithinAt g (range f) x)
include h hseg hx

/-- **Łojasiewicz's tail-length bound for a lifted trajectory.** Suppose the trajectory `c`
through `f z` converges to `x`. For all large times in the lifted domain, assume `g` is `C²`
along projected solution segments from zero to that time. This need not hold at an unattained
limit. Assume lower semicontinuity at `x` within the image of `f`. Near `x` within the image
require `c₀ * (g y - g x) ^ θ ≤ ‖grad g y‖` only where `g y > g x`, with `θ < 1` and `c₀ > 0`.
For all sufficiently large `t` the length to any later time is at most the positive part of
`(g (c t) - g x) ^ (1 - θ) / (c₀ * (1 - θ))`. If the
lift exists for all forward time, the excess is eventually nonnegative. Otherwise the length
eventually vanishes regardless of the sign of the excess. -/
theorem eventually_pathELength_maximalIntegralCurve_neg_mgradient_comp_le_rpow
    {θ c₀ : ℝ} (hθ : θ < 1) (hc₀ : 0 < c₀)
    (hloj : ∀ᶠ y in 𝓝[range f] x, g x < g y → c₀ * (g y - g x) ^ θ ≤ ‖mgradient J g y‖)
    (hconv : Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) atTop (𝓝 x)) :
    ∀ᶠ t in atTop, ∀ s,
      Manifold.pathELength I (maximalIntegralCurve (-mgradient I (g ∘ f)) z) t s ≤
        ENNReal.ofReal ((g (maximalIntegralCurve (-mgradient J g) (f z) t) - g x) ^ (1 - θ) /
          (c₀ * (1 - θ))) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  -- If the lift misses a positive time, all later intervals contribute zero length.
  by_cases hIci : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z
  case neg =>
    filter_upwards [eventually_pathELength_maximalIntegralCurve_eq_zero hIci] with t ht s
    simp [ht s]
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  let c := maximalIntegralCurve (-mgradient J g) (f z)
  -- Beyond a common time the selected base curve is a solution taking values in the image.
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hseg.and (eventually_ge_atTop 0))
  have hreg (t : ℝ) (ht : T ≤ t) :
      IsMIntegralCurveAt c (-mgradient J g) t ∧ MDifferentiableAt J 𝓘(ℝ) g (c t) ∧
        c t ∈ range f := by
    have hmem := hIci (hT t ht).2
    obtain ⟨γ, a, b, -, -, -, ht', -, hg, hp, heq⟩ :=
      h.exists_regular_projection hmem ((hT t ht).1 hmem)
    refine ⟨(hp.congr heq).isMIntegralCurveAt (isOpen_Ioo.mem_nhds ht'), ?_⟩
    unfold c
    rw [heq ht', comp_apply]
    exact ⟨(hg t ht').mdifferentiableAt two_ne_zero, mem_range_self _⟩
  have hc : IsMIntegralCurveOn c (-mgradient J g) (Ici T) :=
    IsMIntegralCurveAt.isMIntegralCurveOn fun u hu ↦ (hreg u hu).1
  have hd : ∀ u ∈ Ici T, MDifferentiableAt J 𝓘(ℝ) g (c u) := fun u hu ↦ (hreg u hu).2.1
  have hlim : Tendsto c atTop (𝓝[range f] x) := tendsto_nhdsWithin_iff.2
    ⟨hconv, (eventually_ge_atTop T).mono fun t ht ↦ (hreg t ht).2.2⟩
  filter_upwards [eventually_ge_atTop T, eventually_forall_ge_atTop.2 (hlim.eventually hloj)]
    with t ht hU s
  rw [h.pathELength_maximalIntegralCurve
    (fun u hu ↦ (hT u (ht.trans hu.2.1.le)).1 hu.1)
    (fun u hu _ ↦ hIci (hT u (ht.trans hu.1.le)).2)]
  have hsub : Icc t s ⊆ Ici T := fun _ hu ↦ ht.trans hu.1
  refine (hc.mono (Ioo_subset_Icc_self.trans hsub)).pathELength_neg_mgradient_le_rpow
    (fun u hu ↦ (hd u (hsub hu)).continuousAt.comp_continuousWithinAt
      (hc.continuousOn.mono hsub u hu))
    (fun u hu ↦ hd u (ht.trans hu.1.le)) hθ hc₀ ?_ (fun u hu ↦ hU u hu.1.le)
  intro hts
  by_contra! hlt
  obtain ⟨u, hu, hsu⟩ := ((hlim.eventually (hx _ hlt)).and (eventually_ge_atTop s)).exists
  exact hu.not_ge (hc.antitoneOn_comp_neg_mgradient isPreconnected_Ici hd
    (ht.trans hts.le) (ht.trans (hts.le.trans hsu)) hsu)

/-- **Square-root tail length.** Assume the base trajectory `c` converges to `x` and `g` is `C²`
along projected solution segments from zero to all large times in the lifted domain. Under
lower semicontinuity at `x` within the image and the local square-gradient inequality there
where `g y ≥ g x`, there is a constant `K > 0` such that for all sufficiently large `t` the
length of the lift from `t` to any later time is at most `K * sqrt (g (c t) - g x)`. Here
`Real.sqrt` is zero on negative inputs. If the lift misses a nonnegative time, its tail length
eventually vanishes. -/
theorem exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient_comp
    (hloj : ∃ lam > 0,
      ∀ᶠ y in 𝓝[range f] x, g x ≤ g y → lam * (g y - g x) ≤ ‖mgradient J g y‖ ^ 2)
    (hconv : Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) atTop (𝓝 x)) :
    ∃ K > 0, ∀ᶠ t in atTop, ∀ s,
      Manifold.pathELength I (maximalIntegralCurve (-mgradient I (g ∘ f)) z) t s ≤
        ENNReal.ofReal (K * √(g (maximalIntegralCurve (-mgradient J g) (f z) t) - g x)) := by
  obtain ⟨lam, hlam, hU⟩ := hloj
  refine ⟨(√lam * (1 / 2))⁻¹, by positivity, ?_⟩
  have hlen := h.eventually_pathELength_maximalIntegralCurve_neg_mgradient_comp_le_rpow hseg hx
    (by norm_num : (1 / 2 : ℝ) < 1) (Real.sqrt_pos.2 hlam)
    (hU.mono fun y hy hlt ↦ sqrt_mul_rpow_le_of_mul_le_sq hlam.le (norm_nonneg _) (hy hlt.le)) hconv
  filter_upwards [hlen] with t ht s
  refine (ht s).trans_eq ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, div_eq_inv_mul]

end TailLength

/-! ### Convergence of a trapped lift -/

section Convergence

variable [IsManifold J 2 N] [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [T2Space N] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [BoundarylessManifold I M]
  (h : IsRiemannianSubmersion I J f) (hg : ∀ z, ContMDiffAt J 𝓘(ℝ) 2 g (f z))
  {x : N} {z : M} {K : Set M}
include h hg

section Forward

variable
  (hcl : MapClusterPt x atTop (maximalIntegralCurve (-mgradient J g) (f z)))
  (hK : IsCompact K)
  (hmem : MapsTo (maximalIntegralCurve (-mgradient I (g ∘ f)) z)
    (maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ∩ Ici 0) K)
include hcl hK hmem

/-- **Convergence of a trapped lift.** Suppose `M` is boundaryless and `g` is `C²` at each image
point. Let `x` be a cluster point of the forward base trajectory where a Łojasiewicz gradient
inequality with exponent below one holds locally at image points `y` with `g y > g x`.
If the forward lift stays in a compact set `K`, it converges to a point of `K` over `x`. -/
theorem exists_tendsto_maximalIntegralCurve_neg_mgradient_comp
    (hloj : ∃ θ < (1 : ℝ), ∃ c > 0,
      ∀ᶠ y in 𝓝[range f] x, g x < g y → c * (g y - g x) ^ θ ≤ ‖mgradient J g y‖) :
    ∃ z' ∈ K, f z' = x ∧
      Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atTop (𝓝 z') := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  have hgf := h.contMDiff_comp hg
  have hIci := Ici_subset_maximalIntegralCurveInterval_neg_mgradient hK hmem hgf
  let γ := maximalIntegralCurve (-mgradient I (g ∘ f)) z
  have hproj : MapClusterPt x atTop (f ∘ γ) := by
    refine hcl.congrFun ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [comp_apply]
    exact (h.apply_maximalIntegralCurve (fun _ δ _ _ v _ ↦ hg (δ v)) (fun _ ↦ hIci ht)).symm
  obtain ⟨p, hpK, hp, hfp⟩ := hK.exists_mapClusterPt_of_comp
    ((eventually_ge_atTop 0).mono fun _ ht ↦ hmem ⟨hIci ht, ht⟩)
    h.isSubmersion.contMDiff.continuous.continuousOn hproj
  refine ⟨p, hpK, hfp, hgf.tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt hp ?_⟩
  obtain ⟨θ, hθ, c, hc, hU⟩ := hloj
  refine ⟨θ, hθ, c, hc, ?_⟩
  simpa only [sub_pos] using h.eventually_norm_mgradient_comp
    (p := p) (P := fun e v ↦ 0 < e → c * e ^ θ ≤ v)
    (.of_forall fun y ↦ (hg y).mdifferentiableAt two_ne_zero)
    (by simpa only [sub_pos, hfp] using hU)

/-- **Exponential convergence of a trapped lift.** Suppose `M` is boundaryless and `g` is `C²` at
each image point. Assume the square-gradient inequality near a forward base cluster point `x`
at image points `y` with `g y ≥ g x`. A forward lift trapped in compact `K` converges to a point
of the fibre in `K`.
Its distance to this limit is at most `C * exp (-μ * t)` for some `μ, C > 0` and all
sufficiently large `t`. -/
theorem exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp
    (hloj : ∃ lam > 0,
      ∀ᶠ y in 𝓝[range f] x, g x ≤ g y → lam * (g y - g x) ≤ ‖mgradient J g y‖ ^ 2) :
    ∃ z' ∈ K, f z' = x ∧
      Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atTop (𝓝 z') ∧
      ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
        Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I (g ∘ f)) z t) z' ≤
          ENNReal.ofReal (C * Real.exp (-(μ * t))) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  obtain ⟨lam, hlam, hU⟩ := hloj
  obtain ⟨p, hpK, hfp, hp⟩ := h.exists_tendsto_maximalIntegralCurve_neg_mgradient_comp
    hg hcl hK hmem ⟨1 / 2, by norm_num, √lam, Real.sqrt_pos.2 hlam,
      hU.mono fun y hy hlt ↦ sqrt_mul_rpow_le_of_mul_le_sq hlam.le (norm_nonneg _) (hy hlt.le)⟩
  have hgf := h.contMDiff_comp hg
  refine ⟨p, hpK, hfp, hp,
    exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient
      ⟨lam, hlam, ?_⟩ hp.mapClusterPt hgf⟩
  simpa only [sub_nonneg] using h.eventually_norm_mgradient_comp
    (p := p) (P := fun e v ↦ 0 ≤ e → lam * e ≤ v ^ 2)
    (.of_forall fun y ↦ (hg y).mdifferentiableAt two_ne_zero)
    (by simpa only [sub_nonneg, hfp] using hU)

end Forward

section Backward

variable
  (hcl : MapClusterPt x atBot (maximalIntegralCurve (-mgradient J g) (f z)))
  (hK : IsCompact K)
  (hmem : MapsTo (maximalIntegralCurve (-mgradient I (g ∘ f)) z)
    (maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ∩ Iic 0) K)
include hcl hK hmem

-- Reverse the trapped lift first. The base potential need only be regular on the image of
-- the submersion, so we compare projections on this ray instead of reversing the whole base flow.
private theorem reverse_trapped_lift :
    MapClusterPt x atTop (maximalIntegralCurve (-mgradient J (-g)) (f z)) ∧
    MapsTo (maximalIntegralCurve (-mgradient I ((-g) ∘ f)) z)
      (maximalIntegralCurveInterval (-mgradient I ((-g) ∘ f)) z ∩ Ici 0) K ∧
    maximalIntegralCurve (-mgradient I (g ∘ f)) z =ᶠ[atBot]
      maximalIntegralCurve (-mgradient I ((-g) ∘ f)) z ∘ Neg.neg := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hV := contMDiff_neg_mgradient_one (h.contMDiff_comp hg)
  have hIic := Iic_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo hV hK hmem
  let γ := maximalIntegralCurve (-mgradient I (g ∘ f)) z
  let δ := maximalIntegralCurve (-mgradient I ((-g) ∘ f)) z
  have hrev : IsMIntegralCurveOn (fun t ↦ γ (-t)) (-mgradient I ((-g) ∘ f)) (Ici 0) := by
    have hfield : mgradient I ((-g) ∘ f) = -mgradient I (g ∘ f) := by
      funext y
      rw [Pi.neg_comp, mgradient_neg, Pi.neg_apply]
    rw [hfield]
    exact (isMIntegralCurveOn_maximalIntegralCurve hV).comp_neg.mono
      fun t ht ↦ Set.mem_neg.mpr (hIic (neg_nonpos.mpr ht))
  have hg' : ∀ y, ContMDiffAt J 𝓘(ℝ) 2 (-g) (f y) := fun y ↦ (hg y).neg
  have hgf' := h.contMDiff_comp hg'
  have heq := hrev.eqOn_maximalIntegralCurve_of_contMDiffAt (x := z) isPreconnected_Ici
    (fun _ _ ↦ (contMDiff_neg_mgradient_one hgf').contMDiffAt) self_mem_Ici
    (by simp [γ, maximalIntegralCurve_zero])
  have hK' : MapsTo δ (maximalIntegralCurveInterval (-mgradient I ((-g) ∘ f)) z ∩ Ici 0) K := by
    rintro t ⟨ht, ht0⟩
    unfold δ
    rw [heq ⟨ht0, ht⟩]
    exact hmem ⟨hIic (neg_nonpos.mpr ht0), neg_nonpos.mpr ht0⟩
  have hIci := Ici_subset_maximalIntegralCurveInterval_neg_mgradient hK hK' hgf'
  have hcl' : MapClusterPt x atTop (maximalIntegralCurve (-mgradient J g) (f z) ∘ Neg.neg) := by
    rwa [mapClusterPt_comp, map_neg_atTop]
  refine ⟨hcl'.congrFun ?_, hK', ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [comp_apply, ← h.apply_maximalIntegralCurve (fun _ c _ _ u _ ↦ hg (c u))
        (fun _ ↦ hIic (neg_nonpos.mpr ht)),
      ← h.apply_maximalIntegralCurve (fun _ c _ _ u _ ↦ hg' (c u)) (fun _ ↦ hIci ht)]
    exact congrArg f (heq ⟨ht, hIci ht⟩).symm
  · filter_upwards [eventually_le_atBot 0] with t ht
    have ht' : -t ∈ Ici (0 : ℝ) := neg_nonneg.mpr ht
    simpa only [comp_apply, neg_neg] using (heq ⟨ht', hIci ht'⟩).symm

/-- **Convergence of a backward lift.** Suppose `M` is boundaryless and `g` is `C²` at each image
point. Suppose a Łojasiewicz inequality with exponent below one holds near a backward base
cluster point `x` at image points `y` with `g y < g x`, using the difference `g x - g y`. A lift
trapped in compact `K` in negative time converges to a point of `K` over `x`. -/
theorem exists_tendsto_atBot_maximalIntegralCurve_neg_mgradient_comp
    (hloj : ∃ θ < (1 : ℝ), ∃ c > 0,
      ∀ᶠ y in 𝓝[range f] x, g y < g x → c * (g x - g y) ^ θ ≤ ‖mgradient J g y‖) :
    ∃ z' ∈ K, f z' = x ∧
      Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atBot (𝓝 z') := by
  obtain ⟨hc, hm, heq⟩ := h.reverse_trapped_lift hg hcl hK hmem
  obtain ⟨p, hpK, hfp, hp⟩ := h.exists_tendsto_maximalIntegralCurve_neg_mgradient_comp
    (g := -g) (fun y ↦ (hg y).neg) hc hK hm (by
      simpa only [Pi.neg_apply, neg_sub_neg, neg_lt_neg_iff, mgradient_neg, norm_neg] using hloj)
  exact ⟨p, hpK, hfp, (hp.comp tendsto_neg_atBot_atTop).congr' heq.symm⟩

/-- **Exponential convergence of a backward lift.** Suppose `M` is boundaryless and `g` is `C²`
at each image point. Assume `λ * (g x - g y) ≤ ‖grad g y‖²` for some `λ > 0` near a backward
base cluster point `x` at image points `y` with `g y ≤ g x`. A lift trapped in compact `K` in
negative time approaches a point of `K` over `x`. Its distance to this limit is at most
`C * exp (μ * t)` for some `μ, C > 0` and all sufficiently negative `t`. -/
theorem exists_tendsto_atBot_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp
    (hloj : ∃ lam > 0,
      ∀ᶠ y in 𝓝[range f] x, g y ≤ g x → lam * (g x - g y) ≤ ‖mgradient J g y‖ ^ 2) :
    ∃ z' ∈ K, f z' = x ∧
      Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atBot (𝓝 z') ∧
      ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot,
        Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I (g ∘ f)) z t) z' ≤
          ENNReal.ofReal (C * Real.exp (μ * t)) := by
  obtain ⟨hc, hm, heq⟩ := h.reverse_trapped_lift hg hcl hK hmem
  obtain ⟨p, hpK, hfp, hp, μ, hμ, C, hC, hrate⟩ :=
    h.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp
      (g := -g) (fun y ↦ (hg y).neg) hc hK hm (by
        simpa only [Pi.neg_apply, neg_sub_neg, neg_le_neg_iff, mgradient_neg, norm_neg] using hloj)
  refine ⟨p, hpK, hfp, (hp.comp tendsto_neg_atBot_atTop).congr' heq.symm, μ, hμ, C, hC, ?_⟩
  filter_upwards [heq, tendsto_neg_atBot_atTop.eventually hrate] with t ht hbound
  rw [ht, comp_apply]
  simpa only [mul_neg, neg_neg] using hbound

end Backward

/-! ### Stable and unstable sets -/

section Stable

variable
  (hloj : ∃ θ < (1 : ℝ), ∃ c > 0,
    ∀ᶠ y in 𝓝[range f] x, g x < g y → c * (g y - g x) ^ θ ≤ ‖mgradient J g y‖)
  (htrap : ∀ z, Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient J g) (f z) →
    Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) atTop (𝓝 x) →
    ∃ K, IsCompact K ∧ MapsTo (maximalIntegralCurve (-mgradient I (g ∘ f)) z)
      (maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ∩ Ici 0) K)
include hloj htrap

/-- **The stable set of a fibre.** Require existence on `[0, ∞)` and convergence in
forward time on both sides. Suppose `M` is boundaryless, `g` is `C²` at each image point and
a local Łojasiewicz inequality with exponent below one holds near `x` at image points `y`
with `g y > g x`. If each lift of such a base trajectory converging to `x` stays in a compact
set in this direction, the stable set of the fibre is the preimage of that of `x`. The compact
set may depend on the starting point. -/
theorem negGradientStableSet_comp :
    negGradientStableSet I (g ∘ f) (f ⁻¹' {x}) = f ⁻¹' negGradientStableSet J g {x} := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  ext z
  simp only [mem_preimage, mem_negGradientStableSet, mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨hfull, p, rfl, hp⟩
    exact h.subset_and_tendsto_maximalIntegralCurve hg (eventually_ge_atTop 0) hfull hp
  rintro ⟨hray, hconv⟩
  obtain ⟨K, hK, hmem⟩ := htrap z hray hconv
  obtain ⟨p, -, hfp, hp⟩ :=
    h.exists_tendsto_maximalIntegralCurve_neg_mgradient_comp hg
      hconv.mapClusterPt hK hmem hloj
  exact ⟨Ici_subset_maximalIntegralCurveInterval_neg_mgradient hK hmem (h.contMDiff_comp hg),
    p, hfp, hp⟩

/-- **Forward limits of default-extended curves.** Under the hypotheses of
`negGradientStableSet_comp`,
assume also that at points over `x`, eventually in forward time, existence on the base implies
existence of the lift. Then the preimage identity holds for convergence alone. This can include
points with finite escape time, since the selected curves take their initial values outside
their maximal intervals. -/
theorem setOf_exists_tendsto_maximalIntegralCurve_neg_mgradient_comp
    (hdom : ∀ z, f z = x → ∀ᶠ t in atTop, t ∈ maximalIntegralCurveInterval (-mgradient J g) x →
      t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    {z | ∃ z' ∈ f ⁻¹' {x},
        Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atTop (𝓝 z')} =
      f ⁻¹' {y | Tendsto (maximalIntegralCurve (-mgradient J g) y) atTop (𝓝 x)} := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  refine Subset.antisymm (h.setOf_exists_tendsto_subset_preimage hg hdom) ?_
  intro z hconv
  rw [mem_preimage, mem_ofPred_eq] at hconv
  by_cases hray : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient J g) (f z)
  case neg =>
    have : IsManifold J 1 N := IsManifold.of_le one_le_two
    exact h.exists_tendsto_of_not_subset_maximalIntegralCurveInterval
      (fun y ↦ (hg y).mdifferentiableAt two_ne_zero) hconv hray
      (maximalIntegralCurve_eventuallyEq_of_not_Ici_subset hray)
      maximalIntegralCurve_eventuallyEq_of_not_Ici_subset
  have hstable : z ∈ negGradientStableSet I (g ∘ f) (f ⁻¹' {x}) := by
    rw [h.negGradientStableSet_comp hg hloj htrap, mem_preimage, mem_negGradientStableSet]
    exact ⟨hray, x, mem_singleton x, hconv⟩
  exact (mem_negGradientStableSet.mp hstable).2

end Stable

section Unstable

variable
  (hloj : ∃ θ < (1 : ℝ), ∃ c > 0,
    ∀ᶠ y in 𝓝[range f] x, g y < g x → c * (g x - g y) ^ θ ≤ ‖mgradient J g y‖)
  (htrap : ∀ z, Iic 0 ⊆ maximalIntegralCurveInterval (-mgradient J g) (f z) →
    Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) atBot (𝓝 x) →
    ∃ K, IsCompact K ∧ MapsTo (maximalIntegralCurve (-mgradient I (g ∘ f)) z)
      (maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ∩ Iic 0) K)
include hloj htrap

/-- **The unstable set of a fibre.** Require existence on `(−∞, 0]` and convergence in
backward time on both sides. Suppose `M` is boundaryless, `g` is `C²` at each image point and
a local Łojasiewicz inequality with exponent below one holds near `x` at image points `y`
with `g y < g x`. If each lift of such a base trajectory converging to `x` stays in a compact
set in this direction, the unstable set of the fibre is the preimage of that of `x`. The compact
set may depend on the starting point. -/
theorem setOf_Iic_subset_and_exists_tendsto_atBot_maximalIntegralCurve_neg_mgradient_comp :
    {z | Iic 0 ⊆ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ∧
      ∃ p ∈ f ⁻¹' {x}, Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atBot (𝓝 p)} =
    f ⁻¹' {y | Iic 0 ⊆ maximalIntegralCurveInterval (-mgradient J g) y ∧
      Tendsto (maximalIntegralCurve (-mgradient J g) y) atBot (𝓝 x)} := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  ext z
  simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hfull, p, rfl, hp⟩
    exact h.subset_and_tendsto_maximalIntegralCurve hg (eventually_le_atBot 0) hfull hp
  rintro ⟨hray, hconv⟩
  obtain ⟨K, hK, hmem⟩ := htrap z hray hconv
  obtain ⟨p, -, hfp, hp⟩ :=
    h.exists_tendsto_atBot_maximalIntegralCurve_neg_mgradient_comp hg
      hconv.mapClusterPt hK hmem hloj
  exact ⟨Iic_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo
      (contMDiff_neg_mgradient_one (h.contMDiff_comp hg)) hK hmem, p, hfp, hp⟩

/-- **Backward limits of default-extended curves.** Under the hypotheses of
`setOf_Iic_subset_and_exists_tendsto_atBot_maximalIntegralCurve_neg_mgradient_comp`,
assume also that at points over `x`, eventually in backward time, existence on the base implies
existence of the lift. Then the preimage identity holds for convergence alone. This can include
points with finite escape time, since the selected curves take their initial values outside
their maximal intervals. -/
theorem setOf_exists_tendsto_atBot_maximalIntegralCurve_neg_mgradient_comp
    (hdom : ∀ z, f z = x → ∀ᶠ t in atBot, t ∈ maximalIntegralCurveInterval (-mgradient J g) x →
      t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    {z | ∃ z' ∈ f ⁻¹' {x},
        Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atBot (𝓝 z')} =
      f ⁻¹' {y | Tendsto (maximalIntegralCurve (-mgradient J g) y) atBot (𝓝 x)} := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  refine Subset.antisymm (h.setOf_exists_tendsto_subset_preimage hg hdom) ?_
  intro z hconv
  rw [mem_preimage, mem_ofPred_eq] at hconv
  by_cases hray : Iic 0 ⊆ maximalIntegralCurveInterval (-mgradient J g) (f z)
  case neg =>
    have : IsManifold J 1 N := IsManifold.of_le one_le_two
    exact h.exists_tendsto_of_not_subset_maximalIntegralCurveInterval
      (fun y ↦ (hg y).mdifferentiableAt two_ne_zero) hconv hray
      (maximalIntegralCurve_eventuallyEq_of_not_Iic_subset hray)
      maximalIntegralCurve_eventuallyEq_of_not_Iic_subset
  have heq := h.setOf_Iic_subset_and_exists_tendsto_atBot_maximalIntegralCurve_neg_mgradient_comp
    hg hloj htrap
  simp only [Set.ext_iff, mem_preimage, mem_ofPred_eq] at heq
  exact ((heq z).mpr ⟨hray, hconv⟩).2

end Unstable

end Convergence

end IsRiemannianSubmersion

end TauCeti
