/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator
public import TauCeti.Analysis.Sobolev.GraphStep.ZeroAtInfty
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import TauCeti.Analysis.Calculus.ContDiff.UniformOn
import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# The trajectory section of a time-dependent vector field

Let `V : ℝ → F → F` be a time-dependent vector field on a real Banach space `F` and `γ : ℝ → F` a
reference path. The **time-dependent trajectory section**
`TauCeti.WeakDerivStep.timeDependentTrajectorySection` is the map

`ξ ↦ ξ' - (V s (γ + ξ) - V s γ)`, that is `ξ ↦ (s ↦ ξ' s - (V s (γ s + ξ s) - V s (γ s)))`,

from `W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)`, `1 ≤ p < ∞`, with `ξ` evaluated through its continuous
representative `TauCeti.WeakDerivStep.toZeroAtInfty`. The trajectory section
`TauCeti.WeakDerivStep.trajectorySection` of an autonomous field, in
`TauCeti.Analysis.ODE.TrajectoryOperator.Section`, is its case of a field independent of time, and
its level sets, linearization and regularity are read off from the results here.

Time dependence is what appears as soon as the trajectory equation is not read in one fixed linear
chart. Along a reference path on a manifold, the charts or frames that trivialize the tangent
bundle move with `s`, and in them the negative gradient equation `u' = -grad f (u)` becomes
`ξ' = V s ξ` for a field depending on `s`; the trajectory charts of Schwarz's construction of Morse
homology are of this kind. Perturbed flow equations `u' = -grad f (u) + Y (s, u)`, with a
perturbation `Y` supported in a finite time window, are time-dependent from the start; they are
the edges of the flow trees that define the Morse cup product.

The field is assumed jointly continuous and Lipschitz in space with a constant `K` independent of
time, so that `V s (γ s + ξ s) - V s (γ s)` is measurable and bounded by `K ‖ξ s‖`. The section is
then Lipschitz with constant `1 + K`
(`TauCeti.WeakDerivStep.lipschitzWith_timeDependentTrajectorySection`). The three main results are:

* **Level sets are trajectories**
  (`TauCeti.WeakDerivStep.timeDependentTrajectorySection_eq_iff_isIntegralCurve`). For a `C¹`
  reference path `γ`, the section takes the value `V s (γ s) - γ' s` at `ξ` exactly when `γ + ξ`
  is an integral curve of `V`, in the sense of Mathlib's `IsIntegralCurve`, which allows time
  dependence. When `γ` is itself an integral curve, the zeros are the trajectories near `γ`
  (`TauCeti.WeakDerivStep.timeDependentTrajectorySection_eq_zero_iff`). Both directions rest on
  the identification of the weak derivative of `ξ` with the classical derivative of its continuous
  representative (`TauCeti.WeakDerivStep.forall_hasDerivAt_toZeroAtInfty_iff`).
* **The linearization is the trajectory operator**
  (`TauCeti.WeakDerivStep.hasStrictFDerivAt_timeDependentTrajectorySection`). If each `V s` is
  differentiable on a set `S` with derivative `V' s`, the family `V'` is uniformly equicontinuous
  on `S` (one modulus of continuity serves at all times), and `γ + ξ₀` stays a fixed distance
  inside `S`, then the section is strictly differentiable at `ξ₀`, with derivative the trajectory
  operator `ξ ↦ ξ' - V' s (γ s + ξ₀ s) ξ` of `TauCeti.WeakDerivStep.trajectoryOperator`.
  Pointwise, the mean value inequality on balls around `γ + ξ₀` bounds the remainder by the
  oscillation of `V'` times `‖ξ₁ - ξ₂‖`; the uniform bound on the continuous representative by the
  Sobolev norm keeps all nearby paths inside these balls.
* **Higher regularity**
  (`TauCeti.WeakDerivStep.contDiffAt_timeDependentTrajectorySection`). Let `γ` be continuous with
  bounded range, let each `V s` have derivative `V' x s` at every point `x` of a set `S`, with the
  derivatives bundled into one map `V' : F → (ℝ →ᵇ (F →L[ℝ] F))` that is uniformly `Cⁿ` on `S`
  (`TauCeti.UniformContDiffOn`), and let `γ + ξ₀` stay a fixed distance inside `S`. Then the
  section is `C^{n+1}` at `ξ₀`. The derivatives are bundled into bounded continuous families, with
  the sup norm, because their regularity must hold uniformly in time.

Strict differentiability is what the implicit function theorem needs: when the trajectory operator
is moreover Fredholm and surjective, a neighbourhood of `ξ₀` in the level set of the section
through `ξ₀` is homeomorphic to an open subset of `ℝ^n`, `n` the index, by a chart
(`TauCeti.levelSetChartModel`).

**Fields Lipschitz on bounded sets.** The section depends only on the values of `V` along the
paths `γ + ξ`. When `γ` has bounded range these paths are bounded, so it suffices that `V` be
Lipschitz on every closed ball around `0`, with a constant independent of time; a field read in
charts along a reference path is typically of this kind, with no global Lipschitz bound.
`TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection` is the section
`ξ ↦ ξ' - (V s (γ + ξ) - V s γ)` for such a field, defined on all of `W^{1,p}(ℝ, F)`, and for a
field Lipschitz on all of `F` it is `TauCeti.WeakDerivStep.timeDependentTrajectorySection`
(`TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection_eq_timeDependentTrajectorySection`).
Near each `ξ₀` it is the time-dependent trajectory section of the field `W t = V t ∘ ρ`, for the
radial retraction `ρ` onto a closed ball containing a neighbourhood of the paths `γ + ξ`
(`TauCeti.radialRetraction`), which is Lipschitz on all of `F` uniformly in time. So the section is
locally Lipschitz
(`TauCeti.WeakDerivStep.locallyLipschitz_boundedTimeDependentTrajectorySection`), its level sets
are the trajectories of `V` itself
(`TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection_eq_iff_isIntegralCurve`), its strict
derivative is the trajectory operator when the derivatives `V' t` are uniformly equicontinuous on
balls (`TauCeti.WeakDerivStep.hasStrictFDerivAt_boundedTimeDependentTrajectorySection`), and it is
`C^{n+1}` when the bundled derivative is uniformly `Cⁿ` on balls
(`TauCeti.WeakDerivStep.contDiff_boundedTimeDependentTrajectorySection`). The trajectory section
`TauCeti.WeakDerivStep.boundedTrajectorySection` of a locally Lipschitz autonomous field on a
proper space is its case of a field independent of time.

## Main declarations

* `TauCeti.WeakDerivStep.trajectorySectionOfMemLp`: the section `ξ ↦ ξ' - (V s (γ + ξ) - V s γ)`
  for any field whose difference along every Sobolev path lies in `Lᵖ`, with its pointwise formula;
  the time-dependent section and the autonomous sections are built from it.
* `TauCeti.WeakDerivStep.timeDependentTrajectorySection`: the section
  `ξ ↦ ξ' - (V s (γ + ξ) - V s γ)`, with its pointwise formula
  `TauCeti.WeakDerivStep.timeDependentTrajectorySection_apply_ae`.
* `TauCeti.WeakDerivStep.timeDependentTrajectorySection_congr`: it does not depend on the Lipschitz
  constant used to construct it.
* `TauCeti.WeakDerivStep.lipschitzWith_timeDependentTrajectorySection`: it is `(1 + K)`-Lipschitz.
* `TauCeti.WeakDerivStep.timeDependentTrajectorySection_eq_iff_isIntegralCurve` and
  `TauCeti.WeakDerivStep.timeDependentTrajectorySection_eq_zero_iff`: its level sets are
  trajectories.
* `TauCeti.WeakDerivStep.norm_timeDependentTrajectorySection_sub_sub_le`: a pointwise bound on the
  first-order remainder of `V` bounds the first-order remainder of the section.
* `TauCeti.WeakDerivStep.hasStrictFDerivAt_timeDependentTrajectorySection`: its strict derivative
  is the trajectory operator with coefficient `-V' s (γ s + ξ₀ s)`.
* `TauCeti.WeakDerivStep.contDiffAt_timeDependentTrajectorySection` and
  `TauCeti.WeakDerivStep.contDiff_timeDependentTrajectorySection`: it is `C^{n+1}` when the
  bundled derivative is uniformly `Cⁿ`.
* `TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection`: the section of a field Lipschitz
  on bounded sets, uniformly in time, around a bounded path, with its pointwise formula
  `TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection_apply_ae`.
* `boundedTimeDependentTrajectorySection_eq_timeDependentTrajectorySection_of_eqOn`, in the
  namespace `TauCeti.WeakDerivStep`: it agrees with the section of a field Lipschitz on all of
  `F` that agrees with `V` along the paths `γ` and `γ + ξ`.
* `TauCeti.WeakDerivStep.locallyLipschitz_boundedTimeDependentTrajectorySection`: it is locally
  Lipschitz.
* `TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection_eq_iff_isIntegralCurve` and
  `TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection_eq_zero_iff`: its level sets are
  trajectories.
* `TauCeti.WeakDerivStep.hasStrictFDerivAt_boundedTimeDependentTrajectorySection`: its strict
  derivative is the trajectory operator.
* `TauCeti.WeakDerivStep.contDiff_boundedTimeDependentTrajectorySection`: it is `C^{n+1}` when the
  bundled derivative is uniformly `Cⁿ` on every closed ball.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Chapter 2 (the
  trajectory section on Sobolev paths, in charts along a reference path).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  Atlantis Studies in Dynamical Systems 6, Atlantis Press/Springer, 2018 (time-dependent
  perturbations of negative gradient flows).
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology ZeroAtInfty

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : ℝ → F → F} {K : ℝ≥0} {γ : ℝ → F}

/-- For a jointly continuous time-dependent field `V` such that every `V t` is `K`-Lipschitz on a
set `s` containing the paths `γ` and `γ + ξ`, the difference `t ↦ V t (γ t + ξ t) - V t (γ t)`
along the Sobolev path `ξ`, evaluated through its continuous representative, lies in `Lᵖ`. -/
theorem memLp_apply_add_toZeroAtInfty_sub_of_lipschitzOnWith (hp : p ≠ ∞)
    (hVc : Continuous (Function.uncurry V)) {s : Set F} (hV : ∀ t, LipschitzOnWith K (V t) s)
    (hγ : AEStronglyMeasurable γ volume)
    {ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    (h₀ : ∀ t, γ t ∈ s) (h₁ : ∀ t, γ t + toZeroAtInfty (F := F) hp ξ t ∈ s) :
    MemLp (fun t ↦ V t (γ t + toZeroAtInfty (F := F) hp ξ t) - V t (γ t)) p
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
  refine (Lp.memLp (prev _ ξ)).of_le_mul (c := K) ?_ ?_
  · exact ((hVc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk
      (hγ.add (toZeroAtInfty (F := F) hp ξ).continuous.aestronglyMeasurable))).sub
      (hVc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hγ))).restrict
  · filter_upwards [ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty (F := F) hp ξ)] with t ht
    rw [ht, ← dist_eq_norm]
    exact ((hV t).dist_le_mul _ (h₁ t) _ (h₀ t)).trans_eq (by rw [dist_self_add_left])

/-- For a jointly continuous time-dependent field `V` which is `K`-Lipschitz in space at every
time, the difference `t ↦ V t (γ t + ξ t) - V t (γ t)` along a Sobolev path `ξ`, evaluated through
its continuous representative, lies in `Lᵖ`. -/
theorem memLp_apply_add_toZeroAtInfty_sub (hp : p ≠ ∞) (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    MemLp (fun t ↦ V t (γ t + toZeroAtInfty (F := F) hp ξ t) - V t (γ t)) p
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  memLp_apply_add_toZeroAtInfty_sub_of_lipschitzOnWith hp hVc
    (fun t ↦ (hV t).lipschitzOnWith (s := univ)) hγ (fun _ ↦ mem_univ _) fun _ ↦ mem_univ _

/-- The section `ξ ↦ ξ' - (V s (γ + ξ) - V s γ)` from `W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)`, for any
time-dependent field `V` and reference path `γ` for which `t ↦ V t (γ t + ξ t) - V t (γ t)` lies in
`Lᵖ` for every Sobolev path `ξ`, evaluated through its continuous representative. The
time-dependent trajectory section `TauCeti.WeakDerivStep.timeDependentTrajectorySection`, and the
trajectory sections `TauCeti.WeakDerivStep.trajectorySection` of a Lipschitz field and
`TauCeti.WeakDerivStep.boundedTrajectorySection` of a locally Lipschitz field around a bounded path,
are all of this form. -/
def trajectorySectionOfMemLp (V : ℝ → F → F) (γ : ℝ → F) (hp : p ≠ ∞)
    (hV : ∀ ξ : WeakDerivStep volume ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      MemLp (fun s ↦ V s (γ s + toZeroAtInfty (F := F) hp ξ s) - V s (γ s)) p
        (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  (ContinuousLinearMap.apply ℝ F (1 : ℝ)).compLpL p _ (weakFDerivL _ ξ) - (hV ξ).toLp _

/-- `TauCeti.WeakDerivStep.trajectorySectionOfMemLp` is the weak derivative, evaluated on the unit
vector, minus the class of `s ↦ V s (γ s + ξ s) - V s (γ s)` in `Lᵖ`. -/
theorem trajectorySectionOfMemLp_def (hp : p ≠ ∞)
    (hV : ∀ ξ : WeakDerivStep volume ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      MemLp (fun s ↦ V s (γ s + toZeroAtInfty (F := F) hp ξ s) - V s (γ s)) p
        (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    trajectorySectionOfMemLp V γ hp hV ξ =
      (ContinuousLinearMap.apply ℝ F (1 : ℝ)).compLpL p _ (weakFDerivL _ ξ) - (hV ξ).toLp _ :=
  (rfl)

/-- The pointwise formula for `TauCeti.WeakDerivStep.trajectorySectionOfMemLp`: almost everywhere,
its value at `ξ` is `ξ' s - (V s (γ s + ξ s) - V s (γ s))`. -/
theorem trajectorySectionOfMemLp_apply_ae (hp : p ≠ ∞)
    (hV : ∀ ξ : WeakDerivStep volume ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      MemLp (fun s ↦ V s (γ s + toZeroAtInfty (F := F) hp ξ s) - V s (γ s)) p
        (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    trajectorySectionOfMemLp V γ hp hV ξ =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      weakFDeriv _ ξ s 1 - (V s (γ s + toZeroAtInfty (F := F) hp ξ s) - V s (γ s)) := by
  rw [trajectorySectionOfMemLp]
  filter_upwards [Lp.coeFn_sub ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).compLpL p _
      (weakFDerivL _ ξ)) ((hV ξ).toLp _),
    (ContinuousLinearMap.apply ℝ F (1 : ℝ)).coeFn_compLpL (weakFDerivL _ ξ),
    (hV ξ).coeFn_toLp] with s hs hd hN
  rw [hs, Pi.sub_apply, hd, hN, weakFDerivL_apply, ContinuousLinearMap.apply_apply]

/-- `TauCeti.WeakDerivStep.trajectorySectionOfMemLp` vanishes at the reference path. -/
@[simp]
theorem trajectorySectionOfMemLp_zero (hp : p ≠ ∞)
    (hV : ∀ ξ : WeakDerivStep volume ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      MemLp (fun s ↦ V s (γ s + toZeroAtInfty (F := F) hp ξ s) - V s (γ s)) p
        (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :
    trajectorySectionOfMemLp V γ hp hV 0 = 0 := by
  rw [trajectorySectionOfMemLp, map_zero, map_zero, zero_sub, neg_eq_zero]
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [(hV 0).coeFn_toLp] with s hs
  rw [hs]
  simp

/-- **The time-dependent trajectory section** `ξ ↦ ξ' - (V s (γ + ξ) - V s γ)` of a jointly
continuous field `V`, Lipschitz in space uniformly in time, around a reference path `γ`, from
`W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)`. The path `ξ` enters through its continuous representative. When `γ`
is an integral curve of `V`, its zeros are the paths `ξ` for which `γ + ξ` is again an integral
curve (`TauCeti.WeakDerivStep.timeDependentTrajectorySection_eq_zero_iff`). -/
def timeDependentTrajectorySection (V : ℝ → F → F) (γ : ℝ → F) (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  trajectorySectionOfMemLp V γ hp (memLp_apply_add_toZeroAtInfty_sub hp hV hVc hγ) ξ

/-- The time-dependent trajectory section is the weak derivative, evaluated on the unit vector,
minus the class of `s ↦ V s (γ s + ξ s) - V s (γ s)` in `Lᵖ`. -/
theorem timeDependentTrajectorySection_def (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    timeDependentTrajectorySection V γ hV hVc hγ hp ξ =
      (ContinuousLinearMap.apply ℝ F (1 : ℝ)).compLpL p _ (weakFDerivL _ ξ) -
        (memLp_apply_add_toZeroAtInfty_sub hp hV hVc hγ ξ).toLp _ :=
  (rfl)

/-- The time-dependent trajectory section does not depend on the Lipschitz constant of `V` used to
construct it: sections built from two Lipschitz witnesses for the same field agree. -/
theorem timeDependentTrajectorySection_congr {K₁ K₂ : ℝ≥0} (hV₁ : ∀ t, LipschitzWith K₁ (V t))
    (hV₂ : ∀ t, LipschitzWith K₂ (V t)) (hVc : Continuous (Function.uncurry V))
    (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) :
    timeDependentTrajectorySection V γ hV₁ hVc hγ hp =
      timeDependentTrajectorySection V γ hV₂ hVc hγ hp :=
  (rfl)

/-- The pointwise formula for the time-dependent trajectory section: almost everywhere, its value
at `ξ` is `ξ' s - (V s (γ s + ξ s) - V s (γ s))`. -/
theorem timeDependentTrajectorySection_apply_ae (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    timeDependentTrajectorySection V γ hV hVc hγ hp ξ
      =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
        weakFDeriv _ ξ s 1 - (V s (γ s + toZeroAtInfty (F := F) hp ξ s) - V s (γ s)) :=
  trajectorySectionOfMemLp_apply_ae hp _ ξ

/-- The time-dependent trajectory section vanishes at the reference path. -/
@[simp]
theorem timeDependentTrajectorySection_zero (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) :
    timeDependentTrajectorySection V γ hV hVc hγ hp 0 = 0 :=
  trajectorySectionOfMemLp_zero hp _

/-- The time-dependent trajectory section is Lipschitz with constant `1 + K`: the derivative part
is `1`-Lipschitz for the graph norm and the field part is `K`-Lipschitz. -/
theorem lipschitzWith_timeDependentTrajectorySection (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) :
    LipschitzWith (1 + K) (timeDependentTrajectorySection V γ hV hVc hγ hp) := by
  refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
  have hm := memLp_apply_add_toZeroAtInfty_sub hp hV hVc hγ
  -- The difference splits into the derivative part along `ξ₁ - ξ₂` and the field part.
  have hS : timeDependentTrajectorySection V γ hV hVc hγ hp ξ₁ -
      timeDependentTrajectorySection V γ hV hVc hγ hp ξ₂ =
      (ContinuousLinearMap.apply ℝ F (1 : ℝ)).compLpL p _ (weakFDerivL _ (ξ₁ - ξ₂)) -
        ((hm ξ₁).toLp _ - (hm ξ₂).toLp _) := by
    rw [timeDependentTrajectorySection_def, timeDependentTrajectorySection_def, map_sub, map_sub]
    abel
  rw [NNReal.coe_add, NNReal.coe_one, add_mul, dist_eq_norm, dist_eq_norm, hS]
  refine norm_sub_le_of_le ?_ ?_
  · refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) (g := weakFDeriv _ (ξ₁ - ξ₂)) ?_).trans
      (mul_le_mul_of_nonneg_left (norm_weakFDeriv_le _ _) zero_le_one)
    filter_upwards [(ContinuousLinearMap.apply ℝ F (1 : ℝ)).coeFn_compLpL
      (weakFDerivL _ (ξ₁ - ξ₂))] with s hs
    rw [hs, weakFDerivL_apply, ContinuousLinearMap.apply_apply, one_mul]
    simpa using (weakFDeriv _ (ξ₁ - ξ₂) s).le_opNorm 1
  · refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := prev _ (ξ₁ - ξ₂)) ?_).trans
      (mul_le_mul_of_nonneg_left (norm_prev_le _ _) K.coe_nonneg)
    filter_upwards [Lp.coeFn_sub ((hm ξ₁).toLp _) ((hm ξ₂).toLp _), (hm ξ₁).coeFn_toLp,
      (hm ξ₂).coeFn_toLp, ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty (F := F) hp (ξ₁ - ξ₂))]
      with s hs h₁ h₂ hd
    simp only [hs, Pi.sub_apply, h₁, h₂, hd, map_sub (toZeroAtInfty (F := F) hp),
      sub_sub_sub_cancel_right, sub_apply]
    exact ((hV s).norm_sub_le _ _).trans_eq (by rw [add_sub_add_left_eq_sub])

/-- The time-dependent trajectory section is continuous. -/
@[fun_prop]
theorem continuous_timeDependentTrajectorySection (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) :
    Continuous (timeDependentTrajectorySection V γ hV hVc hγ hp) :=
  (lipschitzWith_timeDependentTrajectorySection hV hVc hγ hp).continuous

/-! ### Level sets of the section -/

/-- **Level sets of the time-dependent trajectory section are trajectories.** Let `γ` be a
reference path with continuous derivative `γ'`, and let `c` be the class of the residual
`s ↦ V s (γ s) - γ' s` in `Lᵖ`. A Sobolev path `ξ` is mapped to `c` exactly when `γ + ξ`, with `ξ`
read through its continuous representative, is an integral curve of the time-dependent field
`V`. -/
theorem timeDependentTrajectorySection_eq_iff_isIntegralCurve (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞)
    {γ' : ℝ → F} (hγ' : ∀ t, HasDerivAt γ (γ' t) t) (hγ'c : Continuous γ')
    {c : Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hc : c =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ V s (γ s) - γ' s)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    timeDependentTrajectorySection V γ hV hVc hγ hp ξ = c ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ)) V := by
  set ξc := toZeroAtInfty (F := F) hp ξ
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ' t).continuousAt
  have hg : Continuous fun s ↦ V s (γ s + ξc s) - γ' s :=
    (hVc.comp (continuous_id.prodMk (hγc.add ξc.continuous))).sub hγ'c
  -- The section takes the value `c` exactly when the weak derivative of `ξ` is
  -- `V (γ + ξ) - γ'` almost everywhere, that is, when `ξ` has this classical derivative.
  have hiff : timeDependentTrajectorySection V γ hV hVc hγ hp ξ = c ↔
      ∀ t, HasDerivAt ξc (V t (γ t + ξc t) - γ' t) t := by
    rw [forall_hasDerivAt_toZeroAtInfty_iff hp ξ hg]
    constructor
    · intro h
      have hae : (fun s ↦ weakFDeriv _ ξ s 1) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
          fun s ↦ V s (γ s + ξc s) - γ' s := by
        filter_upwards [timeDependentTrajectorySection_apply_ae hV hVc hγ hp ξ, hc]
          with s hs hcs
        rw [h, hcs, eq_comm, sub_eq_iff_eq_add] at hs
        rw [hs]
        abel
      exact (ae_restrict_iff' MeasurableSet.univ).1 hae |>.mono fun x hx ↦ hx (mem_univ x)
    · intro h
      refine Lp.ext ?_
      filter_upwards [timeDependentTrajectorySection_apply_ae hV hVc hγ hp ξ, hc,
        ae_restrict_of_ae h] with s hs hcs hd
      rw [hs, hcs, hd]
      abel
  rw [hiff]
  constructor
  · intro h t
    convert (hγ' t).add (h t) using 1
    simp [ξc]
  · intro h t
    convert (h t).sub (hγ' t) using 1
    ext r
    simp

/-- **Zeros of the time-dependent trajectory section are trajectories.** Let `γ` be an integral
curve of the time-dependent field `V`. A Sobolev path `ξ` is a zero of the section exactly when
`γ + ξ`, with `ξ` read through its continuous representative, is again an integral curve of
`V`. -/
theorem timeDependentTrajectorySection_eq_zero_iff (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞)
    (hγV : IsIntegralCurve γ V)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    timeDependentTrajectorySection V γ hV hVc hγ hp ξ = 0 ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ)) V :=
  timeDependentTrajectorySection_eq_iff_isIntegralCurve hV hVc hγ hp (γ' := fun t ↦ V t (γ t))
    hγV (hVc.comp (continuous_id.prodMk hγV.continuous))
    (by filter_upwards [Lp.coeFn_zero F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))] with s hs
        rw [hs, Pi.zero_apply, sub_self]) ξ

/-! ### The linearization -/

omit [CompleteSpace F] in
/-- The pointwise remainder of the time-dependent trajectory section: under the conclusion of
`UniformEquicontinuousOn.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt`, if the ball of radius
`r` around `γ t + a₀ t` lies in `s`, then for `a₁`, `a₂` uniformly `r`-close to `a₀` the
first-order remainder of `V t` at time `t` is at most `c ‖a₁ t - a₂ t‖`. -/
private theorem norm_apply_sub_sub_le_of_norm_sub_lt {s : Set F} {V' : ℝ → F → F →L[ℝ] F}
    {c η r : ℝ}
    (hη : ∀ t x₀ r, r ≤ η → ball x₀ r ⊆ s → ∀ x₁ ∈ ball x₀ r, ∀ x₂ ∈ ball x₀ r,
      ‖V t x₁ - V t x₂ - V' t x₀ (x₁ - x₂)‖ ≤ c * ‖x₁ - x₂‖) (hr : r ≤ η)
    {a₀ a₁ a₂ : C₀(ℝ, F)} {t : ℝ} (hs : ball (γ t + a₀ t) r ⊆ s) (h₁ : ‖a₁ - a₀‖ < r)
    (h₂ : ‖a₂ - a₀‖ < r) :
    ‖V t (γ t + a₁ t) - V t (γ t + a₂ t) - V' t (γ t + a₀ t) (a₁ t - a₂ t)‖ ≤
      c * ‖a₁ t - a₂ t‖ := by
  have h := hη t _ r hr hs _ (ZeroAtInftyContinuousMap.add_apply_mem_ball_add_apply h₁ t) _
    (ZeroAtInftyContinuousMap.add_apply_mem_ball_add_apply h₂ t)
  rwa [add_sub_add_left_eq_sub] at h

/-- The first-order remainder `S ξ₁ - S ξ₂ - D (ξ₁ - ξ₂)` of the time-dependent trajectory section
`S`, for the trajectory operator `D` with coefficient `-V' t (γ t + ξ₀ t)`, is pointwise minus the
first-order remainder of `V t` along the continuous representatives. -/
theorem timeDependentTrajectorySection_sub_sub_trajectoryOperator_ae
    (hV : ∀ t, LipschitzWith K (V t)) (hVc : Continuous (Function.uncurry V))
    (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) {V' : ℝ → F → F →L[ℝ] F}
    {ξ₀ ξ₁ ξ₂ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -V' t (γ t + toZeroAtInfty (F := F) hp ξ₀ t)) :
    timeDependentTrajectorySection V γ hV hVc hγ hp ξ₁ -
      timeDependentTrajectorySection V γ hV hVc hγ hp ξ₂ - trajectoryOperator AL (ξ₁ - ξ₂)
        =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦
          -(V t (γ t + toZeroAtInfty (F := F) hp ξ₁ t) -
            V t (γ t + toZeroAtInfty (F := F) hp ξ₂ t) -
            V' t (γ t + toZeroAtInfty (F := F) hp ξ₀ t)
              (toZeroAtInfty (F := F) hp ξ₁ t - toZeroAtInfty (F := F) hp ξ₂ t)) := by
  filter_upwards [Lp.coeFn_sub (timeDependentTrajectorySection V γ hV hVc hγ hp ξ₁ -
      timeDependentTrajectorySection V γ hV hVc hγ hp ξ₂) (trajectoryOperator AL (ξ₁ - ξ₂)),
    Lp.coeFn_sub (timeDependentTrajectorySection V γ hV hVc hγ hp ξ₁)
      (timeDependentTrajectorySection V γ hV hVc hγ hp ξ₂),
    timeDependentTrajectorySection_apply_ae hV hVc hγ hp ξ₁,
    timeDependentTrajectorySection_apply_ae hV hVc hγ hp ξ₂,
    trajectoryOperator_apply_ae AL (ξ₁ - ξ₂), Lp.coeFn_sub (weakFDeriv _ ξ₁) (weakFDeriv _ ξ₂),
    ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty (F := F) hp (ξ₁ - ξ₂)), hAL]
    with t h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [Pi.sub_apply] at h₀ h₁ h₅
  simp only [← weakFDerivL_apply, map_sub (weakFDerivL _)] at h₄
  simp only [h₀, h₁, h₂, h₃, h₄, weakFDerivL_apply, h₅, h₆, h₇,
    map_sub (toZeroAtInfty (F := F) hp), sub_apply, neg_apply]
  abel

/-- A pointwise bound by `c` on the first-order remainder of `V t` along the continuous
representatives bounds the first-order remainder of the time-dependent trajectory section by
`c ‖ξ₁ - ξ₂‖`. -/
theorem norm_timeDependentTrajectorySection_sub_sub_le (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞)
    {V' : ℝ → F → F →L[ℝ] F}
    {ξ₀ ξ₁ ξ₂ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -V' t (γ t + toZeroAtInfty (F := F) hp ξ₀ t)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, ‖V t (γ t + toZeroAtInfty (F := F) hp ξ₁ t) -
      V t (γ t + toZeroAtInfty (F := F) hp ξ₂ t) - V' t (γ t + toZeroAtInfty (F := F) hp ξ₀ t)
        (toZeroAtInfty (F := F) hp ξ₁ t - toZeroAtInfty (F := F) hp ξ₂ t)‖ ≤
          c * ‖toZeroAtInfty (F := F) hp ξ₁ t - toZeroAtInfty (F := F) hp ξ₂ t‖) :
    ‖timeDependentTrajectorySection V γ hV hVc hγ hp ξ₁ -
      timeDependentTrajectorySection V γ hV hVc hγ hp ξ₂ - trajectoryOperator AL (ξ₁ - ξ₂)‖ ≤
        c * ‖ξ₁ - ξ₂‖ := by
  rw [← norm_neg]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := prev _ (ξ₁ - ξ₂)) ?_).trans
    (mul_le_mul_of_nonneg_left (norm_prev_le _ _) hc)
  filter_upwards [Lp.coeFn_neg (timeDependentTrajectorySection V γ hV hVc hγ hp ξ₁ -
      timeDependentTrajectorySection V γ hV hVc hγ hp ξ₂ - trajectoryOperator AL (ξ₁ - ξ₂)),
    timeDependentTrajectorySection_sub_sub_trajectoryOperator_ae hV hVc hγ hp
      (ξ₁ := ξ₁) (ξ₂ := ξ₂) hAL,
    ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty (F := F) hp (ξ₁ - ξ₂))] with t hn hs hp'
  simp only [hn, Pi.neg_apply, hs, neg_neg, hp', map_sub (toZeroAtInfty (F := F) hp), sub_apply]
  exact h t

/-- **The linearization of the time-dependent trajectory section is the trajectory operator.**
Let each `V t` have derivative `V' t x` at every point `x` of a set `s`, with the family `V'`
uniformly equicontinuous on `s`, and let `ξ₀` be a Sobolev path such that `γ + ξ₀` stays at
distance at least `δ > 0` from the complement of `s`. Then the section is strictly differentiable
at `ξ₀`, and its derivative is the trajectory operator `ξ ↦ ξ' + A ξ` for the coefficient
`A t = -V' t (γ t + ξ₀ t)`. -/
theorem hasStrictFDerivAt_timeDependentTrajectorySection (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞)
    {s : Set F} {V' : ℝ → F → F →L[ℝ] F} (hV' : ∀ t, ∀ x ∈ s, HasFDerivAt (V t) (V' t x) x)
    (hV's : UniformEquicontinuousOn V' s)
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ t, ball (γ t + toZeroAtInfty (F := F) hp ξ₀ t) δ ⊆ s)
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -V' t (γ t + toZeroAtInfty (F := F) hp ξ₀ t)) :
    HasStrictFDerivAt (timeDependentTrajectorySection V γ hV hVc hγ hp) (trajectoryOperator AL)
      ξ₀ := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  -- A modulus for `V'` at the scale `c`, uniform in time, and a radius `r` within which it
  -- applies.
  obtain ⟨η, hη, hηc⟩ := hV's.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt hV' hc
  obtain ⟨r, hr0, hrη, hrδ⟩ : ∃ r, 0 < r ∧ r ≤ η ∧ r ≤ δ :=
    ⟨min η δ, lt_min hη hδ, min_le_left _ _, min_le_right _ _⟩
  -- Paths `r / 2`-close to `ξ₀` in `W^{1,p}` stay uniformly `r`-close to `ξ₀`, where the mean
  -- value inequality on balls around `γ + ξ₀` bounds the remainder pointwise.
  refine Metric.eventually_nhds_iff.2 ⟨r / 2, by positivity, ?_⟩
  rintro ⟨ξ₁, ξ₂⟩ hξ
  rw [dist_eq_norm] at hξ
  exact norm_timeDependentTrajectorySection_sub_sub_le hV hVc hγ hp hAL hc.le fun t ↦
    norm_apply_sub_sub_le_of_norm_sub_lt hηc hrη ((ball_subset_ball hrδ).trans (hs t))
      (norm_toZeroAtInfty_sub_lt hp ((norm_fst_le _).trans_lt hξ))
      (norm_toZeroAtInfty_sub_lt hp ((norm_snd_le _).trans_lt hξ))

/-! ### Higher regularity -/

/-- For a continuous reference path `γ` with bounded range, `ξ ↦ γ + ξ` is a smooth map from
`W^{1,p}(ℝ, F)` into bounded continuous paths: the sum of a constant and the Sobolev embedding. -/
private theorem exists_contDiff_add_toZeroAtInfty (hγ : Continuous γ)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    ∃ ι : WeakDerivStep volume ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) → ℝ →ᵇ F,
      ContDiff ℝ ω ι ∧ ∀ ξ t, ι ξ t = γ t + toZeroAtInfty (F := F) hp ξ t := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  exact ⟨fun ξ ↦ BoundedContinuousFunction.ofNormedAddCommGroup γ hγ C
      (fun t ↦ hC _ (mem_range_self t)) + ZeroAtInftyContinuousMap.toBCFₗᵢ ℝ (toZeroAtInfty hp ξ),
    contDiff_const.add ((ZeroAtInftyContinuousMap.toBCFₗᵢ ℝ).toContinuousLinearMap.comp
      (toZeroAtInfty (F := F) hp)).contDiff, fun ξ t ↦ by simp⟩

/-- Around a path `δ / 4`-close to `ξ₀` in `W^{1,p}`, balls of radius `δ / 2` lie in the balls of
radius `δ` around `γ + ξ₀`. -/
private theorem ball_add_toZeroAtInfty_subset (hp : p ≠ ∞)
    {ξ ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {δ : ℝ} (hξ : ξ ∈ ball ξ₀ (δ / 4)) (t : ℝ) :
    ball (γ t + toZeroAtInfty (F := F) hp ξ t) (δ / 2) ⊆
      ball (γ t + toZeroAtInfty (F := F) hp ξ₀ t) δ := by
  have hz := norm_toZeroAtInfty_sub_lt hp (r := δ / 2) (ξ := ξ) (ξ₀ := ξ₀)
    (by rw [← dist_eq_norm]; linarith [mem_ball.1 hξ])
  refine ball_subset_ball' ?_
  linarith [mem_ball.1 (ZeroAtInftyContinuousMap.add_apply_mem_ball_add_apply (γ := γ) hz t)]

/-- **The time-dependent trajectory section is `C^{n+1}`.** Let `γ` be a continuous reference path
with bounded range, and let the derivatives of the maps `V t` be bundled into bounded continuous
families `V' : F → (ℝ →ᵇ (F →L[ℝ] F))`: each `V t` has derivative `V' x t` at every point `x` of a
set `s`. If `V'` is uniformly `C^n` on `s` (`TauCeti.UniformContDiffOn`) and `γ + ξ₀` stays at
distance at least `δ > 0` from the complement of `s`, then the section is `C^{n+1}` at `ξ₀`. The
derivative at each nearby `ξ` is given by
`TauCeti.WeakDerivStep.hasStrictFDerivAt_timeDependentTrajectorySection`. -/
theorem contDiffAt_timeDependentTrajectorySection (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : Continuous γ)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) {s : Set F} {n : ℕ}
    {V' : F → ℝ →ᵇ (F →L[ℝ] F)} (hV' : ∀ t, ∀ x ∈ s, HasFDerivAt (V t) (V' x t) x)
    (hV'n : UniformContDiffOn ℝ n V' s)
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ t, ball (γ t + toZeroAtInfty (F := F) hp ξ₀ t) δ ⊆ s) :
    ContDiffAt ℝ (n + 1) (timeDependentTrajectorySection V γ hV hVc hγ.aestronglyMeasurable hp)
      ξ₀ := by
  -- Uniform continuity of the bundled `V'` makes the family `t ↦ (x ↦ V' x t)` uniformly
  -- equicontinuous on `s`.
  have hV'e : UniformEquicontinuousOn (fun t x ↦ V' x t) s :=
    BoundedContinuousFunction.uniformEquicontinuousOn_of_uniformContinuousOn (fun _ _ ↦ rfl)
      hV'n.uniformContinuousOn
  -- The superposition `t ↦ V' (f t)` along bounded continuous paths `f` with values in `s`; the
  -- Lipschitz constant bounds the derivatives at every time.
  have hΘ : ∀ f : ℝ →ᵇ F, ∃ Φ : ℝ →ᵇ (ℝ →ᵇ (F →L[ℝ] F)),
      (∀ t, f t ∈ s) → ∀ t, Φ t = V' (f t) := by
    intro f
    by_cases hf : ∀ t, f t ∈ s
    · exact ⟨.ofNormedAddCommGroup (fun t ↦ V' (f t))
        (hV'n.continuousOn.comp_continuous f.continuous hf) K fun t ↦
          (BoundedContinuousFunction.norm_le K.coe_nonneg).2 fun t' ↦
            (hV' t' _ (hf t)).le_of_lipschitz (hV t'), fun _ _ ↦ rfl⟩
    · exact ⟨0, fun h ↦ absurd h hf⟩
  choose Θ hΘ using hΘ
  -- The Sobolev embedding sends `ξ` affinely to the bounded continuous path `γ + ξ`.
  obtain ⟨ι, hιc, hι⟩ := exists_contDiff_add_toZeroAtInfty hγ hb hp
  -- Paths `δ / 4`-close to `ξ₀` stay `δ / 2` inside `s`.
  have hsξ : ∀ ξ ∈ ball ξ₀ (δ / 4), ∀ t,
      ball (γ t + toZeroAtInfty (F := F) hp ξ t) (δ / 2) ⊆ s := fun ξ hξ t ↦
    (ball_add_toZeroAtInfty_subset hp hξ t).trans (hs t)
  set μ := volume.restrict ((⊤ : Opens ℝ) : Set ℝ)
  refine contDiffAt_succ_iff_hasFDerivAt.2
    ⟨fun ξ ↦ trajectoryOperator (BoundedContinuousFunction.toLpTop μ ℝ
      (-BoundedContinuousFunction.diagCLM ℝ (Θ (ι ξ)))),
      ⟨ball ξ₀ (δ / 4), ball_mem_nhds _ (by positivity), fun ξ hξ ↦ ?_⟩, ?_⟩
  · -- The derivative at `ξ` is the trajectory operator with coefficient `-V' (γ t + ξ t) t`.
    refine (hasStrictFDerivAt_timeDependentTrajectorySection hV hVc hγ.aestronglyMeasurable hp
      (V' := fun t x ↦ V' x t) hV' hV'e (half_pos hδ) (hsξ ξ hξ) ?_).hasFDerivAt
    filter_upwards [BoundedContinuousFunction.coeFn_toLpTop (𝕜 := ℝ) μ
      (-BoundedContinuousFunction.diagCLM ℝ (Θ (ι ξ)))] with t ht
    rw [ht, neg_apply, BoundedContinuousFunction.diagCLM_apply,
      hΘ _ (fun t ↦ by rw [hι]; exact hsξ ξ hξ t (mem_ball_self (half_pos hδ))) t, hι]
  · -- It depends `Cⁿ` on `ξ`: the superposition operator `f ↦ V' ∘ f` is `Cⁿ`
    -- (`BoundedContinuousFunction.contDiffAt_of_forall_apply_eq`), the diagonal is continuous
    -- linear, and the trajectory operator depends smoothly on its `L∞` coefficient
    -- (`contDiff_trajectoryOperator`).
    have hΘc := BoundedContinuousFunction.contDiffAt_of_forall_apply_eq (Θ := Θ) (f₀ := ι ξ₀)
      hV'n hδ (fun t ↦ by rw [hι]; exact hs t) fun f hf t ↦ hΘ f (fun t ↦ hs t <| by
        rw [← hι]; exact (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hf) t
    exact (contDiff_trajectoryOperator (F := F) (mu := volume) (Omega := ⊤)
      (p := p)).contDiffAt.comp ξ₀ ((ContinuousLinearMap.contDiff _).contDiffAt.comp ξ₀
        ((ContinuousLinearMap.contDiff _).neg.contDiffAt.comp ξ₀
          (hΘc.comp ξ₀ (hιc.of_le le_top).contDiffAt)))

/-- **The time-dependent trajectory section is `C^{n+1}`, global form.** If each `V t` has
derivative `V' x t` at every `x`, and the bundled derivative `V' : F → (ℝ →ᵇ (F →L[ℝ] F))` is
uniformly `C^n` on all of `F`, then the section around a continuous reference path with bounded
range is `C^{n+1}`. -/
theorem contDiff_timeDependentTrajectorySection (hV : ∀ t, LipschitzWith K (V t))
    (hVc : Continuous (Function.uncurry V)) (hγ : Continuous γ)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) {n : ℕ} {V' : F → ℝ →ᵇ (F →L[ℝ] F)}
    (hV' : ∀ t x, HasFDerivAt (V t) (V' x t) x) (hV'n : UniformContDiffOn ℝ n V' univ) :
    ContDiff ℝ (n + 1) (timeDependentTrajectorySection V γ hV hVc hγ.aestronglyMeasurable hp) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_timeDependentTrajectorySection hV hVc hγ hb hp (fun t x _ ↦ hV' t x) hV'n one_pos
      fun _ ↦ subset_univ _

/-! ### Fields Lipschitz on bounded sets, along bounded paths -/

section Bounded

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- If `γ` is bounded by `C`, then `γ + a` is bounded by `C + ‖a‖`. -/
private theorem norm_add_apply_le {C : ℝ} (hC : ∀ x ∈ range γ, ‖x‖ ≤ C) (a : C₀(ℝ, F)) (t : ℝ) :
    ‖γ t + a t‖ ≤ C + ‖a‖ :=
  (norm_add_le _ _).trans (add_le_add (hC _ (mem_range_self t)) (a.norm_coe_le_norm t))

/-- For a jointly continuous time-dependent field `V` which is Lipschitz on every closed ball
around `0`, with a constant independent of time, and a reference path `γ` with bounded range, the
difference `t ↦ V t (γ t + ξ t) - V t (γ t)` along a Sobolev path `ξ`, evaluated through its
continuous representative, lies in `Lᵖ`: the paths `γ` and `γ + ξ` stay in a closed ball. -/
theorem memLp_apply_add_toZeroAtInfty_sub_of_isBounded_range (hp : p ≠ ∞)
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    MemLp (fun t ↦ V t (γ t + toZeroAtInfty (F := F) hp ξ t) - V t (γ t)) p
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  set ξc := toZeroAtInfty (F := F) hp ξ
  obtain ⟨K, hK⟩ := hV (C + ‖ξc‖)
  exact memLp_apply_add_toZeroAtInfty_sub_of_lipschitzOnWith hp hVc hK hγ
    (fun t ↦ mem_closedBall_zero_iff.2 ((hC _ (mem_range_self t)).trans
      (le_add_of_nonneg_right (norm_nonneg _))))
    fun t ↦ mem_closedBall_zero_iff.2 (norm_add_apply_le hC ξc t)

/-- **The time-dependent trajectory section around a bounded path**
`ξ ↦ ξ' - (V s (γ + ξ) - V s γ)`, from `W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)`, for a jointly continuous
field `V` which is Lipschitz on every closed ball around `0`, with a constant independent of time,
and a reference path `γ` with bounded range. The path `ξ` enters through its continuous
representative. Unlike `TauCeti.WeakDerivStep.timeDependentTrajectorySection`, `V` need not be
Lipschitz on all of `F`: every path `γ + ξ` is bounded. When `γ` is an integral curve of `V`, the
zeros of the section are exactly the paths `ξ` for which `γ + ξ` is again an integral curve
(`TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection_eq_zero_iff`). -/
def boundedTimeDependentTrajectorySection (V : ℝ → F → F) (γ : ℝ → F)
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  trajectorySectionOfMemLp V γ hp
    (memLp_apply_add_toZeroAtInfty_sub_of_isBounded_range hp hV hVc hγ hb) ξ

/-- The time-dependent trajectory section around a bounded path is the weak derivative, evaluated
on the unit vector, minus the class of `s ↦ V s (γ s + ξ s) - V s (γ s)` in `Lᵖ`. -/
theorem boundedTimeDependentTrajectorySection_def
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp ξ =
      (ContinuousLinearMap.apply ℝ F (1 : ℝ)).compLpL p _ (weakFDerivL _ ξ) -
        (memLp_apply_add_toZeroAtInfty_sub_of_isBounded_range hp hV hVc hγ hb ξ).toLp _ :=
  (rfl)

/-- The pointwise formula for the time-dependent trajectory section around a bounded path: almost
everywhere, its value at `ξ` is `ξ' s - (V s (γ s + ξ s) - V s (γ s))`. -/
theorem boundedTimeDependentTrajectorySection_apply_ae
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp ξ
      =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
        weakFDeriv _ ξ s 1 - (V s (γ s + toZeroAtInfty (F := F) hp ξ s) - V s (γ s)) :=
  trajectorySectionOfMemLp_apply_ae hp _ ξ

/-- The time-dependent trajectory section around a bounded path vanishes at the reference
path. -/
@[simp]
theorem boundedTimeDependentTrajectorySection_zero
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp 0 = 0 :=
  trajectorySectionOfMemLp_zero hp _

/-- **Locality of the time-dependent trajectory section.** If at every time the field `V` agrees
on a set `s` with a field `W`, Lipschitz in space uniformly in time, then their trajectory
sections agree at every Sobolev path `ξ` for which `γ` and `γ + ξ` take their values in `s`. -/
theorem boundedTimeDependentTrajectorySection_eq_timeDependentTrajectorySection_of_eqOn
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) {W : ℝ → F → F}
    (hW : ∀ t, LipschitzWith K (W t)) (hWc : Continuous (Function.uncurry W)) {s : Set F}
    (hWV : ∀ t, EqOn (W t) (V t) s)
    {ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    (h₀ : ∀ t, γ t ∈ s) (h₁ : ∀ t, γ t + toZeroAtInfty (F := F) hp ξ t ∈ s) :
    boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp ξ =
      timeDependentTrajectorySection W γ hW hWc hγ hp ξ := by
  refine Lp.ext ?_
  filter_upwards [boundedTimeDependentTrajectorySection_apply_ae hV hVc hγ hb hp ξ,
    timeDependentTrajectorySection_apply_ae hW hWc hγ hp ξ] with t hV' hW'
  rw [hV', hW', hWV t (h₀ t), hWV t (h₁ t)]

/-- For a field Lipschitz in space uniformly in time, the time-dependent trajectory section around
a bounded path is `TauCeti.WeakDerivStep.timeDependentTrajectorySection`. -/
theorem boundedTimeDependentTrajectorySection_eq_timeDependentTrajectorySection
    (hV : ∀ t, LipschitzWith K (V t)) (hVc : Continuous (Function.uncurry V))
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    boundedTimeDependentTrajectorySection V γ (fun _ ↦ ⟨K, fun t ↦ (hV t).lipschitzOnWith⟩) hVc
      hγ hb hp = timeDependentTrajectorySection V γ hV hVc hγ hp :=
  funext fun _ ↦ boundedTimeDependentTrajectorySection_eq_timeDependentTrajectorySection_of_eqOn
    _ hVc hγ hb hp hV hVc (fun _ ↦ eqOn_refl _ univ) (fun _ ↦ mem_univ _) fun _ ↦ mem_univ _

/-- **Cutting the field off.** Around each Sobolev path `ξ₀`, the time-dependent trajectory section
of a field `V` Lipschitz on bounded sets uniformly in time is the time-dependent trajectory section
of the field `W t = V t ∘ ρ`, Lipschitz on all of `F` uniformly in time, for the radial retraction
`ρ` onto a closed ball of radius `R + 2`, where `γ` and `γ + ξ₀` stay in the closed ball of radius
`R`, so that the unit balls around `γ + ξ₀` lie in the open ball of radius `R + 2`. -/
private theorem exists_lipschitzWith_boundedTimeDependentTrajectorySection_eq
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    ∃ (R : ℝ) (K : ℝ≥0) (W : ℝ → F → F) (hW : ∀ t, LipschitzWith K (W t))
      (hWc : Continuous (Function.uncurry W)),
      (∀ t, EqOn (W t) (V t) (closedBall 0 (R + 2))) ∧ (∀ t, ‖γ t‖ ≤ R) ∧
      (∀ t, ball (γ t + toZeroAtInfty (F := F) hp ξ₀ t) 1 ⊆ ball 0 (R + 2)) ∧
      ∀ ξ ∈ ball ξ₀ (1 / 2), boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp ξ =
        timeDependentTrajectorySection W γ hW hWc hγ hp ξ := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  set ξc₀ := toZeroAtInfty (F := F) hp ξ₀
  have hγR (t : ℝ) : ‖γ t‖ ≤ C + ‖ξc₀‖ :=
    (hC _ (mem_range_self t)).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hR : 0 ≤ C + ‖ξc₀‖ + 2 := by linarith [(norm_nonneg _).trans (hγR 0)]
  obtain ⟨K, hK⟩ := hV (C + ‖ξc₀‖ + 2)
  have hWV (t : ℝ) : EqOn (V t ∘ radialRetraction (C + ‖ξc₀‖ + 2)) (V t)
      (closedBall 0 (C + ‖ξc₀‖ + 2)) := fun x hx ↦ by
    rw [Function.comp_apply, radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 hx)]
  have hball (t : ℝ) : ball (γ t + ξc₀ t) 1 ⊆ ball 0 (C + ‖ξc₀‖ + 2) := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [norm_add_apply_le hC ξc₀ t]
  refine ⟨C + ‖ξc₀‖, K * 2, fun t ↦ V t ∘ radialRetraction (C + ‖ξc₀‖ + 2),
    fun t ↦ (hK t).comp_radialRetraction hR, hVc.comp (continuous_fst.prodMk
      ((lipschitzWith_radialRetraction hR).continuous.comp continuous_snd)),
    hWV, hγR, hball, fun ξ hξ ↦ ?_⟩
  -- Paths `1 / 2`-close to `ξ₀` have continuous representatives `1`-close to that of `ξ₀`.
  have hz : ‖toZeroAtInfty (F := F) hp ξ - ξc₀‖ < 1 :=
    norm_toZeroAtInfty_sub_lt hp (by rw [← dist_eq_norm]; linarith [mem_ball.1 hξ])
  exact boundedTimeDependentTrajectorySection_eq_timeDependentTrajectorySection_of_eqOn hV hVc hγ
    hb hp _ _ hWV (fun t ↦ mem_closedBall_zero_iff.2 (by linarith [hγR t])) fun t ↦
      ball_subset_closedBall
        (hball t (ZeroAtInftyContinuousMap.add_apply_mem_ball_add_apply (γ := γ) hz t))

/-- The time-dependent trajectory section around a bounded path is locally Lipschitz: near each
`ξ₀` it is the time-dependent trajectory section of a field Lipschitz on all of `F`. -/
theorem locallyLipschitz_boundedTimeDependentTrajectorySection
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    LocallyLipschitz (boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp) := fun ξ₀ ↦ by
  obtain ⟨_, K, W, hW, hWc, -, -, -, hS⟩ :=
    exists_lipschitzWith_boundedTimeDependentTrajectorySection_eq hV hVc hγ hb hp ξ₀
  refine ⟨1 + K, ball ξ₀ (1 / 2), ball_mem_nhds ξ₀ (by norm_num),
    LipschitzOnWith.of_dist_le_mul fun ξ hξ ξ' hξ' ↦ ?_⟩
  rw [hS ξ hξ, hS ξ' hξ']
  exact (lipschitzWith_timeDependentTrajectorySection hW hWc hγ hp).dist_le_mul ξ ξ'

/-- The time-dependent trajectory section around a bounded path is continuous. -/
@[fun_prop]
theorem continuous_boundedTimeDependentTrajectorySection
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    Continuous (boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp) :=
  (locallyLipschitz_boundedTimeDependentTrajectorySection hV hVc hγ hb hp).continuous

/-- **Level sets of the time-dependent trajectory section around a bounded path are
trajectories.** Let `γ` be a reference path with bounded range and continuous derivative `γ'`, and
let `c` be the class of the residual `s ↦ V s (γ s) - γ' s` in `Lᵖ`. A Sobolev path `ξ` is mapped
to `c` exactly when `γ + ξ`, with `ξ` read through its continuous representative, is an integral
curve of the time-dependent field `V`. -/
theorem boundedTimeDependentTrajectorySection_eq_iff_isIntegralCurve
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) {γ' : ℝ → F}
    (hγ' : ∀ t, HasDerivAt γ (γ' t) t) (hγ'c : Continuous γ')
    {c : Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hc : c =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ V s (γ s) - γ' s)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp ξ = c ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ)) V := by
  -- Along `γ` and `γ + ξ` the field agrees with a cutoff `W`, Lipschitz on all of `F`.
  obtain ⟨R, _, W, hW, hWc, hWV, hγR, hξR, hS⟩ :=
    exists_lipschitzWith_boundedTimeDependentTrajectorySection_eq hV hVc hγ hb hp ξ
  have hmem {x : F} (hx : ‖x‖ ≤ R) : x ∈ closedBall (0 : F) (R + 2) :=
    mem_closedBall_zero_iff.2 (by linarith)
  rw [hS ξ (mem_ball_self (by norm_num)), timeDependentTrajectorySection_eq_iff_isIntegralCurve hW
    hWc hγ hp hγ' hγ'c (by filter_upwards [hc] with s hs; rw [hs, hWV s (hmem (hγR s))]) ξ]
  exact forall_congr' fun t ↦ by
    simp only [Pi.add_apply, hWV t (ball_subset_closedBall (hξR t (mem_ball_self one_pos)))]

/-- **Zeros of the time-dependent trajectory section around a bounded path are trajectories.** Let
`γ` be an integral curve of `V` with bounded range. A Sobolev path `ξ` is a zero of the section
exactly when `γ + ξ`, with `ξ` read through its continuous representative, is again an integral
curve of `V`. -/
theorem boundedTimeDependentTrajectorySection_eq_zero_iff
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) (hγV : IsIntegralCurve γ V)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp ξ = 0 ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ)) V :=
  boundedTimeDependentTrajectorySection_eq_iff_isIntegralCurve hV hVc hγ hb hp
    (γ' := fun t ↦ V t (γ t)) hγV (hVc.comp (continuous_id.prodMk hγV.continuous))
    (by filter_upwards [Lp.coeFn_zero F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))] with s hs
        rw [hs, Pi.zero_apply, sub_self]) ξ

/-- **The linearization of the time-dependent trajectory section around a bounded path.** Let each
`V t` have derivative `V' t x` at every point `x`, with the family `V'` uniformly equicontinuous on
every closed ball around `0`. Then at every Sobolev path `ξ₀` the section is strictly
differentiable, and its derivative is the trajectory operator `ξ ↦ ξ' + A ξ` for the coefficient
`A t = -V' t (γ t + ξ₀ t)`. -/
theorem hasStrictFDerivAt_boundedTimeDependentTrajectorySection
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) {V' : ℝ → F → F →L[ℝ] F}
    (hV' : ∀ t x, HasFDerivAt (V t) (V' t x) x)
    (hV'e : ∀ R, UniformEquicontinuousOn V' (closedBall 0 R))
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -V' t (γ t + toZeroAtInfty (F := F) hp ξ₀ t)) :
    HasStrictFDerivAt (boundedTimeDependentTrajectorySection V γ hV hVc hγ hb hp)
      (trajectoryOperator AL) ξ₀ := by
  obtain ⟨R, _, W, hW, hWc, hWV, -, hξR, hS⟩ :=
    exists_lipschitzWith_boundedTimeDependentTrajectorySection_eq hV hVc hγ hb hp ξ₀
  -- On the open ball of radius `R + 2` the cutoff `W t` is `V t`, with derivative `V' t`.
  have hW' (t : ℝ) (x : F) (hx : x ∈ ball (0 : F) (R + 2)) : HasFDerivAt (W t) (V' t x) x :=
    (hV' t x).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ hWV t (ball_subset_closedBall hy))
  refine (hasStrictFDerivAt_timeDependentTrajectorySection hW hWc hγ hp hW'
    ((hV'e (R + 2)).mono ball_subset_closedBall) one_pos hξR hAL).congr_of_eventuallyEq
    (eventually_of_mem (ball_mem_nhds ξ₀ (by norm_num)) fun ξ hξ ↦ (hS ξ hξ).symm)

/-- **The time-dependent trajectory section around a bounded path is `C^{n+1}`.** Let `γ` be a
continuous reference path with bounded range, and let the derivatives of the maps `V t` be bundled
into bounded continuous families `V' : F → (ℝ →ᵇ (F →L[ℝ] F))`: each `V t` has derivative `V' x t`
at every point `x`. If `V'` is uniformly `C^n` (`TauCeti.UniformContDiffOn`) on every closed ball
around `0`, then the section is `C^{n+1}`. -/
theorem contDiff_boundedTimeDependentTrajectorySection
    (hV : ∀ R, ∃ K, ∀ t, LipschitzOnWith K (V t) (closedBall 0 R))
    (hVc : Continuous (Function.uncurry V)) (hγ : Continuous γ)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) {n : ℕ} {V' : F → ℝ →ᵇ (F →L[ℝ] F)}
    (hV' : ∀ t x, HasFDerivAt (V t) (V' x t) x)
    (hV'n : ∀ R, UniformContDiffOn ℝ n V' (closedBall 0 R)) :
    ContDiff ℝ (n + 1)
      (boundedTimeDependentTrajectorySection V γ hV hVc hγ.aestronglyMeasurable hb hp) := by
  -- Near each `ξ₀` the section is that of a cutoff `W`, which agrees with `V` on a ball containing
  -- a neighbourhood of `γ + ξ₀`, so `contDiffAt_timeDependentTrajectorySection` applies to it.
  refine contDiff_iff_contDiffAt.2 fun ξ₀ ↦ ?_
  obtain ⟨R, _, W, hW, hWc, hWV, -, hξR, hS⟩ :=
    exists_lipschitzWith_boundedTimeDependentTrajectorySection_eq hV hVc hγ.aestronglyMeasurable
      hb hp ξ₀
  have hW' (t : ℝ) (x : F) (hx : x ∈ ball (0 : F) (R + 2)) : HasFDerivAt (W t) (V' x t) x :=
    (hV' t x).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ hWV t (ball_subset_closedBall hy))
  exact (contDiffAt_timeDependentTrajectorySection hW hWc hγ hb hp hW'
    ((hV'n (R + 2)).mono ball_subset_closedBall) one_pos hξR).congr_of_eventuallyEq
    (eventually_of_mem (ball_mem_nhds ξ₀ (by norm_num)) fun ξ hξ ↦ hS ξ hξ)

end Bounded

end TauCeti.WeakDerivStep
