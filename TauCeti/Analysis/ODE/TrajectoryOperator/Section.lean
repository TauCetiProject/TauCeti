/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.TimeDependentSection
public import TauCeti.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# The trajectory section of a vector field on Sobolev paths

Let `V` be a vector field on a real Banach space `F` and `γ : ℝ → F` a reference path. A path near
`γ` is written `γ + ξ` with `ξ` in the Sobolev space `W^{1,p}(ℝ, F)`, `1 ≤ p < ∞`. The
**trajectory section** `TauCeti.WeakDerivStep.trajectorySection` is the map

`ξ ↦ ξ' - (V (γ + ξ) - V γ)`

from `W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)`. It differs from the expression `(γ + ξ)' - V (γ + ξ)`, in the
chart `ξ ↦ γ + ξ`, of the section `u ↦ u' - V (u)` by the residual `γ' - V γ` of the reference
path, which does not depend on `ξ`. So `γ + ξ` is an integral curve of `V` exactly when the
section takes the value `V γ - γ'` at `ξ`. When `γ` is itself an integral curve of `V`, the
residual vanishes, and the zeros of the section are the trajectories `γ + ξ` of `V`; for
`V = -∇f` these are the negative gradient trajectories of Schwarz's construction of Morse
homology. Here `ξ` is evaluated through its continuous representative
`TauCeti.WeakDerivStep.toZeroAtInfty`, and `V` is assumed Lipschitz, so that `V (γ + ξ) - V γ` is
bounded by `K ‖ξ‖` pointwise and lies in `Lᵖ`. The section is then Lipschitz with constant
`1 + K` (`TauCeti.WeakDerivStep.lipschitzWith_trajectorySection`).

The trajectory section is the time-dependent trajectory section
`TauCeti.WeakDerivStep.timeDependentTrajectorySection` of the constant family `fun _ ↦ V`
(`TauCeti.WeakDerivStep.timeDependentTrajectorySection_const`), and its Lipschitz bound, level sets,
linearization and higher regularity below are the corresponding time-dependent results for that
family.

The three main results are:

* **Level sets are trajectories**
  (`TauCeti.WeakDerivStep.trajectorySection_eq_iff_isIntegralCurve`). If `γ` is `C¹` with
  derivative `γ'`, then the section takes the value `V γ - γ'` at `ξ` exactly when `γ + ξ` is an
  integral curve of `V`. In particular, if `γ` is an integral curve of `V`, then `ξ` is a zero of
  the section exactly when `γ + ξ` is an integral curve of `V`
  (`TauCeti.WeakDerivStep.trajectorySection_eq_zero_iff`). Both directions rest on the
  identification of the weak derivative of `ξ` with the classical derivative of its continuous
  representative (`TauCeti.WeakDerivStep.forall_hasDerivAt_toZeroAtInfty_iff`).
* **The linearization is the trajectory operator**
  (`TauCeti.WeakDerivStep.hasStrictFDerivAt_trajectorySection`). If `V` is differentiable on a
  set `s` with a uniformly continuous derivative `V'`, and the path `γ + ξ₀` stays a fixed
  distance inside `s`, then the section is strictly differentiable at `ξ₀`, with derivative the
  trajectory operator `ξ ↦ ξ' - V' (γ + ξ₀) ξ` of `TauCeti.WeakDerivStep.trajectoryOperator`.
  Pointwise, the mean value inequality on balls around `γ + ξ₀` bounds the remainder by the
  oscillation of `V'` times `‖ξ₁ - ξ₂‖`; the uniform bound on the continuous representative by the
  Sobolev norm keeps all nearby paths inside these balls, so one modulus of continuity of `V'`
  serves at every time. If `γ` has bounded range, it suffices that `V'` be uniformly continuous on
  balls around `0`
  (`TauCeti.WeakDerivStep.hasStrictFDerivAt_trajectorySection_of_isBounded_range`), for instance
  continuous on a proper space.
* **Higher regularity** (`TauCeti.WeakDerivStep.contDiffAt_trajectorySection`). If `γ` is
  continuous with bounded range and `V` is uniformly `C^{n+1}` (`TauCeti.UniformContDiffOn`) on a
  set that `γ + ξ₀` stays a fixed distance inside, then the section is `C^{n+1}` at `ξ₀`. On a
  proper space a `Cⁿ` field, `n ≤ ∞`, therefore gives a `Cⁿ` section
  (`TauCeti.WeakDerivStep.contDiff_boundedTrajectorySection`). The Sard--Smale theorem asks
  for this finite-order regularity of a Fredholm map, above its index.

Strict differentiability is what the implicit function theorem needs: when the trajectory operator
is moreover Fredholm and surjective, a neighbourhood of `ξ₀` in the level set of the section
through `ξ₀` (its zero set, when the section vanishes at `ξ₀`) is homeomorphic to an open subset
of `ℝ^n`, `n` the index, by a chart (`TauCeti.levelSetChartModel`).

**Locally Lipschitz fields.** The section depends only on the values of `V` along the paths
`γ + ξ`. When `γ` has bounded range, these paths are bounded, so on a proper space a locally
Lipschitz field suffices: `TauCeti.WeakDerivStep.boundedTrajectorySection` is the section
`ξ ↦ ξ' - (V (γ + ξ) - V γ)` for such a field, defined on all of `W^{1,p}(ℝ, F)`, and for a
Lipschitz field it is `TauCeti.WeakDerivStep.trajectorySection`. It is the time-dependent
trajectory section around a bounded path
`TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection` of the constant family `fun _ ↦ V`
(`TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection_const`), since on a proper space a
locally Lipschitz field is Lipschitz on every closed ball. So the level-set description, the
linearization and the higher regularity are the corresponding time-dependent results, with zeros
exactly the trajectories of `V` itself. Along a negative gradient trajectory of a `C²` function this
gives `IsIntegralCurve.exists_openPartialHomeomorph_setOf_isIntegralCurve_neg_gradient`, in
`TauCeti.Analysis.Calculus.Morse.Fredholm`, with no global Lipschitz bound on the gradient.

## Main declarations

* `TauCeti.WeakDerivStep.trajectorySection`: the section `ξ ↦ ξ' - (V (γ + ξ) - V γ)`, built,
  like `TauCeti.WeakDerivStep.boundedTrajectorySection`, from
  `TauCeti.WeakDerivStep.trajectorySectionOfMemLp`.
* `TauCeti.WeakDerivStep.timeDependentTrajectorySection_const`: it is the time-dependent trajectory
  section of the constant family `fun _ ↦ V`.
* `TauCeti.WeakDerivStep.trajectorySection_apply_ae`: its pointwise formula.
* `TauCeti.WeakDerivStep.trajectorySection_congr`: it does not depend on the Lipschitz constant
  used to construct it.
* `TauCeti.WeakDerivStep.lipschitzWith_trajectorySection`: it is `(1 + K)`-Lipschitz.
* `TauCeti.WeakDerivStep.trajectorySection_eq_iff_isIntegralCurve`: its level set at `V γ - γ'`
  consists of the paths `ξ` for which `γ + ξ` is an integral curve of `V`.
* `TauCeti.WeakDerivStep.trajectorySection_eq_zero_iff`: when `γ` is an integral curve of `V`, its
  zeros are the paths `ξ` for which `γ + ξ` is again an integral curve of `V`.
* `TauCeti.WeakDerivStep.norm_trajectorySection_sub_sub_le`: a pointwise bound on the first-order
  remainder of `V` bounds the first-order remainder of the section.
* `TauCeti.WeakDerivStep.hasStrictFDerivAt_trajectorySection`: its strict derivative is the
  trajectory operator.
* `TauCeti.WeakDerivStep.hasStrictFDerivAt_trajectorySection_of_isBounded_range`: the same along
  a reference path with bounded range.
* `TauCeti.WeakDerivStep.contDiffAt_trajectorySection`: it is `C^{n+1}` at `ξ₀` when `V` is
  uniformly `C^{n+1}` near `γ + ξ₀`.
* `TauCeti.WeakDerivStep.contDiff_trajectorySection`: it is `C^{n+1}` when `V` is uniformly
  `C^{n+1}` on all of `F`.
* `TauCeti.WeakDerivStep.boundedTrajectorySection`: the section of a locally Lipschitz field
  around a bounded path, with its pointwise formula
  `TauCeti.WeakDerivStep.boundedTrajectorySection_apply_ae`.
* `TauCeti.WeakDerivStep.boundedTimeDependentTrajectorySection_const`: it is the time-dependent
  trajectory section around a bounded path of the constant family `fun _ ↦ V`.
* `TauCeti.WeakDerivStep.boundedTrajectorySection_eq_trajectorySection_of_eqOn`: it agrees with the
  section of a Lipschitz field that agrees with `V` along the paths `γ` and `γ + ξ`;
  `TauCeti.WeakDerivStep.boundedTrajectorySection_eq_trajectorySection` for `V` itself Lipschitz.
* `TauCeti.WeakDerivStep.locallyLipschitz_boundedTrajectorySection`: it is locally Lipschitz.
* `TauCeti.WeakDerivStep.boundedTrajectorySection_eq_iff_isIntegralCurve` and
  `TauCeti.WeakDerivStep.boundedTrajectorySection_eq_zero_iff`: its level sets are trajectories.
* `TauCeti.WeakDerivStep.hasStrictFDerivAt_boundedTrajectorySection`: its strict derivative is the
  trajectory operator, for a field with continuous derivative on a proper space.
* `TauCeti.WeakDerivStep.contDiff_boundedTrajectorySection`: on a proper space, it is `Cⁿ` when
  `V` is.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Chapter 2 (the
  trajectory section on Sobolev paths and its linearization).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix A
  (Fredholm sections and the implicit function theorem).
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology ZeroAtInfty

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : F → F} {K : ℝ≥0} {γ : ℝ → F}

/-- For a Lipschitz field `V`, the difference `s ↦ V (γ s + ξ s) - V (γ s)` along a Sobolev path
`ξ`, evaluated through its continuous representative, lies in `Lᵖ`. -/
theorem memLp_comp_add_toZeroAtInfty_sub (hp : p ≠ ∞) (hV : LipschitzWith K V)
    (hγ : AEStronglyMeasurable γ volume)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    MemLp (fun s ↦ V (γ s + toZeroAtInfty (F := F) hp ξ s) - V (γ s)) p
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  memLp_apply_add_toZeroAtInfty_sub (V := fun _ ↦ V) hp (fun _ ↦ hV)
    (hV.continuous.comp continuous_snd) hγ ξ

/-- **The trajectory section** `ξ ↦ ξ' - (V (γ + ξ) - V γ)` of a Lipschitz vector field `V` around
a reference path `γ`, from `W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)`. The path `ξ` enters through its
continuous representative. When `γ` is an integral curve of `V`, its zeros are the paths `ξ` for
which `γ + ξ` is again an integral curve (`TauCeti.WeakDerivStep.trajectorySection_eq_zero_iff`);
for a general `C¹` reference path the trajectories `γ + ξ` form the level set at `V γ - γ'`
(`TauCeti.WeakDerivStep.trajectorySection_eq_iff_isIntegralCurve`). -/
def trajectorySection (V : F → F) (γ : ℝ → F) (hV : LipschitzWith K V)
    (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  trajectorySectionOfMemLp (fun _ ↦ V) γ hp (memLp_comp_add_toZeroAtInfty_sub hp hV hγ) ξ

/-- The trajectory section is the weak derivative, evaluated on the unit vector, minus the class
of `s ↦ V (γ s + ξ s) - V (γ s)` in `Lᵖ`. -/
theorem trajectorySection_def (hV : LipschitzWith K V) (hγ : AEStronglyMeasurable γ volume)
    (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    trajectorySection V γ hV hγ hp ξ =
      (ContinuousLinearMap.apply ℝ F (1 : ℝ)).compLpL p _ (weakFDerivL _ ξ) -
        (memLp_comp_add_toZeroAtInfty_sub hp hV hγ ξ).toLp _ :=
  trajectorySectionOfMemLp_def hp _ ξ

/-- The trajectory section does not depend on the Lipschitz constant of `V` used to construct it:
sections built from two Lipschitz witnesses for the same field agree. -/
theorem trajectorySection_congr {K₁ K₂ : ℝ≥0} (hV₁ : LipschitzWith K₁ V)
    (hV₂ : LipschitzWith K₂ V) (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) :
    trajectorySection V γ hV₁ hγ hp = trajectorySection V γ hV₂ hγ hp :=
  (rfl)

/-- The pointwise formula for the trajectory section: almost everywhere,
`trajectorySection V γ hV hγ hp ξ s = ξ' s - (V (γ s + ξ s) - V (γ s))`. -/
theorem trajectorySection_apply_ae (hV : LipschitzWith K V) (hγ : AEStronglyMeasurable γ volume)
    (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    trajectorySection V γ hV hγ hp ξ =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      weakFDeriv _ ξ s 1 - (V (γ s + toZeroAtInfty (F := F) hp ξ s) - V (γ s)) :=
  trajectorySectionOfMemLp_apply_ae hp _ ξ

/-- The trajectory section vanishes at the reference path. -/
@[simp]
theorem trajectorySection_zero (hV : LipschitzWith K V) (hγ : AEStronglyMeasurable γ volume)
    (hp : p ≠ ∞) : trajectorySection V γ hV hγ hp 0 = 0 :=
  trajectorySectionOfMemLp_zero hp _

/-- For a field independent of time, the time-dependent trajectory section is the autonomous
trajectory section `TauCeti.WeakDerivStep.trajectorySection`. -/
@[simp]
theorem timeDependentTrajectorySection_const (hV : LipschitzWith K V)
    (hVc : Continuous (Function.uncurry fun _ : ℝ ↦ V)) (hγ : AEStronglyMeasurable γ volume)
    (hp : p ≠ ∞) :
    timeDependentTrajectorySection (fun _ ↦ V) γ (fun _ ↦ hV) hVc hγ hp =
      trajectorySection V γ hV hγ hp := by
  ext1 ξ
  rw [timeDependentTrajectorySection_def, trajectorySection_def]

/-- The trajectory section is Lipschitz with constant `1 + K`: the derivative part is
`1`-Lipschitz for the graph norm and the field part is `K`-Lipschitz. -/
theorem lipschitzWith_trajectorySection (hV : LipschitzWith K V)
    (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) :
    LipschitzWith (1 + K) (trajectorySection V γ hV hγ hp) := by
  rw [← timeDependentTrajectorySection_const hV (hV.continuous.comp continuous_snd)]
  exact lipschitzWith_timeDependentTrajectorySection _ _ hγ hp

/-- The trajectory section is continuous. -/
@[fun_prop]
theorem continuous_trajectorySection (hV : LipschitzWith K V)
    (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) :
    Continuous (trajectorySection V γ hV hγ hp) :=
  (lipschitzWith_trajectorySection hV hγ hp).continuous

/-! ### Level sets of the section -/

/-- **Level sets of the trajectory section are trajectories.** Let `V` be a Lipschitz vector field
and `γ` a reference path with continuous derivative `γ'`, and let `c` be the class of the
residual `V γ - γ'` in `Lᵖ`. A Sobolev path `ξ` is mapped to `c` by the trajectory section exactly
when `γ + ξ`, with `ξ` read through its continuous representative, is an integral curve of `V`. -/
theorem trajectorySection_eq_iff_isIntegralCurve (hV : LipschitzWith K V)
    (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) {γ' : ℝ → F}
    (hγ' : ∀ t, HasDerivAt γ (γ' t) t) (hγ'c : Continuous γ')
    {c : Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hc : c =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ V (γ s) - γ' s)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    trajectorySection V γ hV hγ hp ξ = c ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ)) fun _ ↦ V := by
  rw [← timeDependentTrajectorySection_const hV (hV.continuous.comp continuous_snd)]
  exact timeDependentTrajectorySection_eq_iff_isIntegralCurve _ _ hγ hp hγ' hγ'c hc ξ

/-- **Zeros of the trajectory section are trajectories.** Let `γ` be an integral curve of a
Lipschitz vector field `V`. A Sobolev path `ξ` is a zero of the trajectory section exactly when
`γ + ξ`, with `ξ` read through its continuous representative, is again an integral curve of
`V`. -/
theorem trajectorySection_eq_zero_iff (hV : LipschitzWith K V) (hγ : AEStronglyMeasurable γ volume)
    (hp : p ≠ ∞) (hγV : IsIntegralCurve γ fun _ ↦ V)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    trajectorySection V γ hV hγ hp ξ = 0 ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ)) fun _ ↦ V :=
  trajectorySection_eq_iff_isIntegralCurve hV hγ hp (γ' := fun t ↦ V (γ t)) hγV
    (hV.continuous.comp hγV.continuous)
    (by filter_upwards [Lp.coeFn_zero F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))] with s hs
        rw [hs, Pi.zero_apply, sub_self]) ξ

/-! ### The linearization -/

/-- The first-order remainder `S ξ₁ - S ξ₂ - D (ξ₁ - ξ₂)` of the trajectory section `S`, for the
trajectory operator `D` with coefficient `-V' (γ + ξ₀)`, is pointwise minus the first-order
remainder of `V` along the continuous representatives. -/
theorem trajectorySection_sub_sub_trajectoryOperator_ae (hV : LipschitzWith K V)
    (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) {V' : F → F →L[ℝ] F}
    {ξ₀ ξ₁ ξ₂ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -V' (γ t + toZeroAtInfty (F := F) hp ξ₀ t)) :
    trajectorySection V γ hV hγ hp ξ₁ - trajectorySection V γ hV hγ hp ξ₂ -
      trajectoryOperator AL (ξ₁ - ξ₂) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun t ↦
        -(V (γ t + toZeroAtInfty (F := F) hp ξ₁ t) - V (γ t + toZeroAtInfty (F := F) hp ξ₂ t) -
          V' (γ t + toZeroAtInfty (F := F) hp ξ₀ t)
            (toZeroAtInfty (F := F) hp ξ₁ t - toZeroAtInfty (F := F) hp ξ₂ t)) := by
  rw [← timeDependentTrajectorySection_const hV (hV.continuous.comp continuous_snd)]
  exact timeDependentTrajectorySection_sub_sub_trajectoryOperator_ae _ _ hγ hp
    (V' := fun _ ↦ V') hAL

/-- A pointwise bound by `c` on the first-order remainder of `V` along the continuous
representatives bounds the first-order remainder of the trajectory section by `c ‖ξ₁ - ξ₂‖`. -/
theorem norm_trajectorySection_sub_sub_le (hV : LipschitzWith K V)
    (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) {V' : F → F →L[ℝ] F}
    {ξ₀ ξ₁ ξ₂ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -V' (γ t + toZeroAtInfty (F := F) hp ξ₀ t)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, ‖V (γ t + toZeroAtInfty (F := F) hp ξ₁ t) -
      V (γ t + toZeroAtInfty (F := F) hp ξ₂ t) - V' (γ t + toZeroAtInfty (F := F) hp ξ₀ t)
        (toZeroAtInfty (F := F) hp ξ₁ t - toZeroAtInfty (F := F) hp ξ₂ t)‖ ≤
          c * ‖toZeroAtInfty (F := F) hp ξ₁ t - toZeroAtInfty (F := F) hp ξ₂ t‖) :
    ‖trajectorySection V γ hV hγ hp ξ₁ - trajectorySection V γ hV hγ hp ξ₂ -
      trajectoryOperator AL (ξ₁ - ξ₂)‖ ≤ c * ‖ξ₁ - ξ₂‖ := by
  rw [← timeDependentTrajectorySection_const hV (hV.continuous.comp continuous_snd)]
  exact norm_timeDependentTrajectorySection_sub_sub_le _ _ hγ hp (V' := fun _ ↦ V') hAL hc h

/-- **The linearization of the trajectory section is the trajectory operator.** Let `V` be a
Lipschitz vector field which on a set `s` has derivative `V'`, uniformly continuous on `s`, and let
`ξ₀` be a Sobolev path such that `γ + ξ₀` stays at distance at least `δ > 0` from the complement of
`s`. Then the trajectory section is strictly differentiable at `ξ₀`, and its derivative is the
trajectory operator `ξ ↦ ξ' + A ξ` for the coefficient `A = -V' (γ + ξ₀)`. -/
theorem hasStrictFDerivAt_trajectorySection (hV : LipschitzWith K V)
    (hγ : AEStronglyMeasurable γ volume) (hp : p ≠ ∞) {s : Set F} {V' : F → F →L[ℝ] F}
    (hV' : ∀ x ∈ s, HasFDerivAt V (V' x) x) (hV's : UniformContinuousOn V' s)
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ t, ball (γ t + toZeroAtInfty (F := F) hp ξ₀ t) δ ⊆ s)
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -V' (γ t + toZeroAtInfty (F := F) hp ξ₀ t)) :
    HasStrictFDerivAt (trajectorySection V γ hV hγ hp) (trajectoryOperator AL) ξ₀ := by
  rw [← timeDependentTrajectorySection_const hV (hV.continuous.comp continuous_snd)]
  exact hasStrictFDerivAt_timeDependentTrajectorySection _ _ hγ hp (V' := fun _ ↦ V')
    (fun _ ↦ hV')
    (((uniformEquicontinuousOn_unique (ι := Unit) (F := fun _ ↦ V')).2 hV's).comp fun _ : ℝ ↦ ())
    hδ hs hAL

/-- **The linearization along a bounded reference path.** Let `V` be a Lipschitz vector field with
derivative `V'` everywhere, uniformly continuous on every ball around `0`, and let `γ` have
bounded range. Then at every Sobolev path `ξ₀` the trajectory section is strictly
differentiable, and its derivative is the trajectory operator `ξ ↦ ξ' + A ξ` for the coefficient
`A = -V' (γ + ξ₀)`. -/
theorem hasStrictFDerivAt_trajectorySection_of_isBounded_range (hV : LipschitzWith K V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    {V' : F → F →L[ℝ] F} (hV' : ∀ x, HasFDerivAt V (V' x) x)
    (hV's : ∀ r, UniformContinuousOn V' (ball 0 r))
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -V' (γ t + toZeroAtInfty (F := F) hp ξ₀ t)) :
    HasStrictFDerivAt (trajectorySection V γ hV hγ hp) (trajectoryOperator AL) ξ₀ := by
  -- The path `γ + ξ₀` stays in a ball around `0`, whose unit thickening serves as `s`.
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  set ξc := toZeroAtInfty (F := F) hp ξ₀
  refine hasStrictFDerivAt_trajectorySection hV hγ hp (s := ball 0 (C + ‖ξc‖ + 1))
    (fun x _ ↦ hV' x) (hV's _) one_pos (fun t ↦ ball_subset_ball' ?_) hAL
  rw [dist_zero_right]
  linarith [norm_add_le (γ t) (ξc t), hC _ (mem_range_self t), ξc.norm_coe_le_norm t]

/-! ### Higher regularity -/

/-- **The trajectory section is `C^{n+1}`.** Let `V` be a Lipschitz vector field which is uniformly
`C^{n+1}` on a set `s` (`TauCeti.UniformContDiffOn`), let `γ` be a continuous reference path with
bounded range, and let `ξ₀` be a Sobolev path such that `γ + ξ₀` stays at distance at least
`δ > 0` from the complement of `s`. Then the trajectory section is `C^{n+1}` at `ξ₀`. The
derivative at each nearby `ξ` is given by
`TauCeti.WeakDerivStep.hasStrictFDerivAt_trajectorySection`. -/
theorem contDiffAt_trajectorySection (hV : LipschitzWith K V) (hγ : Continuous γ)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) {s : Set F} {n : ℕ}
    (hVs : UniformContDiffOn ℝ (n + 1) V s)
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ t, ball (γ t + toZeroAtInfty (F := F) hp ξ₀ t) δ ⊆ s) :
    ContDiffAt ℝ (n + 1) (trajectorySection V γ hV hγ.aestronglyMeasurable hp) ξ₀ := by
  -- The derivative of `V`, bundled as a family constant in time.
  obtain ⟨-, V', hV', -, hV'n⟩ := uniformContDiffOn_succ_iff.1 hVs
  rw [← timeDependentTrajectorySection_const hV (hV.continuous.comp continuous_snd)]
  exact contDiffAt_timeDependentTrajectorySection _ _ hγ hb hp
    (V' := fun x ↦ BoundedContinuousFunction.constCLM ℝ ℝ (V' x))
    (fun _ x hx ↦ by simpa using hV' x hx) (hV'n.continuousLinearMap_comp _) hδ hs

/-- **The trajectory section is `C^{n+1}`, global form.** If the Lipschitz field `V` is uniformly
`C^{n+1}` on all of `F`, then the trajectory section around a continuous reference path with
bounded range is `C^{n+1}`. -/
theorem contDiff_trajectorySection (hV : LipschitzWith K V) (hγ : Continuous γ)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) {n : ℕ}
    (hVn : UniformContDiffOn ℝ (n + 1) V univ) :
    ContDiff ℝ (n + 1) (trajectorySection V γ hV hγ.aestronglyMeasurable hp) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_trajectorySection hV hγ hb hp hVn one_pos fun _ ↦ subset_univ _

/-! ### Locally Lipschitz fields along bounded paths -/

section LocallyLipschitz

variable [ProperSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- On a proper space a locally Lipschitz field, seen as a family constant in time, is Lipschitz on
every closed ball around `0`, uniformly in time. -/
theorem exists_lipschitzOnWith_closedBall_of_locallyLipschitz (hV : LocallyLipschitz V)
    (R : ℝ) : ∃ K, ∀ _ : ℝ, LipschitzOnWith K V (closedBall 0 R) :=
  (hV.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R)).imp
    fun _ hK _ ↦ hK

omit [CompleteSpace F] [ProperSpace F] in
/-- At each point `x`, a `C¹` field `W` has derivative `fderiv ℝ W x`, read at any time `t` in
its derivative bundled as a family of bounded continuous functions constant in time. -/
theorem hasFDerivAt_constCLM_fderiv {W : F → F} (hW : ContDiff ℝ 1 W) (t : ℝ) (x : F) :
    HasFDerivAt W (BoundedContinuousFunction.constCLM ℝ ℝ (fderiv ℝ W x) t) x := by
  simpa using (hW.differentiable one_ne_zero x).hasFDerivAt

omit [CompleteSpace F] in
/-- On a proper space, the derivative of a `C^{m+1}` field, bundled as a family of bounded
continuous functions constant in time, is uniformly `Cᵐ` on every closed ball. -/
theorem uniformContDiffOn_constCLM_fderiv {W : F → F} {m : ℕ} (hW : ContDiff ℝ (m + 1) W)
    (R : ℝ) :
    UniformContDiffOn ℝ m
      (fun x ↦ BoundedContinuousFunction.constCLM ℝ ℝ (fderiv ℝ W x) : F → ℝ →ᵇ (F →L[ℝ] F))
      (closedBall 0 R) :=
  ((hW.fderiv_right le_rfl).contDiffOn.uniformContDiffOn univ_mem
    (isCompact_closedBall 0 R)).continuousLinearMap_comp _

omit [CompleteSpace F] in
/-- On a proper space, the derivative of a `C¹` field, bundled as a family of bounded continuous
functions constant in time, is uniformly continuous on every closed ball. -/
theorem uniformContinuousOn_constCLM_fderiv {W : F → F} (hW : ContDiff ℝ 1 W) (R : ℝ) :
    UniformContinuousOn
      (fun x ↦ BoundedContinuousFunction.constCLM ℝ ℝ (fderiv ℝ W x) : F → ℝ →ᵇ (F →L[ℝ] F))
      (closedBall 0 R) :=
  (uniformContDiffOn_constCLM_fderiv (m := 0) (by simpa using hW) R).uniformContinuousOn

/-- For a locally Lipschitz field `V` on a proper space and a reference path `γ` with bounded
range, the difference `s ↦ V (γ s + ξ s) - V (γ s)` along a Sobolev path `ξ`, evaluated through
its continuous representative, lies in `Lᵖ`: the path `γ + ξ` stays in a closed ball, on which `V`
is Lipschitz. -/
theorem memLp_comp_add_toZeroAtInfty_sub_of_locallyLipschitz (hp : p ≠ ∞)
    (hV : LocallyLipschitz V) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ))
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    MemLp (fun s ↦ V (γ s + toZeroAtInfty (F := F) hp ξ s) - V (γ s)) p
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  memLp_apply_add_toZeroAtInfty_sub_of_isBounded_range (V := fun _ ↦ V) hp
    (exists_lipschitzOnWith_closedBall_of_locallyLipschitz hV) (hV.continuous.comp continuous_snd)
    hγ hb ξ

/-- **The trajectory section of a locally Lipschitz field around a bounded path**
`ξ ↦ ξ' - (V (γ + ξ) - V γ)`, from `W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)`, for a locally Lipschitz vector
field `V` on a proper space and a reference path `γ` with bounded range. The path `ξ` enters
through its continuous representative. Unlike `TauCeti.WeakDerivStep.trajectorySection`, `V` need
not be globally Lipschitz: every path `γ + ξ` is bounded, and `V` is Lipschitz on bounded sets.
When `γ` is an integral curve of `V`, the zeros of the section are exactly the paths `ξ` for which
`γ + ξ` is again an integral curve
(`TauCeti.WeakDerivStep.boundedTrajectorySection_eq_zero_iff`). -/
def boundedTrajectorySection (V : F → F) (γ : ℝ → F) (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  trajectorySectionOfMemLp (fun _ ↦ V) γ hp
    (memLp_comp_add_toZeroAtInfty_sub_of_locallyLipschitz hp hV hγ hb) ξ

/-- The pointwise formula for the trajectory section of a locally Lipschitz field: almost
everywhere, `boundedTrajectorySection V γ hV hγ hb hp ξ s = ξ' s - (V (γ s + ξ s) - V (γ s))`. -/
theorem boundedTrajectorySection_apply_ae (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    boundedTrajectorySection V γ hV hγ hb hp ξ =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ weakFDeriv _ ξ s 1 - (V (γ s + toZeroAtInfty (F := F) hp ξ s) - V (γ s)) :=
  trajectorySectionOfMemLp_apply_ae hp _ ξ

/-- The trajectory section of a locally Lipschitz field vanishes at the reference path. -/
@[simp]
theorem boundedTrajectorySection_zero (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    boundedTrajectorySection V γ hV hγ hb hp 0 = 0 :=
  trajectorySectionOfMemLp_zero hp _

/-- For a field independent of time, the time-dependent trajectory section around a bounded path
is the trajectory section `TauCeti.WeakDerivStep.boundedTrajectorySection` of the locally
Lipschitz field. -/
@[simp]
theorem boundedTimeDependentTrajectorySection_const (hV : LocallyLipschitz V)
    (hV' : ∀ R, ∃ K, ∀ _ : ℝ, LipschitzOnWith K V (closedBall 0 R))
    (hVc : Continuous (Function.uncurry fun _ : ℝ ↦ V)) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    boundedTimeDependentTrajectorySection (fun _ ↦ V) γ hV' hVc hγ hb hp =
      boundedTrajectorySection V γ hV hγ hb hp := by
  ext1 ξ
  refine Lp.ext ?_
  filter_upwards [boundedTimeDependentTrajectorySection_apply_ae hV' hVc hγ hb hp ξ,
    boundedTrajectorySection_apply_ae hV hγ hb hp ξ] with s h₁ h₂
  rw [h₁, h₂]

/-- The trajectory section of a locally Lipschitz field, written as the time-dependent trajectory
section of the constant family, through which its properties are derived. -/
private theorem boundedTrajectorySection_eq_boundedTimeDependentTrajectorySection
    (hV : LocallyLipschitz V) (hγ : AEStronglyMeasurable γ volume)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    boundedTrajectorySection V γ hV hγ hb hp = boundedTimeDependentTrajectorySection (fun _ ↦ V) γ
      (exists_lipschitzOnWith_closedBall_of_locallyLipschitz hV)
      (hV.continuous.comp continuous_snd) hγ hb hp :=
  (boundedTimeDependentTrajectorySection_const _ _ _ hγ hb hp).symm

/-- **Locality of the trajectory section.** If a locally Lipschitz field `V` agrees on a set `s`
with a Lipschitz field `W`, then their trajectory sections agree at every Sobolev path `ξ` for which
`γ` and `γ + ξ` take their values in `s`. -/
theorem boundedTrajectorySection_eq_trajectorySection_of_eqOn (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    {W : F → F} (hW : LipschitzWith K W) {s : Set F} (hWV : EqOn W V s)
    {ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    (h₀ : ∀ t, γ t ∈ s) (h₁ : ∀ t, γ t + toZeroAtInfty (F := F) hp ξ t ∈ s) :
    boundedTrajectorySection V γ hV hγ hb hp ξ = trajectorySection W γ hW hγ hp ξ := by
  rw [boundedTrajectorySection_eq_boundedTimeDependentTrajectorySection,
    ← timeDependentTrajectorySection_const hW (hW.continuous.comp continuous_snd)]
  exact boundedTimeDependentTrajectorySection_eq_timeDependentTrajectorySection_of_eqOn _ _ hγ hb
    hp _ _ (fun _ ↦ hWV) h₀ h₁

/-- For a Lipschitz field, the trajectory section around a bounded path is
`TauCeti.WeakDerivStep.trajectorySection`. -/
theorem boundedTrajectorySection_eq_trajectorySection (hV : LipschitzWith K V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    boundedTrajectorySection V γ hV.locallyLipschitz hγ hb hp = trajectorySection V γ hV hγ hp :=
  funext fun _ ↦ boundedTrajectorySection_eq_trajectorySection_of_eqOn hV.locallyLipschitz hγ hb
    hp hV (eqOn_refl V univ) (fun _ ↦ mem_univ _) fun _ ↦ mem_univ _

/-- The trajectory section of a locally Lipschitz field around a bounded path is locally
Lipschitz: near each `ξ₀` it is the trajectory section of a globally Lipschitz field. -/
theorem locallyLipschitz_boundedTrajectorySection (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    LocallyLipschitz (boundedTrajectorySection V γ hV hγ hb hp) := by
  rw [boundedTrajectorySection_eq_boundedTimeDependentTrajectorySection]
  exact locallyLipschitz_boundedTimeDependentTrajectorySection _ _ hγ hb hp

/-- The trajectory section of a locally Lipschitz field around a bounded path is continuous. -/
@[fun_prop]
theorem continuous_boundedTrajectorySection (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) :
    Continuous (boundedTrajectorySection V γ hV hγ hb hp) :=
  (locallyLipschitz_boundedTrajectorySection hV hγ hb hp).continuous

/-- **Level sets of the trajectory section of a locally Lipschitz field are trajectories.** Let `γ`
be a reference path with bounded range and continuous derivative `γ'`, and let `c` be the class of
the residual `V γ - γ'` in `Lᵖ`. A Sobolev path `ξ` is mapped to `c` exactly when `γ + ξ`, with `ξ`
read through its continuous representative, is an integral curve of `V`. -/
theorem boundedTrajectorySection_eq_iff_isIntegralCurve (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    {γ' : ℝ → F} (hγ' : ∀ t, HasDerivAt γ (γ' t) t) (hγ'c : Continuous γ')
    {c : Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hc : c =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ V (γ s) - γ' s)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    boundedTrajectorySection V γ hV hγ hb hp ξ = c ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ)) fun _ ↦ V := by
  rw [boundedTrajectorySection_eq_boundedTimeDependentTrajectorySection]
  exact boundedTimeDependentTrajectorySection_eq_iff_isIntegralCurve _ _ hγ hb hp hγ' hγ'c hc ξ

/-- **Zeros of the trajectory section of a locally Lipschitz field are trajectories.** Let `γ` be
an integral curve of a locally Lipschitz field `V` with bounded range. A Sobolev path `ξ` is a zero
of the trajectory section exactly when `γ + ξ`, with `ξ` read through its continuous
representative, is again an integral curve of `V`. -/
theorem boundedTrajectorySection_eq_zero_iff (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    (hγV : IsIntegralCurve γ fun _ ↦ V)
    (ξ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    boundedTrajectorySection V γ hV hγ hb hp ξ = 0 ↔
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := F) hp ξ)) fun _ ↦ V :=
  boundedTrajectorySection_eq_iff_isIntegralCurve hV hγ hb hp (γ' := fun t ↦ V (γ t)) hγV
    (hV.continuous.comp hγV.continuous)
    (by filter_upwards [Lp.coeFn_zero F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))] with s hs
        rw [hs, Pi.zero_apply, sub_self]) ξ

/-- **The linearization of the trajectory section of a locally Lipschitz field.** Let `V` have a
continuous derivative `V'` on a proper space, and let `γ` have bounded range. Then at every
Sobolev path `ξ₀` the trajectory section is strictly differentiable, and its derivative is the
trajectory operator `ξ ↦ ξ' + A ξ` for the coefficient `A = -V' (γ + ξ₀)`. -/
theorem hasStrictFDerivAt_boundedTrajectorySection (hV : LocallyLipschitz V)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞)
    {V' : F → F →L[ℝ] F} (hV' : ∀ x, HasFDerivAt V (V' x) x) (hV'c : Continuous V')
    {ξ₀ : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun t ↦ -V' (γ t + toZeroAtInfty (F := F) hp ξ₀ t)) :
    HasStrictFDerivAt (boundedTrajectorySection V γ hV hγ hb hp) (trajectoryOperator AL) ξ₀ := by
  -- The derivative is uniformly continuous on the compact closed balls, uniformly in time since
  -- it does not depend on time.
  rw [boundedTrajectorySection_eq_boundedTimeDependentTrajectorySection]
  exact hasStrictFDerivAt_boundedTimeDependentTrajectorySection _ _ hγ hb hp (V' := fun _ ↦ V')
    (fun _ ↦ hV') (fun R ↦ ((uniformEquicontinuousOn_unique (ι := Unit) (F := fun _ ↦ V')).2
      ((isCompact_closedBall (0 : F) R).uniformContinuousOn_of_continuous
        hV'c.continuousOn)).comp fun _ : ℝ ↦ ()) hAL

/-- **The trajectory section of a locally Lipschitz `Cⁿ` field is `Cⁿ`.** On a proper space, let
`V` be a locally Lipschitz vector field which is `Cⁿ` for some `n ≤ ∞`, and let `γ` be a
continuous reference path with bounded range. Then the trajectory section is `Cⁿ`. -/
theorem contDiff_boundedTrajectorySection (hV : LocallyLipschitz V) (hγ : Continuous γ)
    (hb : Bornology.IsBounded (range γ)) (hp : p ≠ ∞) {n : ℕ∞} (hVn : ContDiff ℝ n V) :
    ContDiff ℝ n (boundedTrajectorySection V γ hV hγ.aestronglyMeasurable hb hp) := by
  -- Continuity holds for every locally Lipschitz field. For `m + 1 ≤ n`, the derivative of `V`,
  -- bundled as a family constant in time, is uniformly `Cᵐ` on the compact closed balls.
  refine contDiff_iff_forall_nat_le.2 fun m hm ↦ ?_
  rcases m with _ | m
  · exact contDiff_zero.2 (continuous_boundedTrajectorySection hV _ hb hp)
  have hVm : ContDiff ℝ (m + 1) V := hVn.of_le (by exact_mod_cast hm)
  rw [boundedTrajectorySection_eq_boundedTimeDependentTrajectorySection]
  exact contDiff_boundedTimeDependentTrajectorySection _ _ hγ hb hp
    (hasFDerivAt_constCLM_fderiv (hVm.of_le (by simp))) (uniformContDiffOn_constCLM_fderiv hVm)

end LocallyLipschitz

end TauCeti.WeakDerivStep
