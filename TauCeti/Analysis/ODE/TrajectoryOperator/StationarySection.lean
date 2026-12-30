/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.EnergyEstimate.Index
public import TauCeti.Analysis.Sobolev.GraphStep.LineSuperposition
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The trajectory section of a field stationary near `±∞`

Let `ψ` be a time-dependent vector field on a finite-dimensional space `F`, defined on an open set
`O ⊆ ℝ × F` which contains the line `ℝ × {0}` near `±∞`. Suppose that `O` and `ψ` do not depend on
the time `s` for `s ≤ a` and for `s ≥ b` (`TauCeti.IsStationaryAtEnds`), and that `ψ (a, 0) = 0`
and `ψ (b, 0) = 0`. The **trajectory section** of `ψ` is the map

`ξ ↦ ξ' - ψ (·, ξ)`

from the paths `ξ ∈ W^{1,p}(ℝ, F)` with graph in `O` to `Lᵖ(ℝ, F)`, `1 ≤ p < ∞`. If `ψ` is `C¹`, its
zeros are the integral curves of `ψ` among these Sobolev paths with graph in `O`. If `ψ` is `C^n`,
`n ≥ 1`, then so is the section, and its derivative at `ξ₀` is the trajectory operator
`η ↦ η' + A η` with coefficient `A s = -∂ᵥψ (s, ξ₀ s)`. This coefficient is continuous, with
limits `-∂ᵥψ (a, 0)` at `-∞` and `-∂ᵥψ (b, 0)` at `+∞`. If these limits are hyperbolic and `p = 2`,
the derivative is Fredholm, of index

`dim Eᵘ(∂ᵥψ (a, 0)) - dim Eᵘ(∂ᵥψ (b, 0))`,

with `Eᵘ` the unstable subspace.

The sections of `TauCeti.Analysis.ODE.TrajectoryOperator.TimeDependentSection` are defined for
fields on all of `ℝ × F`. Here `O` is an arbitrary open set stationary at the ends. This is the form
of the trajectory equation on a manifold, read in coordinates around a path.

## Main definitions

* `TauCeti.WeakDerivStep.lineTrajectorySection`: the section `ξ ↦ ξ' - ψ (·, ξ)`.

## Main results

* `TauCeti.WeakDerivStep.lineTrajectorySection_eq_zero_iff`: its zeros are integral curves.
* `TauCeti.WeakDerivStep.contDiffOn_lineTrajectorySection`: it is as regular as `ψ`.
* `TauCeti.WeakDerivStep.hasStrictFDerivAt_lineTrajectorySection`: its derivative is a trajectory
  operator.
* `TauCeti.WeakDerivStep.isFredholm_fderiv_lineTrajectorySection`,
  `TauCeti.WeakDerivStep.index_fderiv_lineTrajectorySection`: for hyperbolic ends its derivative is
  Fredholm, and the index is the difference of the unstable dimensions.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Chapter 2 and
  Appendix A.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

namespace WeakDerivStep

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

section Definition

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ψ : ℝ × F → F}

/-- The **trajectory section** `ξ ↦ ξ' - ψ (·, ξ)` of a time-dependent vector field `ψ`, from
`W^{1,p}(ℝ, F)` to `Lᵖ(ℝ, F)`. The path `ξ` enters `ψ` through its continuous representative, by the
superposition operator `TauCeti.WeakDerivStep.lineSuperposition`, so the field term is replaced by
`0` when `s ↦ ψ (s, ξ s)` is not represented by an element of `W^{1,p}(ℝ, F)`; then the value is
just `ξ'`. `TauCeti.WeakDerivStep.lineTrajectorySection_apply_ae` gives hypotheses on `ψ` which
exclude this. The field `ψ` only matters on the graph of `ξ`. -/
def lineTrajectorySection (hp : p ≠ ∞) (ψ : ℝ × F → F) (ξ : SobolevPath p F) : Lp F p μ₀ :=
  trajectoryOperator 0 ξ - prev _ (lineSuperposition hp ψ ξ)

/-- The trajectory section is the difference of the weak derivative, which is the trajectory
operator with coefficient `0`, and the superposition operator of the field. -/
theorem lineTrajectorySection_def (hp : p ≠ ∞) (ψ : ℝ × F → F) (ξ : SobolevPath p F) :
    lineTrajectorySection hp ψ ξ = trajectoryOperator 0 ξ - prev _ (lineSuperposition hp ψ ξ) :=
  (rfl)

end Definition

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {a b : ℝ} {O : Set (ℝ × F)} {ψ : ℝ × F → F}

/-! ### The coefficient of the linearized operator -/

/-- The space derivative of the field along a Sobolev path is continuous in time. -/
theorem continuous_fderiv_mk_toZeroAtInfty [CompleteSpace F] (hp : p ≠ ∞) (hO : IsOpen O)
    (hψ : ContDiffOn ℝ 1 ψ O) {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    Continuous fun s ↦ fderiv ℝ (fun v ↦ ψ (s, v)) (toZeroAtInfty hp ξ s) :=
  ((hψ.spatialFDeriv_of_isOpen (m := 0) hO (by simp)).continuousOn.comp_continuous
    (continuous_id.prodMk (toZeroAtInfty hp ξ).continuous) hξ).congr fun s ↦
      (fderiv_timeSlice ((hψ.differentiableOn one_ne_zero).differentiableAt
        (hO.mem_nhds (hξ s)))).symm

/-- Two times with the same truncation to `[a, b]` give the same space derivative. -/
private theorem fderiv_mk_eq_of_clamp_eq (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O)
    {s t : ℝ} (hst : max a (min b s) = max a (min b t)) {v : F} (hv : (s, v) ∈ O) :
    fderiv ℝ (fun w ↦ ψ (t, w)) v = fderiv ℝ (fun w ↦ ψ (s, w)) v := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(Continuous.prodMk_right s).continuousAt.preimage_mem_nhds
    (hO.mem_nhds hv)] with w hw using (h.apply_mk_of_clamp_eq hst hw).symm

/-- If the truncation of the time `s` to `[a, b]` is eventually `c`, the space derivative of the
field along a Sobolev path tends to the space derivative at `(c, 0)`. -/
private theorem tendsto_fderiv_mk_toZeroAtInfty [CompleteSpace F] (hp : p ≠ ∞)
    (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O) (hψ : ContDiffOn ℝ 1 ψ O)
    {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) {l : Filter ℝ}
    (hl : l ≤ cocompact ℝ) {c : ℝ} (hc : (c, (0 : F)) ∈ O)
    (hlc : ∀ᶠ s in l, max a (min b s) = max a (min b c)) :
    Tendsto (fun s ↦ fderiv ℝ (fun v ↦ ψ (s, v)) (toZeroAtInfty hp ξ s)) l
      (𝓝 (fderiv ℝ (fun v ↦ ψ (c, v)) 0)) := by
  have h₀ : Tendsto (toZeroAtInfty hp ξ) l (𝓝 0) := (toZeroAtInfty hp ξ).zero_at_infty'.mono_left hl
  have hd {z : ℝ × F} (hz : z ∈ O) : DifferentiableAt ℝ ψ z :=
    (hψ.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hz)
  rw [fderiv_timeSlice (hd hc)]
  refine (((hψ.spatialFDeriv_of_isOpen (m := 0) hO (by simp)).continuousOn.continuousAt
    (hO.mem_nhds hc)).tendsto.comp (tendsto_const_nhds.prodMk_nhds h₀)).congr' ?_
  filter_upwards [hlc, h₀.eventually ((Continuous.prodMk_right c).continuousAt.preimage_mem_nhds
    (hO.mem_nhds hc))] with s hs hs₀
  exact (fderiv_timeSlice (hd hs₀)).symm.trans (fderiv_mk_eq_of_clamp_eq h hO hs (hξ s))

/-- Near `-∞` the space derivative of the field along a Sobolev path tends to the space derivative
at the origin of the left end. -/
theorem tendsto_fderiv_mk_toZeroAtInfty_atBot [CompleteSpace F] (hp : p ≠ ∞)
    (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O) (hψ : ContDiffOn ℝ 1 ψ O)
    {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    Tendsto (fun s ↦ fderiv ℝ (fun v ↦ ψ (s, v)) (toZeroAtInfty hp ξ s)) atBot
      (𝓝 (fderiv ℝ (fun v ↦ ψ (a, v)) 0)) := by
  refine tendsto_fderiv_mk_toZeroAtInfty hp h hO hψ hξ atBot_le_cocompact h.left_mem ?_
  filter_upwards [eventually_le_atBot a] with s hs
  rw [min_eq_right (hs.trans h.le), max_eq_left hs, min_eq_right h.le, max_self]

/-- Near `+∞` the space derivative of the field along a Sobolev path tends to the space derivative
at the origin of the right end. -/
theorem tendsto_fderiv_mk_toZeroAtInfty_atTop [CompleteSpace F] (hp : p ≠ ∞)
    (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O) (hψ : ContDiffOn ℝ 1 ψ O)
    {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    Tendsto (fun s ↦ fderiv ℝ (fun v ↦ ψ (s, v)) (toZeroAtInfty hp ξ s)) atTop
      (𝓝 (fderiv ℝ (fun v ↦ ψ (b, v)) 0)) := by
  refine tendsto_fderiv_mk_toZeroAtInfty hp h hO hψ hξ atTop_le_cocompact h.right_mem ?_
  filter_upwards [eventually_ge_atTop b] with s hs
  rw [min_eq_left hs, min_self]

/-- The coefficient of the linearized trajectory section is essentially bounded, so it is
represented by a class in `L∞`. -/
theorem exists_ae_eq_neg_fderiv_mk_toZeroAtInfty [CompleteSpace F] (hp : p ≠ ∞)
    (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O) (hψ : ContDiffOn ℝ 1 ψ O)
    {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    ∃ AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
      AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
        -fderiv ℝ (fun v ↦ ψ (s, v)) (toZeroAtInfty hp ξ s) :=
  ⟨_, ((continuous_fderiv_mk_toZeroAtInfty hp hO hψ hξ).neg.memLp_top_of_tendsto
    (tendsto_fderiv_mk_toZeroAtInfty_atBot hp h hO hψ hξ).neg
    (tendsto_fderiv_mk_toZeroAtInfty_atTop hp h hO hψ hξ).neg _).coeFn_toLp⟩

/-! ### The section, its zeros and its derivative -/

section

variable [ProperSpace F] (hp : p ≠ ∞) (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O)
include h hO

/-- The pointwise formula for the trajectory section: almost everywhere, its value at `ξ` is
`ξ' s - ψ (s, ξ s)`. -/
theorem lineTrajectorySection_apply_ae (hψ : ContDiffOn ℝ 1 ψ O) (ha : ψ (a, 0) = 0)
    (hb : ψ (b, 0) = 0) {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    lineTrajectorySection hp ψ ξ =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      weakFDeriv _ ξ s 1 - ψ (s, toZeroAtInfty hp ξ s) := by
  filter_upwards [Lp.coeFn_sub (trajectoryOperator 0 ξ) (prev _ (lineSuperposition hp ψ ξ)),
    trajectoryOperator_apply_ae (p := p) 0 ξ,
    Lp.coeFn_zero (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
    ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty hp (lineSuperposition hp ψ ξ))] with s h₁ h₂ h₃ h₄
  rw [lineTrajectorySection_def, h₁, Pi.sub_apply, h₂, h₃, h₄,
    toZeroAtInfty_lineSuperposition_apply hp h hO hψ ha hb hξ]
  simp

/-- **The zeros of the trajectory section are the integral curves of the field**, among the Sobolev
paths with graph in the domain of the field. -/
theorem lineTrajectorySection_eq_zero_iff (hψ : ContDiffOn ℝ 1 ψ O) (ha : ψ (a, 0) = 0)
    (hb : ψ (b, 0) = 0) {ξ : SobolevPath p F} (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O) :
    lineTrajectorySection hp ψ ξ = 0 ↔
      IsIntegralCurve (toZeroAtInfty hp ξ) fun s v ↦ ψ (s, v) := by
  have hc : Continuous fun s ↦ ψ (s, toZeroAtInfty hp ξ s) :=
    hψ.continuousOn.comp_continuous (by fun_prop) hξ
  refine Iff.trans ?_ (forall_hasDerivAt_toZeroAtInfty_iff hp ξ hc).symm
  have hae := lineTrajectorySection_apply_ae hp h hO hψ ha hb hξ
  rw [EventuallyEq, Measure.ae_restrict_coe_opens_top] at hae
  rw [Lp.eq_zero_iff_ae_eq_zero, EventuallyEq, Measure.ae_restrict_coe_opens_top]
  constructor <;> intro h₀ <;> filter_upwards [hae, h₀] with s h₁ h₂
  · rwa [h₁, Pi.zero_apply, sub_eq_zero] at h₂
  · rw [h₁, h₂, sub_self, Pi.zero_apply]

/-- **The trajectory section is as regular as the field**: if `ψ` is `C^n` on `O`, `n ≥ 1`, then the
section is `C^n` on the open set of Sobolev paths with graph in `O`. -/
theorem contDiffOn_lineTrajectorySection {n : ℕ∞} (hn : 1 ≤ n) (hψ : ContDiffOn ℝ n ψ O)
    (ha : ψ (a, 0) = 0) (hb : ψ (b, 0) = 0) :
    ContDiffOn ℝ n (lineTrajectorySection (p := p) hp ψ)
      {ξ | ∀ s, (s, toZeroAtInfty hp ξ s) ∈ O} :=
  (trajectoryOperator (p := p) (0 : Lp (F →L[ℝ] F) ∞ μ₀)).contDiff.contDiffOn.sub
    (contDiffOn_prev_lineSuperposition hp h hO hn hψ ha hb)

/-- **The derivative of the trajectory section is a trajectory operator.** At a Sobolev path `ξ₀`
with graph in `O`, the section of a `C¹` field `ψ` is strictly differentiable, with derivative
`η ↦ η' + A η` for the coefficient `A s = -∂ᵥψ (s, ξ₀ s)`. -/
theorem hasStrictFDerivAt_lineTrajectorySection (hψ : ContDiffOn ℝ 1 ψ O) (ha : ψ (a, 0) = 0)
    (hb : ψ (b, 0) = 0) {ξ₀ : SobolevPath p F} (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O)
    {AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      -fderiv ℝ (fun v ↦ ψ (s, v)) (toZeroAtInfty hp ξ₀ s)) :
    HasStrictFDerivAt (lineTrajectorySection hp ψ) (trajectoryOperator AL) ξ₀ := by
  have hd : HasFDerivAt (lineTrajectorySection hp ψ)
      (trajectoryOperator 0 - (trajectoryOperator 0 - trajectoryOperator AL)) ξ₀ := by
    refine (trajectoryOperator (p := p) (0 : Lp (F →L[ℝ] F) ∞ μ₀)).hasFDerivAt.sub
      (hasFDerivAt_prev_lineSuperposition hp h hO hψ ha hb hξ₀ fun η ↦ ?_)
    rw [_root_.sub_apply]
    filter_upwards [Lp.coeFn_sub (trajectoryOperator 0 η) (trajectoryOperator AL η),
      trajectoryOperator_apply_ae (p := p) 0 η, trajectoryOperator_apply_ae AL η, hAL,
      Lp.coeFn_zero (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
      ae_restrict_of_ae (prev_ae_eq_toZeroAtInfty hp η)] with s h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄, h₅, h₆, fderiv_slice_right
      ((hψ.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds (hξ₀ s)))]
    simp
  rw [sub_sub_cancel] at hd
  exact ((contDiffOn_lineTrajectorySection hp h hO le_rfl hψ ha hb).contDiffAt
    ((isOpen_setOf_forall_mk_mem hp h hO).mem_nhds hξ₀)).hasStrictFDerivAt hd one_ne_zero

end

/-! ### Hyperbolic ends -/

section Fredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a b : ℝ} {O : Set (ℝ × E)} {ψ : ℝ × E → E}

/-- **The linearized trajectory section is Fredholm when the ends are hyperbolic.** Let `ψ` be a
`C¹` field on `O`, stationary at the ends and vanishing at the origin there, on a finite-dimensional
inner product space, and let its space derivatives at the origins of the two ends be hyperbolic,
that is, have Lyapunov forms. Then at every path `ξ₀ ∈ W^{1,2}(ℝ, E)` with graph in `O` the
derivative of the trajectory section is a Fredholm operator from `W^{1,2}(ℝ, E)` to `L²(ℝ, E)`. -/
theorem isFredholm_fderiv_lineTrajectorySection (hp : (2 : ℝ≥0∞) ≠ ∞)
    (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O) (hψ : ContDiffOn ℝ 1 ψ O)
    (ha : ψ (a, 0) = 0) (hb : ψ (b, 0) = 0)
    (hminus : (fderiv ℝ (fun v ↦ ψ (a, v)) 0).HasLyapunovForm)
    (hplus : (fderiv ℝ (fun v ↦ ψ (b, v)) 0).HasLyapunovForm) {ξ₀ : SobolevPath 2 E}
    (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O) :
    (fderiv ℝ (lineTrajectorySection hp ψ) ξ₀).IsFredholm := by
  obtain ⟨AL, hAL⟩ := exists_ae_eq_neg_fderiv_mk_toZeroAtInfty hp h hO hψ hξ₀
  rw [(hasStrictFDerivAt_lineTrajectorySection hp h hO hψ ha hb hξ₀ hAL).hasFDerivAt.fderiv]
  exact isFredholm_trajectoryOperator_of_hasLyapunovForm
    (continuous_fderiv_mk_toZeroAtInfty hp hO hψ hξ₀).neg hminus.neg hplus.neg
    (tendsto_fderiv_mk_toZeroAtInfty_atBot hp h hO hψ hξ₀).neg
    (tendsto_fderiv_mk_toZeroAtInfty_atTop hp h hO hψ hξ₀).neg AL hAL

/-- **The index of the linearized trajectory section** with hyperbolic ends is the dimension of the
unstable subspace of the space derivative of the field at the left end minus that at the right
end. In particular it does not depend on the path. -/
theorem index_fderiv_lineTrajectorySection (hp : (2 : ℝ≥0∞) ≠ ∞)
    (h : IsStationaryAtEnds a b O ψ) (hO : IsOpen O) (hψ : ContDiffOn ℝ 1 ψ O)
    (ha : ψ (a, 0) = 0) (hb : ψ (b, 0) = 0)
    (hminus : (fderiv ℝ (fun v ↦ ψ (a, v)) 0).HasLyapunovForm)
    (hplus : (fderiv ℝ (fun v ↦ ψ (b, v)) 0).HasLyapunovForm) {ξ₀ : SobolevPath 2 E}
    (hξ₀ : ∀ s, (s, toZeroAtInfty hp ξ₀ s) ∈ O) :
    (fderiv ℝ (lineTrajectorySection hp ψ) ξ₀).index =
      (Module.finrank ℝ (fderiv ℝ (fun v ↦ ψ (a, v)) 0).unstableSubspace : ℤ) -
        Module.finrank ℝ (fderiv ℝ (fun v ↦ ψ (b, v)) 0).unstableSubspace := by
  obtain ⟨AL, hAL⟩ := exists_ae_eq_neg_fderiv_mk_toZeroAtInfty hp h hO hψ hξ₀
  rw [(hasStrictFDerivAt_lineTrajectorySection hp h hO hψ ha hb hξ₀ hAL).hasFDerivAt.fderiv,
    index_trajectoryOperator_eq_finrank_stableSubspace_sub_finrank
      (continuous_fderiv_mk_toZeroAtInfty hp hO hψ hξ₀).neg hminus.neg hplus.neg
      (tendsto_fderiv_mk_toZeroAtInfty_atBot hp h hO hψ hξ₀).neg
      (tendsto_fderiv_mk_toZeroAtInfty_atTop hp h hO hψ hξ₀).neg AL hAL,
    ContinuousLinearMap.stableSubspace_neg, ContinuousLinearMap.stableSubspace_neg]

end Fredholm

end WeakDerivStep

end TauCeti
