/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.RandomField.CanonicalDist
public import TauCeti.Probability.RandomField.CenteredLp
public import TauCeti.Probability.RandomField.Stationary
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Mean-square continuity of random fields

A real random field `Z : T → Ω → ℝ` on a topological space `T` is *mean-square continuous* when
`E (Z t − Z s)² → 0` as `t → s`, for every `s`. This is the regularity under which the
covariance of a stationary field on `ℝ^d` is continuous, so that Bochner's theorem gives its
spectral measure. Mean-square continuity says nothing about the paths: `Z t = 1{t ≥ U}` with `U`
uniform on `[0, 1]` is mean-square continuous on `[0, 1]`, while every path jumps at `U`.

For a second-order field under a probability measure, mean-square continuity is read off the
mean `m t = E Z t` and the covariance kernel `C(s, t) = cov(Z s, Z t)` through
`E (Z t − Z s)² = C(t, t) + C(s, s) − 2 C(t, s) + (m t − m s)²`: the field is mean-square
continuous if and only if `C` is continuous at every diagonal point `(s, s)` and `m` is
continuous. Continuity of `C` on the diagonal then propagates to joint continuity everywhere.
The mean condition cannot be dropped: the deterministic field `Z t = 1{t ≥ 0}` has covariance
`0` and is not mean-square continuous at `0`.

For a second-order stationary field on an additive group, `E (Z x − Z y)² = 2 (C(0) − C(x − y))`
for the stationary covariance `C`, so the field is mean-square continuous exactly when `C` is
continuous at `0`; and then `C`, being positive definite, is continuous everywhere.

## Main definitions

* `TauCeti.IsMeanSquareContinuous Z P`: `E (Z t − Z s)² → 0` as `t → s`, for every `s`.

## Main results

* `TauCeti.isMeanSquareContinuous_iff_tendsto_canonicalDist`: mean-square continuity is the
  convergence `d(t, s) → 0` of the canonical distance as `t → s`.
* `TauCeti.IsSecondOrderField.isMeanSquareContinuous_iff_continuous_toLp`: a second-order field
  is mean-square continuous if and only if `t ↦ Z t` is continuous into `L²(P)`.
* `TauCeti.IsSecondOrderField.ae_intervalIntegrable`: for each bounded interval, almost every
  sample function of a mean-square continuous second-order process on `ℝ` with a jointly almost
  everywhere strongly measurable `(t, ω) ↦ Z t ω` is integrable on that interval.
* `TauCeti.IsSecondOrderField.continuous_centeredLp`: the centred field of a mean-square continuous
  second-order field over a finite measure is continuous into `L²(P; ℂ)`.
* `TauCeti.IsSecondOrderStationary.continuousAt_centeredLp_zero_iff`: the centred field of a
  second-order stationary field is continuous at `0` in `L²(P; ℂ)` exactly when the field is
  mean-square continuous.
* `TauCeti.IsMeanSquareContinuous.continuous_integral` and
  `TauCeti.IsMeanSquareContinuous.continuous_covariance`: the mean and the covariance kernel of a
  mean-square continuous second-order field are continuous, the kernel jointly on `T × T`.
* `TauCeti.IsSecondOrderField.isMeanSquareContinuous_iff`: a second-order field is mean-square
  continuous if and only if its covariance kernel is continuous at every diagonal point and its
  mean is continuous.
* `TauCeti.IsSecondOrderStationary.isMeanSquareContinuous_iff_continuousAt`: a second-order
  stationary field is mean-square continuous if and only if its stationary covariance is
  continuous at `0`.
* `TauCeti.IsSecondOrderStationary.isMeanSquareContinuous_iff`: the stationary case in full, with
  the mean square `E (Z x − Z y)² = 2 (C(0) − C(x − y))` of the increments, the criterion, and the
  continuity of `C` everywhere once it is continuous at `0`.
* `TauCeti.IsMeanSquareContinuous.continuous_covariance_of_const_mean`: for a constant-mean
  second-order field, mean-square continuity implies joint continuity of the covariance kernel
  on `T × T` over any measure.
* `TauCeti.IsMeanSquareContinuous.continuous_stationaryCov`: the stationary covariance of a
  mean-square continuous second-order stationary field is continuous, over any measure.

## References

* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Definition 1.7 and
  Proposition 1.3, p. 16.
* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, §2.4,
  pp. 20–21.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T] {Z : T → Ω → ℝ}
  {P : Measure Ω}

/-- A real random field `Z` on a topological space is **mean-square continuous** under `P` when
`E (Z t − Z s)² → 0` as `t → s`, for every `s`. The expectation is a Bochner integral, so the
definition is meant for second-order fields, for which every `(Z t − Z s)²` is integrable. -/
def IsMeanSquareContinuous (Z : T → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ s, Tendsto (fun t ↦ ∫ ω, (Z t ω - Z s ω) ^ 2 ∂P) (𝓝 s) (𝓝 0)

/-- Unfolds `TauCeti.IsMeanSquareContinuous`. -/
theorem isMeanSquareContinuous_def :
    IsMeanSquareContinuous Z P ↔
      ∀ s, Tendsto (fun t ↦ ∫ ω, (Z t ω - Z s ω) ^ 2 ∂P) (𝓝 s) (𝓝 0) :=
  Iff.rfl

/-- A field is mean-square continuous exactly when its canonical distance `d(t, s)` tends to `0`
as `t → s`, for every `s`. -/
theorem isMeanSquareContinuous_iff_tendsto_canonicalDist :
    IsMeanSquareContinuous Z P ↔ ∀ s, Tendsto (fun t ↦ canonicalDist Z P t s) (𝓝 s) (𝓝 0) := by
  simp_rw [isMeanSquareContinuous_def, ← canonicalDist_sq]
  refine forall_congr' fun s ↦ ⟨fun h ↦ ?_, fun h ↦ by simpa using h.pow 2⟩
  simpa [Real.sqrt_sq (canonicalDist_nonneg _ _ _ _)] using h.sqrt

/-- A second-order field is mean-square continuous exactly when `t ↦ Z t` is continuous as a map
into `L²(P)`. -/
theorem IsSecondOrderField.isMeanSquareContinuous_iff_continuous_toLp
    (hZ : IsSecondOrderField Z P) :
    IsMeanSquareContinuous Z P ↔ Continuous fun t ↦ (hZ.memLp t).toLp (Z t) := by
  rw [isMeanSquareContinuous_iff_tendsto_canonicalDist, continuous_iff_continuousAt]
  refine forall_congr' fun s ↦ ?_
  simp_rw [hZ.canonicalDist_eq_dist]
  exact tendsto_iff_dist_tendsto_zero.symm

/-- Let `Z` be a mean-square continuous second-order process on `ℝ` for which `(t, ω) ↦ Z t ω` is
almost everywhere strongly measurable on the product space. For each bounded interval, almost every
sample function is integrable on that interval. -/
theorem IsSecondOrderField.ae_intervalIntegrable [SFinite P] {Z : ℝ → Ω → ℝ}
    (hZ : IsSecondOrderField Z P) (hc : IsMeanSquareContinuous Z P)
    (hm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P)) (a b : ℝ) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun t ↦ Z t ω) volume a b := by
  have hi := intervalIntegrable_iff.1
    ((hZ.isMeanSquareContinuous_iff_continuous_toLp.1 hc).intervalIntegrable (μ := volume) a b)
  simp only [intervalIntegrable_iff]
  exact hi.ae_integrable_of_ae_eq_Lp
    (hm.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
    (ae_of_all _ fun t ↦ (hZ.memLp t).coeFn_toLp)

/-- Over a finite measure, the mean `t ↦ E Z t` of a mean-square continuous second-order field is
continuous. -/
theorem IsMeanSquareContinuous.continuous_integral [IsFiniteMeasure P]
    (h : IsMeanSquareContinuous Z P) (hZ : IsSecondOrderField Z P) :
    Continuous fun t ↦ P[Z t] := by
  -- The mean is the `L²(P)` inner product with the constant `1`.
  have hmean (t : T) :
      P[Z t] = inner ℝ (Lp.const 2 P (1 : ℝ)) ((hZ.memLp t).toLp (Z t)) := by
    rw [L2.inner_const_one]
    exact integral_congr_ae (hZ.memLp t).coeFn_toLp.symm
  simp_rw [hmean]
  exact continuous_const.inner (hZ.isMeanSquareContinuous_iff_continuous_toLp.1 h)

/-- Over a finite measure, the centred field `t ↦ Z t - E Z t` of a mean-square continuous
second-order field is continuous into `L²(P; ℂ)`. Here `E Z t` is the integral `∫ Z t dP`, so
`Z t - E Z t` has mean zero when `P` is a probability measure, but not in general for other finite
measures. -/
theorem IsSecondOrderField.continuous_centeredLp [IsFiniteMeasure P]
    (hZ : IsSecondOrderField Z P) (hc : IsMeanSquareContinuous Z P) :
    Continuous hZ.centeredLp := by
  have h (t : T) : hZ.centeredLp t =
      Lp.ofRealLI ℂ 2 P ((hZ.memLp t).toLp (Z t) - Lp.const 2 P P[Z t]) := by
    refine Lp.ext ?_
    filter_upwards [hZ.coeFn_centeredLp t, (hZ.memLp t).coeFn_toLp,
      Lp.coeFn_ofRealLI (𝕜 := ℂ) ((hZ.memLp t).toLp (Z t) - Lp.const 2 P P[Z t]),
      Lp.coeFn_sub_const ((hZ.memLp t).toLp (Z t)) P[Z t]] with ω h₁ h₂ h₃ h₄
    rw [h₁, h₃, h₄, h₂, RCLike.ofReal_eq_complex_ofReal]
  rw [funext h]
  exact (Lp.ofRealLI ℂ 2 P).continuous.comp <|
    (hZ.isMeanSquareContinuous_iff_continuous_toLp.1 hc).sub <|
      (Lp.constL 2 P ℝ).continuous.comp (hc.continuous_integral hZ)

namespace IsMeanSquareContinuous

variable [IsProbabilityMeasure P]

/-- The covariance kernel `(s, t) ↦ cov(Z s, Z t)` of a mean-square continuous second-order
field is jointly continuous on `T × T`. -/
theorem continuous_covariance (h : IsMeanSquareContinuous Z P) (hZ : IsSecondOrderField Z P) :
    Continuous fun p : T × T ↦ cov[Z p.1, Z p.2; P] := by
  set F : T → Lp ℝ 2 P := fun t ↦ (hZ.memLp t).toLp (Z t)
  have hF : Continuous F := hZ.isMeanSquareContinuous_iff_continuous_toLp.1 h
  have hm := h.continuous_integral hZ
  -- `cov(Z s, Z t) = E (Z s Z t) − E Z s E Z t`, and `E (Z s Z t)` is the `L²(P)` inner product.
  have hcov (p : T × T) :
      cov[Z p.1, Z p.2; P] = inner ℝ (F p.1) (F p.2) - P[Z p.1] * P[Z p.2] := by
    rw [covariance_eq_sub (hZ.memLp _) (hZ.memLp _), L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hZ.memLp p.1).coeFn_toLp, (hZ.memLp p.2).coeFn_toLp] with ω h₁ h₂
    simp [F, h₁, h₂, mul_comm]
  simp_rw [hcov]
  exact ((hF.comp continuous_fst).inner (hF.comp continuous_snd)).sub
    ((hm.comp continuous_fst).mul (hm.comp continuous_snd))

end IsMeanSquareContinuous

/-- **Mean-square continuity through the covariance.** Under a probability measure, a
second-order field is mean-square continuous if and only if its covariance kernel
`(s, t) ↦ cov(Z s, Z t)` is continuous at every diagonal point `(s, s)` and its mean
`t ↦ E Z t` is continuous. -/
theorem IsSecondOrderField.isMeanSquareContinuous_iff [IsProbabilityMeasure P]
    (hZ : IsSecondOrderField Z P) :
    IsMeanSquareContinuous Z P ↔
      (∀ s, ContinuousAt (fun p : T × T ↦ cov[Z p.1, Z p.2; P]) (s, s)) ∧
        Continuous fun t ↦ P[Z t] := by
  refine ⟨fun h ↦ ⟨fun _ ↦ (h.continuous_covariance hZ).continuousAt, h.continuous_integral hZ⟩,
    fun ⟨hC, hm⟩ s ↦ ?_⟩
  simp_rw [← canonicalDist_sq, hZ.canonicalDist_sq_eq_covariance_add]
  have hdiag : Tendsto (fun t ↦ cov[Z t, Z t; P]) (𝓝 s) (𝓝 cov[Z s, Z s; P]) :=
    (hC s).tendsto.comp <| (continuous_id.prodMk continuous_id).tendsto s
  have hoff : Tendsto (fun t ↦ cov[Z t, Z s; P]) (𝓝 s) (𝓝 cov[Z s, Z s; P]) :=
    (hC s).tendsto.comp <| (continuous_id.prodMk continuous_const).tendsto s
  convert ((hdiag.add tendsto_const_nhds).sub (hoff.const_mul 2)).add
    (((hm.tendsto s).sub tendsto_const_nhds).pow 2) using 2
  ring

/-! ### Stationary fields -/

section Stationary

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [SeparatelyContinuousAdd G]

/-- Over a finite measure, a second-order stationary field on an additive group with separately
continuous addition is mean-square continuous if and only if its stationary covariance is
continuous at `0`. -/
theorem IsSecondOrderStationary.isMeanSquareContinuous_iff_continuousAt [IsFiniteMeasure P]
    {Z : G → Ω → ℝ} (hZ : IsSecondOrderStationary Z P) :
    IsMeanSquareContinuous Z P ↔ ContinuousAt (stationaryCov Z P) 0 := by
  simp_rw [isMeanSquareContinuous_def, hZ.integral_sq_sub]
  refine ⟨fun h ↦ ?_, fun h s ↦ ?_⟩
  · -- `C h = C 0 - (2 (C 0 - C h)) / 2`, and `2 (C 0 - C h) → 0` as `h → 0`.
    have h0 := ((h 0).div_const 2).const_sub (stationaryCov Z P 0)
    simp only [sub_zero, zero_div] at h0
    exact h0.congr fun t ↦ by ring
  · have hlag : Tendsto (fun t ↦ t - s) (𝓝 s) (𝓝 0) := by
      simpa only [sub_eq_add_neg, add_neg_cancel] using (continuous_add_const (-s)).tendsto s
    simpa using ((h.tendsto.comp hlag).const_sub (stationaryCov Z P 0)).const_mul 2

/-- Over a finite measure, the centred field `IsSecondOrderField.centeredLp` of a second-order
stationary field is continuous at `0` in `L²(P; ℂ)` if and only if the field is mean-square
continuous. -/
theorem IsSecondOrderStationary.continuousAt_centeredLp_zero_iff [IsFiniteMeasure P]
    {Z : G → Ω → ℝ} (hZ : IsSecondOrderStationary Z P) :
    ContinuousAt hZ.isSecondOrderField.centeredLp 0 ↔ IsMeanSquareContinuous Z P := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hZ.isSecondOrderField.continuous_centeredLp h).continuousAt⟩
  -- The stationary covariance is the real part of `⟪X x, X 0⟫`, for the centred field `X`.
  rw [hZ.isMeanSquareContinuous_iff_continuousAt]
  set X := hZ.isSecondOrderField.centeredLp
  have hC : stationaryCov Z P = fun x ↦ (inner ℂ (X x) (X 0)).re := funext fun x ↦ by
    rw [IsSecondOrderField.inner_centeredLp, Complex.ofReal_re, stationaryCov_def]
  rw [hC]
  exact Complex.continuous_re.continuousAt.comp (h.inner (𝕜 := ℂ) continuousAt_const)

/-- **Mean-square continuity of a stationary field.** Over a finite measure, a second-order
stationary field `Z` on an additive group with separately continuous addition has
`E (Z x − Z y)² = 2 (C(0) − C(x − y))` for its stationary covariance `C`; so it is mean-square
continuous if and only if `C` is continuous at `0`, and then `C` is continuous everywhere.
Stein, §2.4, pp. 20–21. -/
theorem IsSecondOrderStationary.isMeanSquareContinuous_iff [IsFiniteMeasure P]
    {Z : G → Ω → ℝ} (hZ : IsSecondOrderStationary Z P) :
    (∀ x y, ∫ ω, (Z x ω - Z y ω) ^ 2 ∂P =
      2 * (stationaryCov Z P 0 - stationaryCov Z P (x - y))) ∧
    (IsMeanSquareContinuous Z P ↔ ContinuousAt (stationaryCov Z P) 0) ∧
    (ContinuousAt (stationaryCov Z P) 0 → Continuous (stationaryCov Z P)) :=
  ⟨hZ.integral_sq_sub, hZ.isMeanSquareContinuous_iff_continuousAt,
    continuous_of_isPositiveDefiniteSub hZ.isPositiveDefiniteSub_stationaryCov⟩

end Stationary

/-- The covariance kernel of a mean-square continuous second-order field of constant mean
is jointly continuous on `T × T` over any measure. -/
theorem IsMeanSquareContinuous.continuous_covariance_of_const_mean
    (h : IsMeanSquareContinuous Z P) (hZ : IsSecondOrderField Z P) {c : ℝ}
    (hmean : ∀ t, P[Z t] = c) : Continuous fun p : T × T ↦ cov[Z p.1, Z p.2; P] := by
  have hc := hZ.isMeanSquareContinuous_iff_continuous_toLp.1 h
  by_cases hP : IsFiniteMeasure P
  · let m : Lp ℝ 2 P := (memLp_const c).toLp _
    have hcov (t s : T) : cov[Z t, Z s; P] =
        inner ℝ ((hZ.memLp t).toLp _ - m) ((hZ.memLp s).toLp _ - m) := by
      rw [← inner_toLp_sub_integral (hZ.memLp t) (hZ.memLp s), hmean t, hmean s,
        MemLp.toLp_sub, MemLp.toLp_sub]
    simp_rw [hcov]
    exact ((hc.comp continuous_fst).sub continuous_const).inner
      ((hc.comp continuous_snd).sub continuous_const)
  by_cases hm : c = 0
  · simp_rw [← MemLp.inner_toLp_eq_covariance_of_integral_eq_zero (hZ.memLp _)
      (hZ.memLp _) ((hmean _).trans hm) ((hmean _).trans hm)]
    exact (hc.comp continuous_fst).inner (hc.comp continuous_snd)
  · have hne (t : T) : P[Z t] ≠ 0 := (hmean t).trans_ne hm
    simp_rw [covariance_eq_zero_of_not_isFiniteMeasure hP (hne _) (hne _)]
    exact continuous_const

/-- The stationary covariance `C(h) = cov(Z h, Z 0)` of a mean-square continuous second-order
stationary field is continuous. The measure is arbitrary, and the topology on the index group
need not be compatible with the group structure. -/
theorem IsMeanSquareContinuous.continuous_stationaryCov {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] {Z : G → Ω → ℝ} (h : IsMeanSquareContinuous Z P)
    (hZ : IsSecondOrderStationary Z P) : Continuous (stationaryCov Z P) := by
  rw [funext (stationaryCov_def (Z := Z) (P := P))]
  exact (h.continuous_covariance_of_const_mean hZ.isSecondOrderField
    (fun t ↦ hZ.integral_eq t 0)).comp (continuous_id.prodMk (continuous_const (y := 0)))

end TauCeti
