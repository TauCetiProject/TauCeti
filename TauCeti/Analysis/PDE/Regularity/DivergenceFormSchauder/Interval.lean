/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Regularity.Interval
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# The divergence-form Schauder estimate on an interval

On a bounded interval `(x₀, x₁)` of length `L = x₁ - x₀` consider the one-dimensional
divergence-form equation

`-(a u')' = f + F'`

with a coefficient `λ ≤ a ≤ Λ`, `λ > 0`, and a field `F` that are `α`-Hölder on `[x₀, x₁]`,
with constants `K_a` and `K_F`, and a datum `f ∈ L^q(x₀, x₁)`, `1 ≤ q ≤ ∞`. A solution is
`u ∈ W^{1,p}(x₀, x₁)` with `∫ a u' φ' = ∫ f φ - ∫ F φ'` for every test function `φ`. This file
proves the `C^{1,β}` estimate up to the boundary for every `β ≤ min α (1 - 1 / q)`
(`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv`): the continuous
representative `ū` of `u` is `C¹` on `[x₀, x₁]`, and with `Q = |ū x₀| + |ū x₁| +
L^{2-1/q} ‖f‖_q + L^{1+α} K_F`,

`L^{1+β} [ū']_{β; [x₀, x₁]} + L sup_{[x₀, x₁]} |ū'| ≤ C Q`,

with `C` depending only on `λ`, `Λ` and a bound `M` for `L^α K_a`, not on the interval, the
exponents, the data or the solution. Every term scales like `u` under `u ↦ u(x₀ + L ·)`; the
field `F` enters through its Hölder constant only, since `F` and `F - F x₀` define the same
equation.

This is the one-dimensional case of the divergence-form Schauder estimate, where the datum may lie
in `L^q` for every `q > n = 1`, with the exponent `min α (1 - 1 / q)`. The estimates of
`TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled` are interior estimates on balls,
in every dimension `d`, for data in `L^q` with `q > d`. On balls of the Euclidean line,
`TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Line.Basic` derives the scaled interior
estimate with a bound for `|u|` from the one here for every `q ≥ 1`. This file gives
the version up to the boundary of a real interval, with the endpoint values `|ū x₀| + |ū x₁|` in
place of a norm of `u`.

## The argument

The equation integrates once
(`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_deriv_eq`): `ū` agrees on
`[x₀, x₁]` with a `C¹` function `w` whose flux is `a w' = k - Φ - F` for a constant `k`, where
`Φ t = ∫_{x₀}^t f`. The constant cancels in the increments of the flux, and Hölder's inequality
bounds those of `Φ` (`TauCeti.HasWeakLineDerivOn.norm_sub_le_rpow_mul_eLpNorm`):

`|a w'(t) - a w'(s)| ≤ ‖f‖_q |t - s|^{1-1/q} + K_F |t - s|^α`.

On an interval of length `L` both exponents can be lowered to `β` (`HolderOnWith.of_le_Icc`), so the
flux is `β`-Hölder whatever the regularity of `a`
(`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_mul_deriv`). By the
mean value theorem `w'(c) = (ū x₁ - ū x₀) / L` at some `c`, so the flux is bounded by
`Λ (|ū x₀| + |ū x₁|) / L` plus its oscillation. Finally `w' = a⁻¹ (a w')` is the product of two
bounded Hölder functions (`HolderOnWith.inv₀`, `HolderOnWith.smul_of_norm_le`), and
`|w'| ≤ |a w'| / λ`.

## Main declarations

* `TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_mul_deriv`: the flux
  `a ū'` is `β`-Hölder and bounded, for a merely continuous coefficient.
* `TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv`: the scaled
  `C^{1,β}` estimate for an `α`-Hölder coefficient.
* `TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv_of_pos`: the
  qualitative `C^{1,β}` regularity for a positive `α`-Hölder coefficient.
* `TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv_of_ne_zero`: the
  qualitative `C^{1,β}` regularity for an `α`-Hölder coefficient that does not vanish on
  `[x₀, x₁]`, of either sign.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.32 (the interior `C^{1,α}` estimate for divergence-form equations).
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5 (data in `L^q` and the exponent
  `1 - n / q`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Distributions

namespace TauCeti.PDE

variable {x₀ x₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The mean value theorem bounds a flux `a w'` with `0 < a ≤ Λ` on `[x₀, x₁]` by
`Λ (|w x₀| + |w x₁|) / (x₁ - x₀)` plus its oscillation `ω` there. -/
private theorem abs_mul_deriv_le_of_abs_sub_le (hx : x₀ < x₁) {w a : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    {Lam ω : ℝ} (ha : ∀ t ∈ Icc x₀ x₁, 0 < a t ∧ a t ≤ Lam)
    (hosc : ∀ s ∈ Icc x₀ x₁, ∀ t ∈ Icc x₀ x₁, |a t * deriv w t - a s * deriv w s| ≤ ω)
    {t : ℝ} (ht : t ∈ Icc x₀ x₁) :
    |a t * deriv w t| ≤ Lam * (|w x₀| + |w x₁|) / (x₁ - x₀) + ω := by
  obtain ⟨c, hc, hcw⟩ := exists_deriv_eq_slope w hx hw.continuous.continuousOn
    (hw.differentiable one_ne_zero).differentiableOn
  have hcI : c ∈ Icc x₀ x₁ := Ioo_subset_Icc_self hc
  have hL : 0 < x₁ - x₀ := sub_pos.2 hx
  have haLam : |a c| ≤ Lam := by
    rw [abs_of_pos (ha c hcI).1]
    exact (ha c hcI).2
  have hGc : |a c * deriv w c| ≤ Lam * (|w x₀| + |w x₁|) / (x₁ - x₀) := by
    rw [hcw, abs_mul, abs_div, abs_of_pos hL, mul_div_assoc]
    exact mul_le_mul haLam
      (div_le_div_of_nonneg_right ((abs_sub _ _).trans (by rw [add_comm])) hL.le)
      (by positivity) ((abs_nonneg _).trans haLam)
  have h := abs_add_le (a c * deriv w c) (a t * deriv w t - a c * deriv w c)
  rw [add_sub_cancel] at h
  linarith [hosc c hcI t ht]

/-- **The flux of a solution on an interval is Hölder continuous.** Let `x₀ < x₁` and
`L = x₁ - x₀`, let `a` be continuous on `[x₀, x₁]` with `0 < a ≤ Λ` there, let `F`
be `α`-Hölder on `[x₀, x₁]` with constant `K_F`, `α > 0`, let `f ∈ L^q(x₀, x₁)` with
`1 ≤ q ≤ ∞`, and let `u ∈ W^{1,p}(x₀, x₁)` solve `-(a u')' = f + F'` in the sense of
distributions. Then the continuous representative `ū` of `u` agrees on `[x₀, x₁]` with a `C¹`
function `w` whose flux `a w'` is
`β`-Hölder on `[x₀, x₁]`, for every `β ≤ α` with `β ≤ 1 - 1 / q`, with constant
`‖f‖_q L^{1-1/q-β} + K_F L^{α-β}`, and bounded there by
`Λ (|ū x₀| + |ū x₁|) / L + L^{1-1/q} ‖f‖_q + K_F L^α`. No regularity of `a` beyond continuity
enters: the flux is `k - ∫_{x₀}^t f - F` for a constant `k`. -/
theorem exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_mul_deriv (hx : x₀ < x₁)
    {Lam : ℝ} {a f F : ℝ → ℝ} (ha : ∀ t ∈ Icc x₀ x₁, 0 < a t ∧ a t ≤ Lam)
    (haC : ContinuousOn a (Icc x₀ x₁)) {α β KF : ℝ≥0} (hα : 0 < α) (hβα : β ≤ α)
    (hFH : HolderOnWith KF α F (Icc x₀ x₁)) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) (hf : MemLp f q (volume.restrict (Ioo x₀ x₁)))
    {u : W1p volume ⟨Ioo x₀ x₁, isOpen_Ioo⟩ p}
    (hu : ∀ φ : 𝓓(⟨Ioo x₀ x₁, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo x₀ x₁, a t * W1p.gradient u t * deriv φ t =
        (∫ t in Ioo x₀ x₁, f t * φ t) - ∫ t in Ioo x₀ x₁, F t * deriv φ t) :
    ∃ w : ℝ → ℝ, ContDiff ℝ 1 w ∧
      (∀ t : Icc x₀ x₁, W1p.intervalRepresentativeL hx u t = w t) ∧
      HolderOnWith ((eLpNorm f q (volume.restrict (Ioo x₀ x₁))).toNNReal *
          (x₁ - x₀).toNNReal ^ (1 - 1 / q.toReal - β) + KF * (x₁ - x₀).toNNReal ^ ((α : ℝ) - β))
        β (fun t => a t * deriv w t) (Icc x₀ x₁) ∧
      ∀ t ∈ Icc x₀ x₁, |a t * deriv w t| ≤
        Lam * (|(W1p.intervalTraceL hx u).1| + |(W1p.intervalTraceL hx u).2|) / (x₁ - x₀) +
          (x₁ - x₀) ^ (1 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (Ioo x₀ x₁))).toReal +
          KF * (x₁ - x₀) ^ (α : ℝ) := by
  have : IsFiniteMeasure (volume.restrict (Ioo x₀ x₁)) := Real.isFiniteMeasure_restrict_Ioo x₀ x₁
  have hγ0 : 0 ≤ 1 - 1 / q.toReal := ENNReal.one_sub_one_div_toReal_nonneg hq
  have hfi : IntegrableOn f (Ioo x₀ x₁) := hf.integrable hq
  have ha0 : ∀ t ∈ Icc x₀ x₁, 0 < a t := fun t ht => (ha t ht).1
  obtain ⟨k, w, hw, hwu, hdw⟩ := exists_contDiff_eq_intervalRepresentativeL_and_deriv_eq hx haC
    (fun t ht => (ha0 t ht).ne') hfi (hFH.continuousOn hα) hu
  refine ⟨w, hw, hwu, ?_⟩
  set Nf := (eLpNorm f q (volume.restrict (Ioo x₀ x₁))).toReal
  have hdist : ∀ s ∈ Icc x₀ x₁, ∀ t ∈ Icc x₀ x₁, dist t s ≤ x₁ - x₀ := fun s hs t ht =>
    Real.dist_le_of_mem_Icc ht hs
  -- The flux is `k - (Φ + F)` with `Φ` the primitive of `f`, which is `(1 - 1 / q)`-Hölder.
  have hΦ : ∀ s ∈ Icc x₀ x₁, ∀ t ∈ Icc x₀ x₁,
      dist (∫ r in x₀..t, f r) (∫ r in x₀..s, f r) ≤ dist t s ^ (1 - 1 / q.toReal) * Nf :=
    fun s hs t ht => by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using
        (hasWeakLineDerivOn_intervalIntegral_left hfi).norm_sub_le_rpow_mul_eLpNorm hq hf
          (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hfi
            (left_mem_Icc.2 hx.le)) Filter.EventuallyEq.rfl hs ht
  have hdG : ∀ s ∈ Icc x₀ x₁, ∀ t ∈ Icc x₀ x₁, dist (a t * deriv w t) (a s * deriv w s) =
      dist ((∫ r in x₀..t, f r) + F t) ((∫ r in x₀..s, f r) + F s) := fun s hs t ht => by
    rw [hdw t ht, hdw s hs, mul_div_cancel₀ _ (ha0 t ht).ne', mul_div_cancel₀ _ (ha0 s hs).ne',
      sub_sub, sub_sub, dist_sub_left, dist_comm]
  refine ⟨?_, fun t ht => ?_⟩
  · -- Lower both exponents to `β` on the interval of length `L`.
    have hΦH : HolderOnWith (eLpNorm f q (volume.restrict (Ioo x₀ x₁))).toNNReal
        (1 - 1 / q.toReal).toNNReal (fun t => ∫ r in x₀..t, f r) (Icc x₀ x₁) :=
      HolderOnWith.of_dist_le fun t ht s hs => by
        simpa only [ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal _ hγ0, mul_comm]
          using hΦ s hs t ht
    have h := (hΦH.of_le_Icc ((Real.le_toNNReal_iff_coe_le hγ0).2 hβq)).add (hFH.of_le_Icc hβα)
    refine HolderOnWith.of_dist_le fun t ht s hs => ?_
    rw [hdG s hs t ht]
    simpa only [Pi.add_apply, Real.coe_toNNReal _ hγ0] using h.dist_le ht hs
  · -- The mean value theorem, with the oscillation of the flux over distances at most `L`.
    have hw₀ : w x₀ = (W1p.intervalTraceL hx u).1 := by
      rw [W1p.intervalTraceL_apply, hwu ⟨x₀, left_mem_Icc.2 hx.le⟩]
    have hw₁ : w x₁ = (W1p.intervalTraceL hx u).2 := by
      rw [W1p.intervalTraceL_apply, hwu ⟨x₁, right_mem_Icc.2 hx.le⟩]
    rw [← hw₀, ← hw₁, add_assoc]
    refine abs_mul_deriv_le_of_abs_sub_le hx hw ha (fun s hs t ht => ?_) ht
    rw [← Real.dist_eq, hdG s hs t ht]
    refine (dist_add_add_le _ _ _ _).trans (add_le_add ((hΦ s hs t ht).trans ?_)
      ((hFH.dist_le ht hs).trans ?_))
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg (hdist s hs t ht) hγ0)
        ENNReal.toReal_nonneg
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hdist s hs t ht)
        α.coe_nonneg) KF.coe_nonneg

/-- The arithmetic of the constants of
`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv`. With the bound
`S = Λ X / L + L^γ N + K_F L^α` for the flux, `Q = X + L^{1+γ} N + L^{1+α} K_F` and
`C = (1 + |Λ|) (1 + |M| / λ) / λ`, the supremum bound `L S / λ` is at most `C Q`, and the Hölder
constant of the quotient of the flux by the coefficient is at most `C L^{-(1+β)} Q`. -/
private theorem mul_div_le_mul_and_le_mul_rpow_mul {L lam Lam M X N KF Ka γ α β : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (hX : 0 ≤ X) (hN : 0 ≤ N) (hKF : 0 ≤ KF) (hKa : 0 ≤ Ka)
    (hKaM : Ka * L ^ α ≤ M) :
    L * (Lam * X / L + L ^ γ * N + KF * L ^ α) / lam ≤
        (1 + |Lam|) * (1 + |M| / lam) / lam * (X + L ^ (1 + γ) * N + L ^ (1 + α) * KF) ∧
      lam⁻¹ * (N * L ^ (γ - β) + KF * L ^ (α - β)) +
          (Lam * X / L + L ^ γ * N + KF * L ^ α) * (Ka * L ^ (α - β) / lam ^ 2) ≤
        (1 + |Lam|) * (1 + |M| / lam) / lam * L ^ (-(1 + β)) *
          (X + L ^ (1 + γ) * N + L ^ (1 + α) * KF) := by
  set S := Lam * X / L + L ^ γ * N + KF * L ^ α with hS
  set Q := X + L ^ (1 + γ) * N + L ^ (1 + α) * KF with hQ
  set C := (1 + |Lam|) * (1 + |M| / lam) / lam
  have hγ : L ^ (1 + γ) = L * L ^ γ := by rw [Real.rpow_add hL, Real.rpow_one]
  have hα : L ^ (1 + α) = L * L ^ α := by rw [Real.rpow_add hL, Real.rpow_one]
  have hR : 0 ≤ L ^ (1 + γ) * N + L ^ (1 + α) * KF := by positivity
  -- `L S ≤ (1 + |Λ|) Q`.
  have hLS : L * S ≤ (1 + |Lam|) * Q := by
    have e : L * S = Lam * X + (L ^ (1 + γ) * N + L ^ (1 + α) * KF) := by
      rw [hS, hγ, hα]
      field_simp
      ring
    have e' : (1 + |Lam|) * Q = X + (L ^ (1 + γ) * N + L ^ (1 + α) * KF) + |Lam| * X +
        |Lam| * (L ^ (1 + γ) * N + L ^ (1 + α) * KF) := by
      rw [hQ]
      ring
    rw [e, e']
    linarith [mul_nonneg (abs_nonneg Lam) hR, mul_le_mul_of_nonneg_right (le_abs_self Lam) hX]
  have hC : (1 + |Lam|) * Q / lam ≤ C * Q := by
    have h1 : (1 : ℝ) ≤ 1 + |M| / lam := le_add_of_nonneg_right (by positivity)
    calc (1 + |Lam|) * Q / lam ≤ (1 + |Lam|) * Q / lam * (1 + |M| / lam) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = C * Q := by ring
  refine ⟨(div_le_div_of_nonneg_right hLS hlam.le).trans hC, ?_⟩
  -- Collect the powers of `L` into `P = L^{-(1+β)}`.
  set P := L ^ (-(1 + β))
  have e1 : L ^ (γ - β) = P * L ^ (1 + γ) := by
    rw [← Real.rpow_add hL]
    ring_nf
  have e2 : L ^ (α - β) = P * L ^ (1 + α) := by
    rw [← Real.rpow_add hL]
    ring_nf
  have h2 : L * S * (Ka * L ^ α) ≤ (1 + |Lam|) * Q * |M| :=
    mul_le_mul hLS (hKaM.trans (le_abs_self M)) (by positivity) (by positivity)
  have hRQ : L ^ (1 + γ) * N + L ^ (1 + α) * KF ≤ (1 + |Lam|) * Q := by
    rw [hQ]
    nlinarith [abs_nonneg Lam, abs_nonneg X]
  have key : (L ^ (1 + γ) * N + L ^ (1 + α) * KF) / lam + L * S * (Ka * L ^ α) / lam ^ 2 ≤
      C * Q := by
    calc _ ≤ (1 + |Lam|) * Q / lam + (1 + |Lam|) * Q * |M| / lam ^ 2 := by gcongr
      _ = C * Q := by
          simp only [C]
          field_simp
  rw [e1, e2]
  calc _ = P * ((L ^ (1 + γ) * N + L ^ (1 + α) * KF) / lam +
        L * S * (Ka * L ^ α) / lam ^ 2) := by rw [hα]; ring
    _ ≤ P * (C * Q) := by gcongr
    _ = C * P * Q := by ring

/-- **The divergence-form Schauder estimate on an interval.** Let `λ > 0`. There is a constant
`C`, depending only on `λ`, `Λ` and `M`, with the following property. Let `x₀ < x₁` and
`L = x₁ - x₀`, let `1 ≤ p`, let `0 < α`, `1 ≤ q ≤ ∞` and `β ≤ α` with `β ≤ 1 - 1 / q`, where
`1 / ∞ = 0`. Let `a` and `F` be `α`-Hölder on `[x₀, x₁]` with constants `K_a` and `K_F`, where
`L^α K_a ≤ M`, let `λ ≤ a ≤ Λ` there, let `f ∈ L^q(x₀, x₁)`, and let `u ∈ W^{1,p}(x₀, x₁)` solve
`-(a u')' = f + F'` in the sense of distributions. Write

`Q = |ū x₀| + |ū x₁| + L^{2-1/q} ‖f‖_{L^q(x₀, x₁)} + L^{1+α} K_F`.

Then the continuous representative `ū` of `u` agrees on `[x₀, x₁]` with a `C¹` function `w`, whose
derivative is `β`-Hölder on `[x₀, x₁]` with constant `C L^{-(1+β)} Q` and satisfies
`L |w'(t)| ≤ C Q` there. In other words `L^{1+β} [ū']_β + L sup |ū'| ≤ 2 C Q`, an estimate that
is invariant under `u ↦ u(x₀ + L ·)`. The largest admissible exponent is `β = min α (1 - 1 / q)`,
which is positive for every `q > 1`. -/
theorem exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv {lam Lam M : ℝ}
    (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x₀ x₁ : ℝ} (hx : x₀ < x₁) {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β : ℝ≥0}
      {q : ℝ≥0∞} {a f F : ℝ → ℝ} {Ka KF : ℝ≥0} {u : W1p volume ⟨Ioo x₀ x₁, isOpen_Ioo⟩ p},
      0 < α → β ≤ α → 1 ≤ q → (β : ℝ) ≤ 1 - 1 / q.toReal →
      (∀ t ∈ Icc x₀ x₁, lam ≤ a t ∧ a t ≤ Lam) → HolderOnWith Ka α a (Icc x₀ x₁) →
      (Ka : ℝ) * (x₁ - x₀) ^ (α : ℝ) ≤ M → HolderOnWith KF α F (Icc x₀ x₁) →
      MemLp f q (volume.restrict (Ioo x₀ x₁)) →
      (∀ φ : 𝓓(⟨Ioo x₀ x₁, isOpen_Ioo⟩, ℝ),
        ∫ t in Ioo x₀ x₁, a t * W1p.gradient u t * deriv φ t =
          (∫ t in Ioo x₀ x₁, f t * φ t) - ∫ t in Ioo x₀ x₁, F t * deriv φ t) →
      ∃ w : ℝ → ℝ, ContDiff ℝ 1 w ∧
        (∀ t : Icc x₀ x₁, W1p.intervalRepresentativeL hx u t = w t) ∧
        HolderOnWith (C * (x₁ - x₀) ^ (-(1 + (β : ℝ))) *
            (|(W1p.intervalTraceL hx u).1| + |(W1p.intervalTraceL hx u).2| +
              (x₁ - x₀) ^ (2 - 1 / q.toReal) *
                (eLpNorm f q (volume.restrict (Ioo x₀ x₁))).toReal +
              (x₁ - x₀) ^ (1 + (α : ℝ)) * KF)).toNNReal β (deriv w) (Icc x₀ x₁) ∧
        ∀ t ∈ Icc x₀ x₁, (x₁ - x₀) * |deriv w t| ≤
          C * (|(W1p.intervalTraceL hx u).1| + |(W1p.intervalTraceL hx u).2| +
            (x₁ - x₀) ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (Ioo x₀ x₁))).toReal +
            (x₁ - x₀) ^ (1 + (α : ℝ)) * KF) := by
  refine ⟨(1 + |Lam|) * (1 + |M| / lam) / lam, by positivity, ?_⟩
  intro x₀ x₁ hx p _ α β q a f F Ka KF u hα hβα hq hβq ha haH hKa hFH hf hu
  have ha0 : ∀ t ∈ Icc x₀ x₁, 0 < a t := fun t ht => hlam.trans_le (ha t ht).1
  obtain ⟨w, hw, hwu, hGH, hGS⟩ :=
    exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_mul_deriv hx
      (fun t ht => ⟨ha0 t ht, (ha t ht).2⟩) (haH.continuousOn hα) hα hβα hFH hq hβq hf hu
  refine ⟨w, hw, hwu, ?_⟩
  have hL : 0 < x₁ - x₀ := sub_pos.2 hx
  obtain ⟨hsup, hhol⟩ := mul_div_le_mul_and_le_mul_rpow_mul (Lam := Lam) (γ := 1 - 1 / q.toReal)
    (β := β) hL hlam (X := |(W1p.intervalTraceL hx u).1| + |(W1p.intervalTraceL hx u).2|)
    (by positivity) ENNReal.toReal_nonneg KF.coe_nonneg Ka.coe_nonneg hKa
  rw [show (2 : ℝ) - 1 / q.toReal = 1 + (1 - 1 / q.toReal) by ring]
  set S := Lam * (|(W1p.intervalTraceL hx u).1| + |(W1p.intervalTraceL hx u).2|) / (x₁ - x₀) +
    (x₁ - x₀) ^ (1 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (Ioo x₀ x₁))).toReal +
    KF * (x₁ - x₀) ^ (α : ℝ)
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hGS x₀ (left_mem_Icc.2 hx.le))
  refine ⟨?_, fun t ht => ?_⟩
  · -- `w' = a⁻¹ (a w')` is a product of two bounded Hölder functions.
    have hinv := (haH.of_le_Icc hβα).inv₀ (Real.toNNReal_pos.2 hlam) fun t ht => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hlam.le,
        Real.norm_of_nonneg (ha0 t ht).le]
      exact (ha t ht).1
    have hprod := hinv.smul_of_norm_le hGH (Mc := lam⁻¹.toNNReal) (Mf := S.toNNReal)
      (fun t ht => by
        rw [Real.coe_toNNReal _ (inv_nonneg.2 hlam.le), norm_inv,
          Real.norm_of_nonneg (ha0 t ht).le]
        exact inv_anti₀ hlam (ha t ht).1)
      (fun t ht => by rw [Real.coe_toNNReal _ hS0, Real.norm_eq_abs]; exact hGS t ht)
    refine (hprod.congr fun t ht => ?_).mono_const ?_
    · simp only [smul_eq_mul]
      rw [inv_mul_cancel_left₀ (ha0 t ht).ne']
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    push_cast [Real.coe_toNNReal _ hlam.le, Real.coe_toNNReal _ hL.le, Real.coe_toNNReal _ hS0,
      Real.coe_toNNReal _ (inv_nonneg.2 hlam.le)]
    exact hhol
  · -- The supremum bound: `λ |w'| ≤ |a w'| ≤ S`.
    have h := hGS t ht
    rw [abs_mul, abs_of_pos (ha0 t ht)] at h
    have hw' : lam * |deriv w t| ≤ S :=
      (mul_le_mul_of_nonneg_right (ha t ht).1 (abs_nonneg _)).trans h
    calc (x₁ - x₀) * |deriv w t| ≤ (x₁ - x₀) * S / lam := by
          rw [le_div_iff₀ hlam]
          nlinarith
      _ ≤ _ := hsup

/-- **Schauder regularity on an interval for a positive coefficient.** Let `x₀ < x₁`, `0 < α`,
`1 ≤ q ≤ ∞` and `β ≤ α` with `β ≤ 1 - 1 / q`, where `1 / ∞ = 0`. Let `a` and `F` be `α`-Hölder on
`[x₀, x₁]`, with `a` positive there, let `f ∈ L^q(x₀, x₁)`, and let `u ∈ W^{1,p}(x₀, x₁)` solve
`-(a u')' = f + F'` in the sense of distributions. Then the continuous representative `ū` of `u`
agrees on `[x₀, x₁]` with a `C¹` function whose derivative is `β`-Hölder on `[x₀, x₁]`.

The extreme values of `a` on `[x₀, x₁]` serve as `λ` and `Λ` in
`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv`. -/
theorem exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv_of_pos
    (hx : x₀ < x₁) {α β Ka KF : ℝ≥0} {q : ℝ≥0∞} {a f F : ℝ → ℝ} (hα : 0 < α) (hβα : β ≤ α)
    (hq : 1 ≤ q) (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) (haH : HolderOnWith Ka α a (Icc x₀ x₁))
    (ha : ∀ t ∈ Icc x₀ x₁, 0 < a t) (hFH : HolderOnWith KF α F (Icc x₀ x₁))
    (hf : MemLp f q (volume.restrict (Ioo x₀ x₁))) {u : W1p volume ⟨Ioo x₀ x₁, isOpen_Ioo⟩ p}
    (hu : ∀ φ : 𝓓(⟨Ioo x₀ x₁, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo x₀ x₁, a t * W1p.gradient u t * deriv φ t =
        (∫ t in Ioo x₀ x₁, f t * φ t) - ∫ t in Ioo x₀ x₁, F t * deriv φ t) :
    ∃ w : ℝ → ℝ, ContDiff ℝ 1 w ∧
      (∀ t : Icc x₀ x₁, W1p.intervalRepresentativeL hx u t = w t) ∧
      ∃ C, HolderOnWith C β (deriv w) (Icc x₀ x₁) := by
  obtain ⟨t₀, ht₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hx.le) (haH.continuousOn hα)
  obtain ⟨t₁, -, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hx.le) (haH.continuousOn hα)
  obtain ⟨C, -, hC⟩ := exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv
    (Lam := a t₁) (M := Ka * (x₁ - x₀) ^ (α : ℝ)) (ha t₀ ht₀)
  obtain ⟨w, hw, hwu, hH, -⟩ := hC hx hα hβα hq hβq (fun t ht => ⟨hmin ht, hmax ht⟩) haH le_rfl
    hFH hf hu
  exact ⟨w, hw, hwu, _, hH⟩

/-- **Schauder regularity on an interval for a nonvanishing coefficient.** Let `x₀ < x₁`,
`0 < α`, `1 ≤ q ≤ ∞` and `β ≤ α` with `β ≤ 1 - 1 / q`, where `1 / ∞ = 0`. Let `a` and `F` be
`α`-Hölder on `[x₀, x₁]`, with `a` nonvanishing there, let `f ∈ L^q(x₀, x₁)`, and let
`u ∈ W^{1,p}(x₀, x₁)` solve `-(a u')' = f + F'` in the sense of distributions. Then the continuous
representative `ū` of `u` agrees on `[x₀, x₁]` with a `C¹` function whose derivative is
`β`-Hölder on `[x₀, x₁]`.

No sign or bound of `a` is assumed. A continuous coefficient that does not vanish on `[x₀, x₁]` has
a constant sign there, and changing the signs of `a`, `f` and `F` together does not change the
equation, so this reduces to
`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv_of_pos`. -/
theorem exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv_of_ne_zero
    (hx : x₀ < x₁) {α β Ka KF : ℝ≥0} {q : ℝ≥0∞} {a f F : ℝ → ℝ} (hα : 0 < α) (hβα : β ≤ α)
    (hq : 1 ≤ q) (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) (haH : HolderOnWith Ka α a (Icc x₀ x₁))
    (ha0 : ∀ t ∈ Icc x₀ x₁, a t ≠ 0) (hFH : HolderOnWith KF α F (Icc x₀ x₁))
    (hf : MemLp f q (volume.restrict (Ioo x₀ x₁))) {u : W1p volume ⟨Ioo x₀ x₁, isOpen_Ioo⟩ p}
    (hu : ∀ φ : 𝓓(⟨Ioo x₀ x₁, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo x₀ x₁, a t * W1p.gradient u t * deriv φ t =
        (∫ t in Ioo x₀ x₁, f t * φ t) - ∫ t in Ioo x₀ x₁, F t * deriv φ t) :
    ∃ w : ℝ → ℝ, ContDiff ℝ 1 w ∧
      (∀ t : Icc x₀ x₁, W1p.intervalRepresentativeL hx u t = w t) ∧
      ∃ C, HolderOnWith C β (deriv w) (Icc x₀ x₁) := by
  -- By the intermediate value theorem, `a` has a constant sign on `[x₀, x₁]`.
  have hsign : (∀ t ∈ Icc x₀ x₁, 0 < a t) ∨ ∀ t ∈ Icc x₀ x₁, 0 < -a t := by
    by_contra! h
    obtain ⟨⟨t₁, ht₁, h₁⟩, t₂, ht₂, h₂⟩ := h
    obtain ⟨t, ht, h0⟩ :=
      isPreconnected_Icc.intermediate_value ht₁ ht₂ (haH.continuousOn hα) ⟨h₁, by linarith⟩
    exact ha0 t ht h0
  rcases hsign with ha | ha
  · exact exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv_of_pos hx hα hβα hq
      hβq haH ha hFH hf hu
  · refine exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv_of_pos hx hα hβα hq
      hβq haH.neg ha hFH.neg hf.neg fun φ => ?_
    simp only [Pi.neg_apply, neg_mul, integral_neg, hu φ]
    ring

end TauCeti.PDE
