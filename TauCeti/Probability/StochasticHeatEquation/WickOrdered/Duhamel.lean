/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Kernel.Duhamel
public import TauCeti.Probability.StochasticHeatEquation.WickOrdered.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Wick-ordered mild solutions for a convolution kernel

Let `p t x` be the kernel of `exp(tA)` on `X`. The mild form of `∂ₜ u = A u + β u ξ` integrates over
the past `0 < s < t` the function `p (t - s) (x - y) u(y, s)`. For space-time noise this is a
function of `(s, y)`, the Duhamel integrand `TauCeti.duhamelIntegrand`; for noise that does not
depend on time it is first integrated over `s`, which gives a function of `y`, the Duhamel integral
`TauCeti.duhamelIntegral`.

Both are integrands of Wick-ordered mild solutions in the sense of `TauCeti.IsWickIntegrand`. For
the Duhamel integrand it is enough that `p` is measurable, since it is additive at every point. The
Duhamel integral is additive only where the integrals over time converge, which holds at almost
every point when the masses `∫ |p t x| dx` are integrable over `(0, T]` and the measure on `X` is
right invariant (`TauCeti.ae_integrable_duhamelIntegrand`).

Under the same assumptions the flow `TauCeti.kernelFlow p ς` of a finite measure `ς` solves the
equation without noise, once its Duhamel integrand, or its Duhamel integral, is square integrable at
almost every point.

## Main results

* `TauCeti.WickOrdered.isWickIntegrand_duhamelIntegrand` and
  `TauCeti.WickOrdered.isWickIntegrand_duhamelIntegral`: the structural properties used by the
  general theory.
* `TauCeti.IsIsonormal.isWickMildSolution_coupling_zero_duhamelIntegrand` and
  `TauCeti.IsIsonormal.isWickMildSolution_coupling_zero_duhamelIntegral`: for `β = 0` the flow of a
  finite measure is a solution, when its integrand is square integrable at almost every point.

## References

* J. Quastel, A. Ramírez, B. Virág, *KPZ fluctuations in the planar stochastic heat equation*,
  Duke Math. J. 174 (2025), arXiv:2210.13607, Definitions 1 and 34.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.WickOrdered

variable {X Ω : Type*} {p : ℝ → X → ℝ} [MeasurableSpace X] {ρ : Measure X} [SFinite ρ] {T : ℝ}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The Duhamel integrand is an integrand of Wick-ordered mild solutions for **space-time noise**,
a noise on `ℝ × X`. -/
theorem isWickIntegrand_duhamelIntegrand [Sub X] [MeasurableSub₂ X]
    (hp : Measurable (Function.uncurry p)) (W : Lp ℝ 2 ((volume : Measure ℝ).prod ρ) → Ω → ℝ) :
    IsWickIntegrand P W (ρ.prod (volume.restrict (Ioc 0 T))) (duhamelIntegrand p) where
  measurable u hu z := by
    let _ : MeasurableSpace Ω := isonormalSigma W
    exact (measurable_duhamelIntegrand hp hu).comp measurable_prodMk_left
  congr_ae := (Measure.ae_prod_restrict_iff measurableSet_Ioc).2 <|
    .of_forall fun _ hz _ _ h ↦ duhamelIntegrand_congr_ae h hz.2
  const_mul := duhamelIntegrand_const_mul p
  add u v _ _ _ _ := .of_forall fun z ↦ .of_forall fun ω ↦ .of_forall fun q ↦
    duhamelIntegrand_add p (u · ω) (v · ω) z q

variable [AddGroup X] [MeasurableSub₂ X] [ρ.IsAddRightInvariant]

/-- The Duhamel integral is an integrand of Wick-ordered mild solutions for noise in **space**, a
noise on `X` that does not depend on time, when the masses `∫ |p t x| dx` are integrable over
`(0, T]`. -/
theorem isWickIntegrand_duhamelIntegral [SFinite P]
    (hp : Measurable (Function.uncurry p)) (hC : ∫⁻ t in Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≠ ∞)
    (W : Lp ℝ 2 ρ → Ω → ℝ) :
    IsWickIntegrand P W (ρ.prod (volume.restrict (Ioc 0 T))) (duhamelIntegral p) where
  measurable u hu z := by
    let _ : MeasurableSpace Ω := isonormalSigma W
    simp only [duhamelIntegral_eq_integral_duhamelIntegrand]
    exact ((measurable_duhamelIntegrand hp hu).comp
      (f := fun a : (X × Ω) × ℝ ↦ (z, (a.2, a.1.1), a.1.2))
      (by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable
  congr_ae := (Measure.ae_prod_restrict_iff measurableSet_Ioc).2 <|
    .of_forall fun _ hz _ _ h ↦ duhamelIntegral_congr_ae h hz.2
  const_mul := duhamelIntegral_const_mul p
  add u v _ _ hu hv := by
    filter_upwards [ae_integrable_duhamelIntegrand hp hC hu,
      ae_integrable_duhamelIntegrand hp hC hv] with z hzu hzv
    filter_upwards [hzu.prod_left_ae, hzv.prod_left_ae] with ω hωu hωv
    filter_upwards [hωu.prod_left_ae, hωv.prod_left_ae] with y hyu hyv
    exact duhamelIntegral_add hyu hyv

variable {ς : Measure X} [IsFiniteMeasure ς]

/-- **The equation without noise, for space-time noise.** For `β = 0` the flow of a finite measure
is a Wick-ordered mild solution, when the masses `∫ |p t x| dx` are integrable over `(0, T]` and its
Duhamel integrand is square integrable at almost every point; see
`TauCeti.memLp_two_duhamelIntegrand_kernelFlow`. -/
theorem _root_.TauCeti.IsIsonormal.isWickMildSolution_coupling_zero_duhamelIntegrand
    {W : Lp ℝ 2 ((volume : Measure ℝ).prod ρ) → Ω → ℝ} (hW : IsIsonormal W P)
    {b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod ρ))}
    (hb : ∀ n, MemLp (b n) ∞ ((volume : Measure ℝ).prod ρ))
    (hp : Measurable (Function.uncurry p)) (hC : ∫⁻ t in Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≠ ∞)
    (hL2 : ∀ᵐ z ∂ρ.prod (volume.restrict (Ioc 0 T)),
      MemLp (duhamelIntegrand p (kernelFlow p ς) z) 2 ((volume : Measure ℝ).prod ρ)) :
    IsWickMildSolution P W b (ρ.prod (volume.restrict (Ioc 0 T))) (duhamelIntegrand p) 0
      (kernelFlow p ς) fun z _ ↦ kernelFlow p ς z :=
  hW.isWickMildSolution_coupling_zero hb (measurable_kernelFlow hp ς)
    (integrable_kernelFlow hp hC ς)
    (.of_forall (measurable_duhamelIntegrand_right hp (measurable_kernelFlow hp ς)))
    (ae_integrable_duhamelIntegrand_kernelFlow hp hC) hL2

/-- **The equation without noise, for noise in space.** For `β = 0` the flow of a finite measure is
a Wick-ordered mild solution, when the masses `∫ |p t x| dx` are integrable over `(0, T]` and its
Duhamel integral is square integrable at almost every point; see
`TauCeti.memLp_two_duhamelIntegral_kernelFlow`. -/
theorem _root_.TauCeti.IsIsonormal.isWickMildSolution_coupling_zero_duhamelIntegral
    {W : Lp ℝ 2 ρ → Ω → ℝ} (hW : IsIsonormal W P) {b : HilbertBasis ℕ ℝ (Lp ℝ 2 ρ)}
    (hb : ∀ n, MemLp (b n) ∞ ρ)
    (hp : Measurable (Function.uncurry p)) (hC : ∫⁻ t in Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≠ ∞)
    (hL2 : ∀ᵐ z ∂ρ.prod (volume.restrict (Ioc 0 T)),
      MemLp (duhamelIntegral p (kernelFlow p ς) z) 2 ρ) :
    IsWickMildSolution P W b (ρ.prod (volume.restrict (Ioc 0 T))) (duhamelIntegral p) 0
      (kernelFlow p ς) fun z _ ↦ kernelFlow p ς z :=
  hW.isWickMildSolution_coupling_zero hb (measurable_kernelFlow hp ς)
    (integrable_kernelFlow hp hC ς)
    (.of_forall (measurable_duhamelIntegral hp (measurable_kernelFlow hp ς)))
    (ae_integrable_duhamelIntegral_kernelFlow hp hC) hL2

end TauCeti.WickOrdered
