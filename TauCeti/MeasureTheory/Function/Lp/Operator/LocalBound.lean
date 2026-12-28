/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Local integral bounds for a bounded operator between `Lᵖ` spaces

Let `T : Lᵖ(μ) → L^q(ν)` be a bounded (semi)linear operator with `1 ≤ p, q`. By Hölder's inequality
on `t`, `∫_t ‖T g‖ dν ≤ ‖T‖ ‖g‖_p (ν t)^{1 - 1/q}` for every `g ∈ Lᵖ`. If `g` agrees almost
everywhere with a function `f` cut off to a set `s`, Hölder's inequality on `s` gives

`∫_t ‖T g‖ dν ≤ ‖T‖ ‖f‖_{L^∞(s)} (μ s)^{1/p} (ν t)^{1 - 1/q}`,

where `‖f‖_{L^∞(s)}` is the essential supremum of `f` over `s` (for `μ.restrict s`).

The last bound is the estimate of the local part of a function in the Calderón–Zygmund decomposition
at the `L^∞` endpoint, where `s` is an enlarged ball and `t` the ball itself.

## Main declarations

* `ContinuousLinearMap.setLIntegral_enorm_apply_le`: `∫_t ‖T g‖ dν ≤ ‖T‖ ‖g‖_p (ν t)^{1 - 1/q}`
  for every `g ∈ Lᵖ`, not only for cut-off functions.
* `ContinuousLinearMap.setLIntegral_enorm_apply_le_of_enorm_le_of_measure_le`: the bound
  `D^{1 - 1/p} ‖T‖` when `q = p`, `‖g‖_p ≤ (μ s)^{1/p - 1}` and `ν t ≤ D * μ s`.
* `ContinuousLinearMap.setLIntegral_enorm_apply_le_of_ae_eq_indicator`: the bound for cut-off
  functions above.
* `ContinuousLinearMap.setLIntegral_enorm_apply_le_of_ae_eq_indicator_of_measure_le`: the bound
  `D^{1/p} ‖T‖ ‖f‖_{L^∞(s)} ν t` when `q = p` and `μ s ≤ D * ν t`.
-/

public section

namespace ContinuousLinearMap

open MeasureTheory Set
open scoped ENNReal

variable {X Y 𝕜 𝕜' E F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {ν : Measure Y} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'}
  [RingHomIsometric σ] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜' F] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- If `T : Lᵖ(μ) → L^q(ν)` is bounded, `1 ≤ p, q`, and `g ∈ Lᵖ(μ)`, then the integral of `‖T g‖`
over a set `t` is at most `‖T‖ ‖g‖_p (ν t)^{1 - 1/q}`, by Hölder's inequality on `t`. -/
theorem setLIntegral_enorm_apply_le (T : Lp E p μ →SL[σ] Lp F q ν) (g : Lp E p μ) (t : Set Y) :
    ∫⁻ y in t, ‖T g y‖ₑ ∂ν ≤ ‖T‖ₑ * ‖g‖ₑ * ν t ^ (1 - q.toReal⁻¹) := by
  have hT := (Lp.aestronglyMeasurable (T g)).restrict (s := t)
  have h := eLpNorm_restrict_le_mul_measure_rpow_of_subset (Fact.out : 1 ≤ q) subset_rfl hT
  rw [eLpNorm_one_eq_lintegral_eNorm hT, ENNReal.toReal_one, inv_one] at h
  refine h.trans ?_
  gcongr
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [← Lp.eNorm_def]
  exact T.le_opENorm g

/-- If `T : Lᵖ(μ) → Lᵖ(ν)` is bounded, `1 ≤ p`, and `g ∈ Lᵖ(μ)` has norm at most `(μ s)^{1/p - 1}`,
the size of a `(1, p)`-atom on `s`, then the integral of `‖T g‖` over a set `t` with `ν t ≤ D μ s`
is at most `D^{1 - 1/p} ‖T‖`. -/
theorem setLIntegral_enorm_apply_le_of_enorm_le_of_measure_le (T : Lp E p μ →SL[σ] Lp F p ν)
    {g : Lp E p μ} {s : Set X} {t : Set Y} {D : ℝ≥0∞} (hg : ‖g‖ₑ ≤ μ s ^ (p.toReal⁻¹ - 1))
    (hD : ν t ≤ D * μ s) : ∫⁻ y in t, ‖T g y‖ₑ ∂ν ≤ D ^ (1 - p.toReal⁻¹) * ‖T‖ₑ := by
  have hp : 0 ≤ 1 - p.toReal⁻¹ := by
    simpa only [one_div] using ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p)
  calc ∫⁻ y in t, ‖T g y‖ₑ ∂ν
      ≤ ‖T‖ₑ * μ s ^ (p.toReal⁻¹ - 1) * (D * μ s) ^ (1 - p.toReal⁻¹) :=
        (T.setLIntegral_enorm_apply_le g t).trans (by gcongr)
    _ = D ^ (1 - p.toReal⁻¹) * ‖T‖ₑ * (μ s ^ (p.toReal⁻¹ - 1) * μ s ^ (1 - p.toReal⁻¹)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
        ring
    _ ≤ D ^ (1 - p.toReal⁻¹) * ‖T‖ₑ := mul_le_of_le_one_right' <| by
        simpa using ENNReal.le_rpow_add (μ s) (p.toReal⁻¹ - 1) (1 - p.toReal⁻¹)

/-- If `g ∈ Lᵖ(μ)`, `1 ≤ p`, agrees almost everywhere with a function `f` cut off to a set `s`,
and `T : Lᵖ(μ) → L^q(ν)` is bounded with `1 ≤ q`, then the integral of `‖T g‖` over a set `t` is
at most `‖T‖ ‖f‖_{L^∞(s)} (μ s)^{1/p} (ν t)^{1 - 1/q}`, by Hölder's inequality and the bound for
`T`. Here `‖f‖_{L^∞(s)}` is the essential supremum of `f` over `s`. -/
theorem setLIntegral_enorm_apply_le_of_ae_eq_indicator (T : Lp E p μ →SL[σ] Lp F q ν)
    {f : X → E} {g : Lp E p μ} {s : Set X} (hg : g =ᵐ[μ] s.indicator f) (t : Set Y) :
    ∫⁻ y in t, ‖T g y‖ₑ ∂ν ≤
      ‖T‖ₑ * (eLpNorm f ∞ (μ.restrict s) * μ s ^ p.toReal⁻¹) *
        ν t ^ (1 - q.toReal⁻¹) := by
  calc ∫⁻ y in t, ‖T g y‖ₑ ∂ν
      ≤ ‖T‖ₑ * ‖g‖ₑ * ν t ^ (1 - q.toReal⁻¹) := T.setLIntegral_enorm_apply_le g t
    _ ≤ ‖T‖ₑ * (eLpNorm f ∞ (μ.restrict s) * μ s ^ p.toReal⁻¹) *
          ν t ^ (1 - q.toReal⁻¹) := by
        gcongr
        rw [Lp.eNorm_def, eLpNorm_congr_ae hg, mul_comm, ← one_div]
        exact eLpNorm_indicator_le_measure_rpow_mul_eLpNorm_top
          ((Lp.aestronglyMeasurable g).congr hg) p

/-- If, moreover, `q = p` and `μ s ≤ D * ν t`, then the integral of `‖T g‖` over `t` is at most
`D^{1/p} ‖T‖ ‖f‖_{L^∞(s)} ν t`, since `(μ s)^{1/p} (ν t)^{1 - 1/p} ≤ D^{1/p} ν t`. -/
theorem setLIntegral_enorm_apply_le_of_ae_eq_indicator_of_measure_le
    (T : Lp E p μ →SL[σ] Lp F p ν) {f : X → E} {g : Lp E p μ} {s : Set X} {t : Set Y}
    {D : ℝ≥0∞} (hg : g =ᵐ[μ] s.indicator f) (hD : μ s ≤ D * ν t) :
    ∫⁻ y in t, ‖T g y‖ₑ ∂ν ≤ D ^ p.toReal⁻¹ * ‖T‖ₑ * eLpNorm f ∞ (μ.restrict s) * ν t := by
  have hp : 0 ≤ p.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hp' : 0 ≤ 1 - p.toReal⁻¹ := by
    simpa only [one_div] using ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p)
  set M := eLpNorm f ∞ (μ.restrict s)
  calc ∫⁻ y in t, ‖T g y‖ₑ ∂ν
      ≤ ‖T‖ₑ * (M * μ s ^ p.toReal⁻¹) * ν t ^ (1 - p.toReal⁻¹) :=
        setLIntegral_enorm_apply_le_of_ae_eq_indicator T hg t
    _ ≤ ‖T‖ₑ * (M * (D * ν t) ^ p.toReal⁻¹) * ν t ^ (1 - p.toReal⁻¹) := by gcongr
    _ = D ^ p.toReal⁻¹ * ‖T‖ₑ * M * (ν t ^ p.toReal⁻¹ * ν t ^ (1 - p.toReal⁻¹)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
        ring
    _ = D ^ p.toReal⁻¹ * ‖T‖ₑ * M * ν t := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hp hp', add_sub_cancel, ENNReal.rpow_one]

end ContinuousLinearMap
