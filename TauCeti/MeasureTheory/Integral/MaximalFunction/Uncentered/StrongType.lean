/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Quantitative

/-!
# From weak type `(1, 1)` to strong type `(p, p)` for the uncentred maximal function

Let `M_u` be the uncentred maximal function (`TauCeti.uncenteredMaximalFunction`) of a measure `μ`
on a pseudometric space with measurable open sets. Let `ν` and `μ'` be measures with `μ ≪ μ'`.
If `M_u` is of weak type `(1, 1)` from `μ'` to `ν` with a positive finite constant `A`, then for
`1 < p < ∞`

`‖M_u f‖_{Lᵖ(ν)} ≤ A ^ (1 / p) p / (p - 1) ‖f‖_{Lᵖ(μ')}`.

We apply the Marcinkiewicz theorem `TauCeti.eLpNorm_le_mul_of_le_eLpNormEssSup_of_memLp`
using `M_u (g + h) ≤ M_u g + M_u h` for `g ∈ L¹(μ')` and `h ∈ L^∞(μ')`. The other endpoint bound
`M_u f ≤ ‖f‖_{L^∞(μ')}` holds at every point because `μ ≪ μ'`.

For `ν = μ' = μ` this gives the bound for doubling measures with positive doubling constant.
For the Fefferman–Stein weighted bound, take `ν = μ.withDensity w` and
`μ' = μ.withDensity (M_u w)`. If `ν = 0` the bound is immediate. Otherwise `μ ≪ μ'` and
interpolation applies.

## Main results

* `TauCeti.eLpNorm_uncenteredMaximalFunction_le_of_weakType`: the strong type bound.

## References

* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §1.4.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [TopologicalSpace F]
  [ContinuousENorm F] {μ ν μ' : Measure X} {A : ℝ≥0}

/-- The strong type bound `‖M_u f‖_{L^q(ν)} ≤ q / (q - 1) A ^ (1 / q) ‖f‖_{L^q(μ')}` for
`f ∈ L^q(μ')`. -/
private theorem eLpNorm_uncenteredMaximalFunction_le_of_weakType_of_memLp [OpensMeasurableSpace X]
    (hac : μ ≪ μ') (hweak : ∀ g : X → ℝ, MemLp g 1 μ' → ∀ c : ℝ≥0∞,
      c * ν {y | c < uncenteredMaximalFunction μ g y} ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ')
    {f : X → F} {q : ℝ} (hq : 1 < q) (hf : MemLp f (ENNReal.ofReal q) μ') :
    eLpNorm (uncenteredMaximalFunction μ f) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (q / (q - 1)) * (A : ℝ≥0∞) ^ q⁻¹ * eLpNorm f (ENNReal.ofReal q) μ' := by
  -- The Marcinkiewicz theorem applies to the real-valued `v = ‖f‖ₑ.toReal`, which agrees with `f`
  -- in norm `μ'`-almost everywhere, hence `μ`-almost everywhere.
  set v : X → ℝ := fun x => (‖f x‖ₑ).toReal
  have hfv : ∀ᵐ x ∂μ', ‖v x‖ₑ = ‖f x‖ₑ :=
    (hf.ae_enorm_lt_top (ENNReal.ofReal_pos.2 (zero_lt_one.trans hq)).ne').mono fun x hx => by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  have hvm : AEStronglyMeasurable v μ' :=
    hf.aestronglyMeasurable.eNorm.ennreal_toReal.aestronglyMeasurable
  have hv : MemLp v (ENNReal.ofReal q) μ' :=
    hf.congr_eNorm hvm (hfv.mono fun _ hx => hx.symm)
  have hT : uncenteredMaximalFunction μ v = uncenteredMaximalFunction μ f :=
    funext fun _ => uncenteredMaximalFunction_congr_ae (hac.ae_le hfv)
  have key := eLpNorm_le_mul_of_le_eLpNormEssSup_of_memLp (B := 1)
    (T := fun g : X → ℝ => uncenteredMaximalFunction μ g)
    (fun g h hg _ _ => .of_forall fun y =>
      uncenteredMaximalFunction_add_le (hg.aestronglyMeasurable.mono_ac hac).eNorm y)
    hweak (fun g _ _ => .of_forall fun y => by
      simpa using (uncenteredMaximalFunction_le_eLpNormEssSup μ g y).trans
        (eLpNormEssSup_mono_measure g hac)) hv
    (measurable_uncenteredMaximalFunction μ v).aemeasurable hq (.inr one_ne_zero)
  rwa [hT, eLpNorm_congr_eNorm_ae hvm hf.aestronglyMeasurable hfv, ENNReal.coe_one,
    ENNReal.one_rpow, mul_one] at key

/-- **The strong type bound of the uncentred maximal function from its weak type bound.** Let
`M_u` be the uncentred maximal function of `μ` on a pseudometric space with measurable open sets.
Assume `μ ≪ μ'` and suppose that for real-valued `g`

`c ν {M_u g > c} ≤ A ∫ ‖g‖ dμ'` for `g ∈ L¹(μ')`,

with a constant `A > 0`. Then for `1 < p < ∞`

`‖M_u f‖_{Lᵖ(ν)} ≤ A ^ (1 / p) p / (p - 1) ‖f‖_{Lᵖ(μ')}`.

No hypothesis is needed on `f`. -/
theorem eLpNorm_uncenteredMaximalFunction_le_of_weakType [OpensMeasurableSpace X] (hac : μ ≪ μ')
    (hA : A ≠ 0)
    (hweak : ∀ g : X → ℝ, MemLp g 1 μ' → ∀ c : ℝ≥0∞,
      c * ν {y | c < uncenteredMaximalFunction μ g y} ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ')
    (f : X → F) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (uncenteredMaximalFunction μ f) p ν ≤
      ENNReal.ofReal ((A : ℝ) ^ (1 / p.toReal) * (p.toReal / (p.toReal - 1))) *
        eLpNorm f p μ' := by
  have hq : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hp₀ : 0 < p.toReal := zero_lt_one.trans hq
  have hr : 0 < p.toReal / (p.toReal - 1) := div_pos hp₀ (sub_pos.2 hq)
  have hA₀ : 0 < (A : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hA)
  -- If `f ∉ Lᵖ(μ')`, the right-hand side is infinite.
  by_cases hfin : eLpNorm f p μ' = ∞
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hf : MemLp f (ENNReal.ofReal p.toReal) μ' := by
    rw [ENNReal.ofReal_toReal hp_top]
    exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2 (lt_top_iff_ne_top.2 hfin)
  have key := eLpNorm_uncenteredMaximalFunction_le_of_weakType_of_memLp hac hweak hq hf
  rwa [ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hA₀,
    ← ENNReal.ofReal_mul hr.le, mul_comm (_ / _), ← one_div] at key

end TauCeti
