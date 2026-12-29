/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.CompProd
import TauCeti.InformationTheory.RenyiDivergence.DataProcessing
import TauCeti.InformationTheory.RenyiDivergence.Prod
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# The chain bound for the Rényi divergence

Let `μ`, `ν` be σ-finite measures on `X` and `κ`, `η` finite kernels from `X` to `Y`. If the Rényi
divergence of order `α > 0` of `κ x` from `η x` is at most `c` for `μ`-almost every `x`, then the
divergence of the joint laws satisfies `D_α(μ ⊗ₘ κ ‖ ν ⊗ₘ η) ≤ D_α(μ ‖ ν) + c`. This is the
computation behind the adaptive composition of mechanisms in Rényi differential privacy.

If `X` is countable or `Y` is countably generated, then for `α > 1` and finite divergences the
Hellinger integral of the joint laws is the integral of `H_α(κ x, η x) ≤ exp ((α - 1) c)` with a
weight whose total is the Hellinger integral of `μ` and `ν` (`TauCeti.hellingerIntegral_compProd`).
For `α < 1` the inequality between the integrals reverses, and so does the division by `α - 1 < 0`.
Up to a null set, the weight vanishes where the bound on `D_α(κ x ‖ η x)` fails, since it contains a
positive power of the density of `μ`. The case of arbitrary spaces follows from that of a countably
generated `Y` by data processing along a map from `Y` to the Cantor space.

At order `2` the bound cannot be improved in general to `D_2(μ ‖ ν)` plus the `μ`-average of
`D_2(κ x ‖ η x)`, even for probability measures and Markov kernels. In the last example below,
`μ = ν` is a probability measure on two points, so the Hellinger integral of the joint laws is the
`μ`-average of `H_2(κ x, η x)`, and the logarithm is taken after averaging.

## Main statements

* `TauCeti.renyiDiv_compProd_le`: the chain bound, for σ-finite measures and finite kernels on
  arbitrary measurable spaces, and orders `α > 0`.

## References

* Ilya Mironov, *Rényi differential privacy*, CSF 2017, arXiv:1702.07476, version 3: Proposition 1,
  p. 4, and the computation in its proof. The source treats `α > 1` and probability laws with
  densities on the output spaces, with a bound for every `x`. Here every `α > 0`, σ-finite measures,
  finite kernels and a bound for `μ`-almost every `x` are allowed, and there is no hypothesis on the
  measurable spaces.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The chain bound `renyiDiv_compProd_le` when `X` is countable or `Y` is countably generated, so
that the Hellinger integral of the joint laws can be disintegrated. -/
private theorem renyiDiv_compProd_le_of_countableOrCountablyGenerated
    [MeasurableSpace.CountableOrCountablyGenerated X Y] {α : ℝ} (hα : 0 < α) (μ ν : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η]
    {c : ℝ≥0∞} (hc : ∀ᵐ x ∂μ, renyiDiv α (κ x) (η x) ≤ c) :
    renyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ renyiDiv α μ ν + c := by
  by_cases hD : renyiDiv α μ ν = ∞
  · rw [hD, top_add]
    exact le_top
  by_cases hctop : c = ∞
  · rw [hctop, add_top]
    exact le_top
  obtain ⟨hH0, hHtop⟩ := renyiDiv_ne_top_iff.mp hD
  let w : X → ℝ≥0∞ := fun x ↦ μ.rnDeriv (μ + ν) x ^ α * ν.rnDeriv (μ + ν) x ^ (1 - α)
  have hw : Measurable w := by fun_prop
  have hH : hellingerIntegral α μ ν = ∫⁻ x, w x ∂(μ + ν) := hellingerIntegral_def α μ ν
  have hJ : hellingerIntegral α (μ ⊗ₘ κ) (ν ⊗ₘ η) =
      ∫⁻ x, w x * hellingerIntegral α (κ x) (η x) ∂(μ + ν) :=
    hellingerIntegral_compProd α (Measure.absolutelyContinuous_self_add μ ν)
      (Measure.absolutelyContinuous_add_self μ ν) κ η
  -- The weight `w` vanishes where the density of `μ` does, so the bound holds where `w ≠ 0`.
  have hcw : ∀ᵐ x ∂(μ + ν), w x ≠ 0 → renyiDiv α (κ x) (η x) ≤ c := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ + ν) hc] with x hx hwx
    exact hx fun h ↦ hwx (by simp only [w, h, ENNReal.zero_rpow_of_pos hα, zero_mul])
  have hmono {f g : X → ℝ≥0∞} (hfg : ∀ x, renyiDiv α (κ x) (η x) ≤ c → f x ≤ g x) :
      ∫⁻ x, w x * f x ∂(μ + ν) ≤ ∫⁻ x, w x * g x ∂(μ + ν) := by
    refine lintegral_mono_ae (hcw.mono fun x hx ↦ ?_)
    rcases eq_or_ne (w x) 0 with hwx | hwx
    · rw [hwx, zero_mul, zero_mul]
    · grw [hfg x (hx hwx)]
  have hJ0 : hellingerIntegral α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≠ 0 := by
    rw [hJ, Ne, lintegral_eq_zero_iff (by fun_prop)]
    refine fun h ↦ hH0 (hH.trans ((lintegral_eq_zero_iff hw).mpr ?_))
    filter_upwards [h, hcw] with x hx hcx
    by_contra hwx
    exact mul_ne_zero hwx (renyiDiv_ne_top_iff.mp (ne_top_of_le_ne_top hctop (hcx hwx))).1 hx
  have hexp : ENNReal.ofReal (Real.exp ((α - 1) * (renyiDiv α μ ν + c).toReal)) =
      ENNReal.ofReal (Real.exp ((α - 1) * (renyiDiv α μ ν).toReal)) *
        ENNReal.ofReal (Real.exp ((α - 1) * c.toReal)) := by
    rw [ENNReal.toReal_add hD hctop, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rcases lt_trichotomy α 1 with hα1 | rfl | hα1
  · rw [renyiDiv_le_iff_of_lt_one hα1 (hellingerIntegral_compProd_ne_top hα.le hα1.le κ η hHtop)
      (ENNReal.add_ne_top.mpr ⟨hD, hctop⟩), hexp, hJ]
    grw [(renyiDiv_le_iff_of_lt_one hα1 hHtop hD).mp le_rfl, hH, ← lintegral_mul_const _ hw]
    exact hmono fun x ↦
      (renyiDiv_le_iff_of_lt_one hα1 (hellingerIntegral_lt_top hα.le hα1.le).ne hctop).mp
  · have : IsFiniteMeasure μ := ⟨(hellingerIntegral_one μ ν ▸ hHtop).lt_top⟩
    have : NeZero (μ ⊗ₘ κ) :=
      ⟨fun h ↦ hJ0 ((hellingerIntegral_eq_zero_iff_of_one_le le_rfl).mpr h)⟩
    rw [renyiDiv_one]
    exact zero_le
  · rw [renyiDiv_le_iff_of_one_lt hα1 hJ0 (ENNReal.add_ne_top.mpr ⟨hD, hctop⟩), hexp, hJ]
    grw [← (renyiDiv_le_iff_of_one_lt hα1 hH0 hD).mp le_rfl, hH, ← lintegral_mul_const _ hw]
    exact hmono fun x hx ↦ (renyiDiv_le_iff_of_one_lt hα1
      (renyiDiv_ne_top_iff.mp (ne_top_of_le_ne_top hctop hx)).1 hctop).mp hx

/-- **Chain bound** for the Rényi divergence of composition-products (Mironov, proof of
Proposition 1): for σ-finite measures `μ`, `ν` on `X`, finite kernels `κ`, `η` from `X` to `Y`, an
order `α > 0` and `c ∈ [0, ∞]`, if `D_α(κ x ‖ η x) ≤ c` for `μ`-almost every `x`, then
`D_α(μ ⊗ₘ κ ‖ ν ⊗ₘ η) ≤ D_α(μ ‖ ν) + c`. The measurable spaces `X` and `Y` are arbitrary. At `α = 1`
the statement concerns the conventional value of `renyiDiv`, which is `0` or `∞`, and not the
Kullback–Leibler divergence. -/
theorem renyiDiv_compProd_le {α : ℝ} (hα : 0 < α) (μ ν : Measure X) [SigmaFinite μ]
    [SigmaFinite ν] (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η] {c : ℝ≥0∞}
    (hc : ∀ᵐ x ∂μ, renyiDiv α (κ x) (η x) ≤ c) :
    renyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ renyiDiv α μ ν + c := by
  obtain ⟨r, hr, h⟩ := μ.exists_measurable_hellingerIntegral_compProd_map_eq ν κ η
  rw [← renyiDiv_eq_of_hellingerIntegral_eq (h α)]
  refine renyiDiv_compProd_le_of_countableOrCountablyGenerated hα μ ν _ _ (hc.mono fun x hx ↦ ?_)
  rw [Kernel.map_apply _ hr, Kernel.map_apply _ hr]
  exact (renyiDiv_map_le_of_nonneg hα.le _ _ hr.aemeasurable hr.aemeasurable).trans hx

/-! ### Examples -/

/-- The chain bound for probability measures and Markov kernels, with a bound on `D_α(κ x ‖ η x)`
for every `x`. -/
example {α : ℝ} (hα : 0 < α) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] {c : ℝ≥0∞}
    (hc : ∀ x, renyiDiv α (κ x) (η x) ≤ c) :
    renyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ renyiDiv α μ ν + c :=
  renyiDiv_compProd_le hα μ ν κ η (.of_forall hc)

/-- For probability measures `μ`, `ν` and constant kernels with values the probability measures `P`
and `Q`, the joint laws are products, and the chain bound with `c = D_α(P ‖ Q)` is an equality. The
equality holds for every real `α`. -/
example (α : ℝ) (μ ν : Measure X) (P Q : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    renyiDiv α (μ ⊗ₘ Kernel.const X P) (ν ⊗ₘ Kernel.const X Q) =
      renyiDiv α μ ν + renyiDiv α P Q := by
  rw [Measure.compProd_const, Measure.compProd_const, renyiDiv_prod]

/-- At order `2`, the average of the divergences of the kernels does not bound the divergence of the
joint laws. Let `μ` be uniform on two points, and let `P` and `Q` be probability measures with
`H_2(P, Q) = 4/3`, as for the laws on two points with masses `(1/2, 1/2)` and `(1/4, 3/4)`. Let both
kernels be `P` at `false`, and let them be `P` and `Q` at `true`. The Hellinger integral of order
`2` of the joint laws is `(1 + 4/3) / 2 = 7/6`, and `log (4/3) / 2 < log (7/6)`. -/
example (μ : Measure Bool) [IsProbabilityMeasure μ] (hμ : ∀ b, μ {b} = 2⁻¹) (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : hellingerIntegral 2 P Q = ENNReal.ofReal (4 / 3)) :
    (renyiDiv 2 P Q).toReal / 2 < (renyiDiv 2 (μ ⊗ₘ Kernel.const Bool P)
      (μ ⊗ₘ Kernel.piecewise (measurableSet_singleton true) (Kernel.const Bool Q)
        (Kernel.const Bool P))).toReal := by
  have hJ : hellingerIntegral 2 (μ ⊗ₘ Kernel.const Bool P)
      (μ ⊗ₘ Kernel.piecewise (measurableSet_singleton true) (Kernel.const Bool Q)
        (Kernel.const Bool P)) = ENNReal.ofReal (4 / 3) * 2⁻¹ + 2⁻¹ := by
    rw [hellingerIntegral_compProd_right, lintegral_fintype]
    simp [Kernel.piecewise_apply, hμ, hPQ]
  have hval : (ENNReal.ofReal (4 / 3) * 2⁻¹ + 2⁻¹).toReal = 7 / 6 := by
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [toReal_renyiDiv zero_le_two, toReal_renyiDiv zero_le_two, hJ, hval, hPQ,
    ENNReal.toReal_ofReal (by norm_num)]
  have h : Real.log (4 / 3) < 2 * Real.log (7 / 6) := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end TauCeti
