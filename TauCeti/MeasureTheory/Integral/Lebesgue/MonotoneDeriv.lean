/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Lebesgue integrals of the derivative of a monotone function

A monotone function `f : ℝ → ℝ` is differentiable almost everywhere, and Mathlib bounds the
integral of its derivative over an interval by the increment of `f`
(`MonotoneOn.intervalIntegral_deriv_mem_uIcc`). This file records two consequences on unbounded
domains, for `f` bounded below by `c`:

* `Monotone.setLIntegral_Iic_deriv_le`: `∫_{(-∞, v]} f' ≤ f(v) - c`;
* `Monotone.lintegral_exp_mul_deriv_le`: for `η > 0`,
  `∫ e ^ (-η u) f'(u) du ≤ η ∫ e ^ (-η u) (f(u) - c) du`.

The second one is an integration by parts in which the boundary terms and any singular part of
the distributional derivative only help. It follows from the first by writing
`e ^ (-η u) = η ∫_u^∞ e ^ (-η v) dv` and exchanging the order of integration.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

variable {f : ℝ → ℝ} {c : ℝ}

/-- For a monotone `f` bounded below by `c`, the integral of `f'` over `(-∞, v]` is at most
`f(v) - c`. -/
theorem Monotone.setLIntegral_Iic_deriv_le (hf : Monotone f) (hc : ∀ u, c ≤ f u) (v : ℝ) :
    ∫⁻ u in Iic v, ENNReal.ofReal (deriv f u) ≤ ENNReal.ofReal (f v - c) := by
  have hU : Iic v = ⋃ n : ℕ, Ioc (v - n) v := by
    ext u
    simp only [mem_Iic, mem_iUnion, mem_Ioc]
    refine ⟨fun hu ↦ ?_, fun ⟨n, hn⟩ ↦ hn.2⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (v - u)
    exact ⟨n, by linarith, hu⟩
  rw [hU, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun m n hmn ↦
    Ioc_subset_Ioc (by gcongr) le_rfl)]
  refine iSup_le fun n ↦ ?_
  have hmono : MonotoneOn f (uIcc (v - n) v) := hf.monotoneOn _
  have hle : v - n ≤ v := by linarith [n.cast_nonneg (α := ℝ)]
  rw [← ofReal_integral_eq_lintegral_ofReal hmono.intervalIntegrable_deriv.1
    (Eventually.of_forall fun u ↦ hf.deriv_nonneg), ← intervalIntegral.integral_of_le hle]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hmono.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.2 (hf hle))] at this
  linarith [this.2, hc (v - n)]

/-- **Exponentially weighted integrals of the derivative of a monotone function.** For a monotone
`f` bounded below by `c` and `η > 0`, `∫ e ^ (-η u) f'(u) du ≤ η ∫ e ^ (-η u) (f(u) - c) du`. -/
theorem Monotone.lintegral_exp_mul_deriv_le (hf : Monotone f) (hc : ∀ u, c ≤ f u) {η : ℝ}
    (hη : 0 < η) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (-η * u) * deriv f u) ≤
      ENNReal.ofReal η * ∫⁻ u, ENNReal.ofReal (Real.exp (-η * u) * (f u - c)) := by
  set g : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (η * Real.exp (-η * v))
  have hg : Measurable g := by fun_prop
  -- `e ^ (-η u) = ∫_u^∞ η e ^ (-η v) dv`
  have hexp (u : ℝ) : ENNReal.ofReal (Real.exp (-η * u)) = ∫⁻ v in Ioi u, g v := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hη) u).const_mul η)
      (Eventually.of_forall fun v ↦ by positivity), integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.2 hη)]
    congr 1
    field_simp
  -- exchange the order of integration in `∫∫_{u < v} f'(u) g(v) dv du`
  set K : ℝ → ℝ → ℝ≥0∞ := fun u v ↦ if u < v then ENNReal.ofReal (deriv f u) * g v else 0
  have hK : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((measurable_deriv f).comp measurable_fst).ennreal_ofReal.mul (hg.comp measurable_snd))
      measurable_const
  have hrow (u : ℝ) : ∫⁻ v, K u v = ENNReal.ofReal (deriv f u) * ∫⁻ v in Ioi u, g v := by
    rw [← lintegral_const_mul _ hg, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun v ↦ ?_
    by_cases huv : u < v <;> simp [K, huv]
  have hcol (v : ℝ) : ∫⁻ u, K u v = (∫⁻ u in Iio v, ENNReal.ofReal (deriv f u)) * g v := by
    rw [← lintegral_mul_const _ (measurable_deriv f).ennreal_ofReal,
      ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun u ↦ ?_
    by_cases huv : u < v <;> simp [K, huv]
  calc ∫⁻ u, ENNReal.ofReal (Real.exp (-η * u) * deriv f u)
      = ∫⁻ u, ∫⁻ v, K u v := by
        refine lintegral_congr fun u ↦ ?_
        rw [hrow, ← hexp, mul_comm, ENNReal.ofReal_mul hf.deriv_nonneg]
    _ = ∫⁻ v, ∫⁻ u, K u v := lintegral_lintegral_swap hK.aemeasurable
    _ ≤ ∫⁻ v, ENNReal.ofReal (f v - c) * g v := by
        refine lintegral_mono fun v ↦ ?_
        rw [hcol]
        gcongr
        exact (lintegral_mono_set Iio_subset_Iic_self).trans (hf.setLIntegral_Iic_deriv_le hc v)
    _ = ENNReal.ofReal η * ∫⁻ u, ENNReal.ofReal (Real.exp (-η * u) * (f u - c)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun v ↦ ?_
        rw [← ENNReal.ofReal_mul (sub_nonneg.2 (hc v)), ← ENNReal.ofReal_mul hη.le]
        congr 1
        ring
