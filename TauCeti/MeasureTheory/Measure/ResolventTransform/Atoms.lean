/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Atoms from the resolvent transform

For a finite measure on the real line, multiplying the imaginary part of its resolvent
transform by `η` and approaching `a` vertically from above recovers the mass of `{a}`.
This detects atoms, including atoms at endpoints when using Stieltjes inversion. The same
rescaled transform also bounds the mass of a closed ball around `a`.

We use Mathlib's `MeasureTheory.resolventTransform`, with sign `(x - z)⁻¹`, not
`(z - x)⁻¹`. No moment assumptions are needed.

## References

* Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*, §2.4.1,
  for the Stieltjes transform and its inversion (Theorem 2.4.3).
-/

public section

noncomputable section

open MeasureTheory Filter Complex Metric Set
open scoped Topology

namespace Real

/-- The rescaled Poisson kernels converge pointwise to the indicator of the singleton
at their center as the height tends to zero from above. -/
theorem tendsto_sq_div_sq_add_sq_indicator (a x : ℝ) :
    Tendsto (fun η : ℝ => η ^ 2 / ((x - a) ^ 2 + η ^ 2)) (𝓝[>] 0)
      (𝓝 (Set.indicator {a} (fun _ : ℝ => (1 : ℝ)) x)) := by
  by_cases hx : x = a
  · subst x
    simp only [Set.indicator_of_mem (Set.mem_singleton a), sub_self, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (div_self (pow_ne_zero 2 (ne_of_gt hη))).symm
  · have hxa : x ∉ ({a} : Set ℝ) := by simpa using hx
    rw [Set.indicator_of_notMem hxa]
    have hden : (x - a) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
      simpa using pow_ne_zero 2 (sub_ne_zero.mpr hx)
    have ht : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div] using!
      (ht.pow 2).div (tendsto_const_nhds.add (ht.pow 2)) hden

/-- The rescaled Poisson kernels converge pointwise to `1` as the height tends to infinity. -/
theorem tendsto_sq_div_sq_add_sq_atTop (x : ℝ) :
    Tendsto (fun η : ℝ ↦ η ^ 2 / (x ^ 2 + η ^ 2)) atTop (𝓝 1) := by
  have hd : Tendsto (fun η : ℝ ↦ x ^ 2 + η ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h : Tendsto (fun η : ℝ ↦ 1 - x ^ 2 / (x ^ 2 + η ^ 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := x ^ 2)).div_atTop hd)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  have : 0 < x ^ 2 + η ^ 2 := by positivity
  field_simp
  ring

end Real

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The rescaled imaginary transform is an integral of kernels taking values in `[0,1]`. -/
theorem mul_im_resolventTransform {a η : ℝ} :
    η * (resolventTransform μ ((a : ℂ) + η * I)).im =
      ∫ x, η ^ 2 / ((x - a) ^ 2 + η ^ 2) ∂μ := by
  rw [im_resolventTransform, ← integral_const_mul]
  congr 1
  ext x
  simp [sq, mul_div_assoc]

/-- At a nonzero height, integrating the kernel complementary to the rescaled Poisson kernel
gives the total mass minus the rescaled imaginary part of the resolvent transform. -/
theorem integral_sq_div_sq_add_sq_eq_sub_mul_im_resolventTransform {η : ℝ} (hη : η ≠ 0) :
    (∫ x, x ^ 2 / (x ^ 2 + η ^ 2) ∂μ) =
      μ.real univ - η * (resolventTransform μ (η * I)).im := by
  have hpos (x : ℝ) : 0 < x ^ 2 + η ^ 2 := by positivity
  have hint : Integrable (fun x : ℝ ↦ η ^ 2 / (x ^ 2 + η ^ 2)) μ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity), div_le_one (hpos x)]
      exact le_add_of_nonneg_left (sq_nonneg x))
  have hkernel (x : ℝ) : x ^ 2 / (x ^ 2 + η ^ 2) = 1 - η ^ 2 / (x ^ 2 + η ^ 2) := by
    apply eq_sub_of_add_eq
    rw [← add_div, div_self (hpos x).ne']
  have him : η * (resolventTransform μ (η * I)).im = ∫ x, η ^ 2 / (x ^ 2 + η ^ 2) ∂μ := by
    simpa using (mul_im_resolventTransform (μ := μ) (a := 0) (η := η))
  rw [integral_congr_ae (ae_of_all μ hkernel), integral_sub (integrable_const _) hint,
    integral_const, smul_eq_mul, mul_one, him]

/-- For a finite measure, the mass in a closed ball of radius `η > 0` is bounded by twice `η`
times the imaginary transform at height `η` over the center. -/
theorem measureReal_closedBall_le_two_mul_mul_im_resolventTransform
    (x : ℝ) {η : ℝ} (hη : 0 < η) :
    μ.real (closedBall x η) ≤ 2 * η * (resolventTransform μ (x + η * I)).im := by
  let k := fun t : ℝ ↦ η ^ 2 / ((t - x) ^ 2 + η ^ 2)
  have hnonneg (t : ℝ) : 0 ≤ k t := by
    dsimp only [k]
    positivity
  have hcont : Continuous k := continuous_const.div (by fun_prop) fun _ ↦ by positivity
  have hint : Integrable k μ := Integrable.of_bound hcont.aestronglyMeasurable 1
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (hnonneg t)]
      exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (sq_nonneg _)))
  have hsub : closedBall x η ⊆ {t | 1 / 2 ≤ k t} := by
    intro t ht
    have ht' : |t - x| ≤ η := by simpa [Real.dist_eq] using ht
    simp only [mem_ofPred_eq, k]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (t - x), pow_le_pow_left₀ (abs_nonneg _) ht' 2]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnonneg) hint (1 / 2)
  rw [← mul_im_resolventTransform] at hmarkov
  linarith [measureReal_mono (μ := μ) hsub]

/-- **Atom recovery for the Stieltjes transform.** Approaching `a` vertically from the upper
half-plane, `η Im m(a + iη)` tends to the mass of `{a}`. The mass is real-valued since `μ`
is finite. -/
theorem tendsto_mul_im_resolventTransform (a : ℝ) :
    Tendsto (fun η : ℝ => η * (resolventTransform μ ((a : ℂ) + η * I)).im)
      (𝓝[>] 0) (𝓝 (μ.real {a})) := by
  have hlim : Tendsto (fun η : ℝ => ∫ x, η ^ 2 / ((x - a) ^ 2 + η ^ 2) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, Set.indicator {a} (fun _ : ℝ => (1 : ℝ)) x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun η =>
        (by fun_prop : Measurable (fun x : ℝ => η ^ 2 / ((x - a) ^ 2 + η ^ 2))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hpos : 0 < η := hη
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact (div_le_one (by positivity : 0 < (x - a) ^ 2 + η ^ 2)).2
          (by nlinarith [sq_nonneg (x - a)])
    · exact integrable_const 1
    · exact ae_of_all _ (Real.tendsto_sq_div_sq_add_sq_indicator a)
  have heq : (∫ x, Set.indicator {a} (fun _ : ℝ => (1 : ℝ)) x ∂μ) = μ.real {a} := by
    exact integral_indicator_one (measurableSet_singleton a)
  rw [heq] at hlim
  simpa only [mul_im_resolventTransform] using hlim

/-- If the imaginary transform is bounded above as the height tends to zero over `a`,
then the finite measure has no atom at `a`. -/
theorem ae_ne_of_im_resolventTransform_le {a C : ℝ}
    (h : ∀ᶠ η : ℝ in 𝓝[>] 0, (resolventTransform μ ((a : ℂ) + η * I)).im ≤ C) :
    ∀ᵐ x ∂μ, x ≠ a := by
  have hupper : ∀ᶠ η : ℝ in 𝓝[>] 0,
      η * (resolventTransform μ ((a : ℂ) + η * I)).im ≤ η * C := by
    filter_upwards [self_mem_nhdsWithin, h] with η hη hηC
    exact mul_le_mul_of_nonneg_left hηC (le_of_lt hη)
  have hC : Tendsto (fun η : ℝ ↦ η * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const C
  have hzero : μ.real {a} = 0 := le_antisymm
    (le_of_tendsto_of_tendsto (tendsto_mul_im_resolventTransform a) hC hupper) (by positivity)
  have hnull : μ {a} = 0 := (measureReal_eq_zero_iff (by finiteness)).mp hzero
  exact ae_iff.mpr (by simpa using hnull)

end MeasureTheory
