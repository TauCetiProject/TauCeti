/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.Weighted
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.BoundedVariation.Weighted.Interval
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.MeasureTheory.Covering.EssentialBoundary.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# The lower semicontinuity of the Gaussian perimeter can be strict

On the line, let `U_k = (−1, 1) ∪ (1 + 1/(k + 2), 2)` (`U k`). The sets `U_k` converge to `(−1, 2)`
in `L¹(γ)` (`tendsto_gaussianReal_symmDiff_U`), and their Gaussian perimeters, the sums of `φ` over
the four endpoints (`gaussianPerimeter_U`), converge to `3 φ(1) + φ(2) ≈ 0.779903`
(`tendsto_gaussianPerimeter_U`,
`abs_three_mul_gaussianPDFReal_one_add_gaussianPDFReal_two_sub_lt`), while
`P_γ((−1, 2)) = φ(1) + φ(2) ≈ 0.295962` (`gaussianPerimeter_Ioo_neg_one_two`,
`abs_gaussianPDFReal_one_add_gaussianPDFReal_two_sub_lt`). So the inequality
`P_γ(U) ≤ liminf P_γ(U_k)` of lower semicontinuity can be strict
(`gaussianPerimeter_Ioo_neg_one_two_lt`): the two boundary points `1` and `1 + 1/(k + 2)` merge in
the limit into a point of density one.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology symmDiff

namespace TauCeti.Examples.GaussianStrictLsc

open TauCeti TauCeti.Real

/-- The sets `U_k = (−1, 1) ∪ (1 + 1/(k + 2), 2)`. -/
def U (k : ℕ) : Set ℝ :=
  Ioo (-1) 1 ∪ Ioo (1 + 1 / ((k : ℝ) + 2)) 2

theorem U_def (k : ℕ) : U k = Ioo (-1) 1 ∪ Ioo (1 + 1 / ((k : ℝ) + 2)) 2 :=
  (rfl)

private theorem one_lt_endpoint (k : ℕ) : (1 : ℝ) < 1 + 1 / ((k : ℝ) + 2) := by
  have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  linarith

private theorem endpoint_lt_two (k : ℕ) : 1 + 1 / ((k : ℝ) + 2) < 2 := by
  have : 1 / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  linarith

/-- **`P_γ(U_k) = φ(−1) + φ(1) + φ(1 + 1/(k + 2)) + φ(2)`**: the essential boundary of `U_k` is
its four endpoints. -/
theorem gaussianPerimeter_U (k : ℕ) :
    gaussianPerimeter (U k) =
      ENNReal.ofReal (gaussianPDFReal 0 1 (-1)) + ENNReal.ofReal (gaussianPDFReal 0 1 1) +
        ENNReal.ofReal (gaussianPDFReal 0 1 (1 + 1 / ((k : ℝ) + 2))) +
          ENNReal.ofReal (gaussianPDFReal 0 1 2) := by
  have h1 := one_lt_endpoint k
  have h2 := endpoint_lt_two k
  rw [U_def, gaussianPerimeter_eq_tsum_essentialBoundary
      (measurableSet_Ioo.union measurableSet_Ioo).nullMeasurableSet,
    essentialBoundary_Ioo_union_Ioo (by norm_num) h1 h2,
    show ({-1, 1, 1 + 1 / ((k : ℝ) + 2), 2} : Set ℝ) =
      (({-1, 1, 1 + 1 / ((k : ℝ) + 2), 2} : Finset ℝ) : Set ℝ) by simp,
    Finset.tsum_subtype' _ fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨by norm_num, ?_, by norm_num⟩
      linarith),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1.ne, by norm_num⟩),
    Finset.sum_pair h2.ne]
  simp only [add_assoc]

private theorem tendsto_one_div_add_two :
    Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
  refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
    fun k => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- `P_γ((−1, 2)) = φ(1) + φ(2)`. -/
theorem gaussianPerimeter_Ioo_neg_one_two :
    gaussianPerimeter (Ioo (-1 : ℝ) 2) =
      ENNReal.ofReal (gaussianPDFReal 0 1 1 + gaussianPDFReal 0 1 2) := by
  rw [gaussianPerimeter_def, weightedPerimeter_Ioo contDiff_gaussianWeight (by norm_num),
    exp_neg_gaussianWeight, exp_neg_gaussianWeight, ← Probability.gaussianPDFReal_zero_neg,
    ENNReal.ofReal_add (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)]
  norm_num

/-- **The perimeters converge to `3 φ(1) + φ(2)`.** -/
theorem tendsto_gaussianPerimeter_U :
    Tendsto (fun k => gaussianPerimeter (U k)) atTop
      (𝓝 (ENNReal.ofReal (3 * gaussianPDFReal 0 1 1 + gaussianPDFReal 0 1 2))) := by
  simp_rw [gaussianPerimeter_U]
  have hc : Tendsto (fun k : ℕ => 1 + 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_two.const_add (1 : ℝ)
  have hcont : Continuous (gaussianPDFReal 0 1) :=
    (Probability.contDiff_gaussianPDFReal 0 1 (n := 0)).continuous
  have hφ := ((ENNReal.continuous_ofReal.comp hcont).tendsto 1).comp hc
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (gaussianPDFReal 0 1 (-1)) +
      ENNReal.ofReal (gaussianPDFReal 0 1 1) +
        ENNReal.ofReal (gaussianPDFReal 0 1 (1 + 1 / ((k : ℝ) + 2))) +
          ENNReal.ofReal (gaussianPDFReal 0 1 2)) atTop
      (𝓝 (ENNReal.ofReal (gaussianPDFReal 0 1 (-1)) + ENNReal.ofReal (gaussianPDFReal 0 1 1) +
        ENNReal.ofReal (gaussianPDFReal 0 1 1) + ENNReal.ofReal (gaussianPDFReal 0 1 2))) :=
    (tendsto_const_nhds.add hφ).add tendsto_const_nhds
  convert hlim using 2
  have h0 := gaussianPDFReal_nonneg 0 1 1
  have h2 := gaussianPDFReal_nonneg 0 1 2
  rw [Probability.gaussianPDFReal_zero_neg, ← ENNReal.ofReal_add h0 h0,
    ← ENNReal.ofReal_add (by positivity) h0, ← ENNReal.ofReal_add (by positivity) h2]
  ring_nf

/-- **`U_k → (−1, 2)` in `L¹(γ)`**: the symmetric difference is `[1, 1 + 1/(k + 2)]`. -/
theorem tendsto_gaussianReal_symmDiff_U :
    Tendsto (fun k => gaussianReal 0 1 (U k ∆ Ioo (-1) 2)) atTop (𝓝 0) := by
  have hsub : ∀ k, U k ∆ Ioo (-1) 2 ⊆ Icc 1 (1 + 1 / ((k : ℝ) + 2)) := fun k x hx => by
    have h1 := one_lt_endpoint k
    rcases hx with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
    · exact absurd (by rcases hx with hx | hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        hx'
    · simp only [U_def, mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hx'
      refine ⟨?_, ?_⟩
      · rcases hx'.1 with h | h
        · linarith [hx.1]
        · exact h
      · rcases hx'.2 with h | h
        · exact h
        · linarith [hx.2]
  -- `γ([1, 1 + δ]) ≤ (2π)^{-1/2} δ`.
  have hle : ∀ k : ℕ, gaussianReal 0 1 (U k ∆ Ioo (-1) 2) ≤
      ENNReal.ofReal (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
        ENNReal.ofReal (1 / ((k : ℝ) + 2)) := fun k => by
    calc gaussianReal 0 1 (U k ∆ Ioo (-1) 2)
        ≤ gaussianReal 0 1 (Icc 1 (1 + 1 / ((k : ℝ) + 2))) := measure_mono (hsub k)
      _ = ∫⁻ x in Icc 1 (1 + 1 / ((k : ℝ) + 2)), gaussianPDF 0 1 x :=
          gaussianReal_apply 0 one_ne_zero _
      _ ≤ ∫⁻ _ in Icc 1 (1 + 1 / ((k : ℝ) + 2)),
            ENNReal.ofReal (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ :=
          lintegral_mono fun x => Probability.gaussianPDF_le 0 1 x
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left]
  have hδ : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_two
  have hC := ENNReal.Tendsto.const_mul
    (a := ENNReal.ofReal (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹) hδ (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hC
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC (fun _ => zero_le) hle

/-- **The inequality of lower semicontinuity is strict here**: `P_γ((−1, 2)) = φ(1) + φ(2)` is
smaller than the limit `3 φ(1) + φ(2)` of `P_γ(U_k)`. -/
theorem gaussianPerimeter_Ioo_neg_one_two_lt :
    gaussianPerimeter (Ioo (-1 : ℝ) 2) <
      ENNReal.ofReal (3 * gaussianPDFReal 0 1 1 + gaussianPDFReal 0 1 2) := by
  have h1 := ProbabilityTheory.gaussianPDFReal_pos 0 1 1 one_ne_zero
  have h2 := ProbabilityTheory.gaussianPDFReal_pos 0 1 2 one_ne_zero
  rw [gaussianPerimeter_Ioo_neg_one_two, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith

/-- `φ(1) ≈ 0.24197073`, from the decimal bounds on `(2π)^{-1/2}` and `e^{-1/2}`. -/
private theorem gaussianPDFReal_one_mem_Ioo :
    gaussianPDFReal 0 1 1 ∈ Ioo 0.24197072 0.24197074 := by
  rw [Probability.gaussianPDFReal_zero_one]
  have h1 := Real.inv_sqrt_two_mul_pi_gt_d8
  have h2 := Real.inv_sqrt_two_mul_pi_lt_d8
  have h3 := Real.exp_neg_half_gt_d8
  have h4 := Real.exp_neg_half_lt_d8
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> nlinarith

/-- `φ(2) ≈ 0.05399097`, from the decimal bounds on `(2π)^{-1/2}` and `e^{-1/2}`. -/
private theorem gaussianPDFReal_two_mem_Ioo :
    gaussianPDFReal 0 1 2 ∈ Ioo 0.05399096 0.05399098 := by
  rw [Probability.gaussianPDFReal_zero_one]
  have hsq : Real.exp (-(2 ^ 2 / 2)) = Real.exp (-(1 / 2)) ^ 4 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [hsq]
  have h1 := Real.inv_sqrt_two_mul_pi_gt_d8
  have h2 := Real.inv_sqrt_two_mul_pi_lt_d8
  have h3 := Real.exp_neg_half_gt_d8
  have h4 := Real.exp_neg_half_lt_d8
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> nlinarith [pow_lt_pow_left₀ h3 (by norm_num) (four_ne_zero),
    pow_lt_pow_left₀ h4 (Real.exp_pos _).le (four_ne_zero)]

/-- `3 φ(1) + φ(2) ≈ 0.779903`, to within `5 · 10⁻⁷`. -/
theorem abs_three_mul_gaussianPDFReal_one_add_gaussianPDFReal_two_sub_lt :
    |3 * gaussianPDFReal 0 1 1 + gaussianPDFReal 0 1 2 - 0.779903| < 5e-7 := by
  obtain ⟨h1, h1'⟩ := gaussianPDFReal_one_mem_Ioo
  obtain ⟨h2, h2'⟩ := gaussianPDFReal_two_mem_Ioo
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- `φ(1) + φ(2) ≈ 0.295962`, to within `5 · 10⁻⁷`. -/
theorem abs_gaussianPDFReal_one_add_gaussianPDFReal_two_sub_lt :
    |gaussianPDFReal 0 1 1 + gaussianPDFReal 0 1 2 - 0.295962| < 5e-7 := by
  obtain ⟨h1, h1'⟩ := gaussianPDFReal_one_mem_Ioo
  obtain ⟨h2, h2'⟩ := gaussianPDFReal_two_mem_Ioo
  rw [abs_sub_lt_iff]
  constructor <;> linarith

end TauCeti.Examples.GaussianStrictLsc
