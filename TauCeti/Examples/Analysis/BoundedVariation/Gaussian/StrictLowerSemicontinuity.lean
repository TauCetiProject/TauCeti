/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.Weighted
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.BoundedVariation.Weighted.Interval
import TauCeti.MeasureTheory.Covering.EssentialBoundary.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.DecimalBounds
import TauCeti.Probability.Distributions.Gaussian.SmallBall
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
    simp only [mem_symmDiff, U_def, mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hx
    rcases hx with ⟨hx | hx, h | h⟩ | ⟨hx, hx'⟩
    · linarith [hx.1]
    · linarith [hx.2]
    · linarith [hx.1]
    · linarith [hx.2]
    · refine ⟨?_, ?_⟩
      · rcases hx'.1 with h | h
        · linarith [hx.1]
        · exact h
      · rcases hx'.2 with h | h
        · exact h
        · linarith [hx.2]
  -- `γ([1, 1 + δ]) ≤ δ / √(2π)`.
  have hle : ∀ k : ℕ, gaussianReal 0 1 (U k ∆ Ioo (-1) 2) ≤
      ENNReal.ofReal (1 / ((k : ℝ) + 2) / √(2 * Real.pi * ((1 : NNReal) : ℝ))) := fun k =>
    (measure_mono (hsub k)).trans <| by
      simpa only [add_sub_cancel_left] using
        Probability.gaussianReal_Icc_le 0 one_ne_zero 1 (1 + 1 / ((k : ℝ) + 2))
  have hδ : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 2) /
      √(2 * Real.pi * ((1 : NNReal) : ℝ)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero, ← zero_div (√(2 * Real.pi * ((1 : NNReal) : ℝ)))]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_one_div_add_two.div_const _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun _ => zero_le) hle

/-- **The inequality of lower semicontinuity is strict here**: `P_γ((−1, 2)) = φ(1) + φ(2)` is
smaller than the limit `3 φ(1) + φ(2)` of `P_γ(U_k)`. -/
theorem gaussianPerimeter_Ioo_neg_one_two_lt :
    gaussianPerimeter (Ioo (-1 : ℝ) 2) <
      ENNReal.ofReal (3 * gaussianPDFReal 0 1 1 + gaussianPDFReal 0 1 2) := by
  have h1 := ProbabilityTheory.gaussianPDFReal_pos 0 1 1 one_ne_zero
  have h2 := ProbabilityTheory.gaussianPDFReal_pos 0 1 2 one_ne_zero
  rw [gaussianPerimeter_Ioo_neg_one_two, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith

/-- `3 φ(1) + φ(2) ≈ 0.779903`, to within `5 · 10⁻⁷`. -/
theorem abs_three_mul_gaussianPDFReal_one_add_gaussianPDFReal_two_sub_lt :
    |3 * gaussianPDFReal 0 1 1 + gaussianPDFReal 0 1 2 - 0.779903| < 5e-7 := by
  obtain ⟨h1, h1'⟩ := Probability.gaussianPDFReal_zero_one_one_mem_Ioo
  obtain ⟨h2, h2'⟩ := Probability.gaussianPDFReal_zero_one_two_mem_Ioo
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- `φ(1) + φ(2) ≈ 0.295962`, to within `5 · 10⁻⁷`. -/
theorem abs_gaussianPDFReal_one_add_gaussianPDFReal_two_sub_lt :
    |gaussianPDFReal 0 1 1 + gaussianPDFReal 0 1 2 - 0.295962| < 5e-7 := by
  obtain ⟨h1, h1'⟩ := Probability.gaussianPDFReal_zero_one_one_mem_Ioo
  obtain ⟨h2, h2'⟩ := Probability.gaussianPDFReal_zero_one_two_mem_Ioo
  rw [abs_sub_lt_iff]
  constructor <;> linarith

end TauCeti.Examples.GaussianStrictLsc
