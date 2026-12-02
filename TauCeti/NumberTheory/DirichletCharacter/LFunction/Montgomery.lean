/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.BoundedOverlap

/-!
# Critical-line windows in Montgomery's zero detector

When the mollifier stays small in a window, a large integral of the mollified `L`-function
forces a large fourth moment of the `L`-function there. Charge each point of the critical
line according to its window multiplicity. This allows repeated zero ordinates to be counted
without extracting a separated subsequence first.

This is the fourth-moment step for class (III) of the proof of Théorème 20 in E. Bombieri,
[*Le grand crible dans la théorie analytique des nombres*](https://www.numdam.org/item/AST_1987__18__1_0/),
§10, pp. 78–80. It does not assert a global fourth-moment estimate.
-/

public section

open Complex Finset MeasureTheory Set
open scoped ENNReal NNReal

namespace DirichletCharacter

/-- Count critical-line windows with large mollified `L¹` mass in terms of the fourth moment of
`L`. Each window has radius `R`, its center lies in `[-T,T]`, and the windows overlap at most `K`
times. The mollifier `M` is bounded by `A` in these windows. Indices may repeat an ordinate,
so a local count including analytic multiplicities can be used to bound `K`. -/
theorem card_mul_pow_four_le_of_mollifier_windows {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {ι : Type*} (s : Finset ι) (height : ι → ℝ)
    {T : ℝ} (R A c : ℝ≥0) (K : ℕ) (M : ℂ → ℂ)
    (hT : ∀ i ∈ s, height i ∈ Icc (-T) T)
    (hK : ∀ t : ℝ, {i ∈ (s : Set ι) | t ∈ Ioc (height i - R) (height i + R)}.ncard ≤ K)
    (hM : ∀ i ∈ s, ∀ t ∈ Ioc (height i - R) (height i + R), ‖M (1 / 2 + t * I)‖ ≤ A)
    (hc : ∀ i ∈ s, (c : ℝ) ≤ ∫ t in Ioc (height i - R) (height i + R),
      ‖χ.LFunction (1 / 2 + t * I) * M (1 / 2 + t * I)‖) :
    (s.card : ℝ) * (c : ℝ) ^ 4 ≤ (A : ℝ) ^ 4 * (2 * (R : ℝ)) ^ 3 * K *
      ∫ t in Icc (-T - R) (T + R), ‖χ.LFunction (1 / 2 + t * I)‖ ^ 4 := by
  let f (t : ℝ) := χ.LFunction (1 / 2 + t * I)
  let W (i : ι) := Ioc (height i - (R : ℝ)) (height i + R)
  let U := Icc (-T - (R : ℝ)) (T + R)
  have hW (i : ι) (hi : i ∈ s) : W i ⊆ U := fun t ht ↦
    ⟨by linarith [(hT i hi).1, ht.1], by linarith [(hT i hi).2, ht.2]⟩
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have ht : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num [Complex.add_re, Complex.mul_re] at hre
    have hline : ContinuousAt (fun u : ℝ ↦ (1 / 2 : ℂ) + u * I) t := by fun_prop
    exact ContinuousAt.comp (f := fun u : ℝ ↦ (1 / 2 : ℂ) + u * I) (g := χ.LFunction)
      (χ.differentiableAt_LFunction _ (.inl ht)).continuousAt hline
  have hf : MemLp f 4 (volume.restrict U) :=
    hcont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc
      Subset.rfl 4
  have hw (i : ι) (hi : i ∈ s) : (volume.restrict U) (W i) ≤ (↑(2 * R) : ℝ≥0∞) := by
    have hlen : height i + R - (height i - R) = (↑(2 * R) : ℝ) := by push_cast; ring
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr (hW i hi), Real.volume_Ioc,
      hlen, ENNReal.ofReal_coe_nnreal]
  have hsum := sum_pow_setIntegral_norm_le_of_card_filter_le (n := 3) hf s W
    (fun _ _ ↦ measurableSet_Ioc) (2 * R) hw K (.of_forall fun t ↦ by
      simpa only [← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_coe, W] using hK t)
  have hm (i : ι) (hi : i ∈ s) : (c : ℝ) ≤ A * ∫ t in W i, ‖f t‖ := by
    refine (hc i hi).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      ((hcont.norm.integrableOn_Ioc).const_mul _) ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
      simpa only [f, norm_mul, mul_comm (A : ℝ)] using
        mul_le_mul_of_nonneg_left (hM i hi t ht) (norm_nonneg (f t)))
  calc
    _ = ∑ _ ∈ s, (c : ℝ) ^ 4 := by simp
    _ ≤ (A : ℝ) ^ 4 * ∑ i ∈ s, (∫ t in W i, ‖f t‖ ∂volume.restrict U) ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Measure.restrict_restrict_of_subset (hW i hi), ← mul_pow]
      exact pow_le_pow_left₀ c.coe_nonneg (hm i hi) 4
    _ ≤ _ := by
      push_cast at hsum
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (A : ℝ) ^ 4)

end DirichletCharacter
