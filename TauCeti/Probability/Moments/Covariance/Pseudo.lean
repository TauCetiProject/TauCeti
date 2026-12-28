/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Covariance

/-!
# The pseudocovariance of complex random variables

For real or complex random variables `X` and `Y` this file defines the pseudocovariance
`E[(X - E X) (Y - E Y)]` (`TauCeti.Probability.pseudoCovariance`). There is no conjugate, so it is
bilinear and symmetric and not a sesquilinear form. For real variables it is the covariance
(`TauCeti.Probability.pseudoCovariance_eq_covariance`), and the lemmas below extend the
corresponding lemmas for `ProbabilityTheory.covariance` to complex variables. They are stated for
the second argument; `TauCeti.Probability.pseudoCovariance_comm` gives the first.

## Main results

* `TauCeti.Probability.pseudoCovariance_eq_integral_mul_sub` and
  `TauCeti.Probability.pseudoCovariance_eq_sub`: the formulas `E[X (Y - E Y)]` and
  `E[X Y] - E[X] E[Y]`.
* `TauCeti.Probability.pseudoCovariance_mul_right`: the expansion of the pseudocovariance with a
  product about two constants.
* `TauCeti.Probability.norm_pseudoCovariance_le` and
  `TauCeti.Probability.norm_pseudoCovariance_le_two_mul`: if `‖X‖ ≤ C` then the pseudocovariance is
  at most `C` times the mean absolute deviation of `Y`, and at most `2 C E‖Y‖`.
* `TauCeti.Probability.norm_pseudoCovariance_le_add_integral_norm_sub_sq`: the pseudocovariance of
  square integrable variables is at most the mean of their variances `E‖X - E X‖²` and
  `E‖Y - E Y‖²`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {Ω 𝕜 : Type*} [RCLike 𝕜] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y Z : Ω → 𝕜}

/-- The pseudocovariance `E[(X - E X) (Y - E Y)]` of two real or complex random variables, bilinear
in `X` and `Y`. -/
def pseudoCovariance (X Y : Ω → 𝕜) (μ : Measure Ω) : 𝕜 :=
  ∫ ω, (X ω - ∫ x, X x ∂μ) * (Y ω - ∫ x, Y x ∂μ) ∂μ

/-- The defining formula of the pseudocovariance. -/
theorem pseudoCovariance_def (X Y : Ω → 𝕜) (μ : Measure Ω) :
    pseudoCovariance X Y μ = ∫ ω, (X ω - ∫ x, X x ∂μ) * (Y ω - ∫ x, Y x ∂μ) ∂μ :=
  (rfl)

/-- The pseudocovariance of real random variables is their covariance. -/
theorem pseudoCovariance_eq_covariance (X Y : Ω → ℝ) (μ : Measure Ω) :
    pseudoCovariance X Y μ = cov[X, Y; μ] :=
  (rfl)

/-- The pseudocovariance is symmetric. -/
theorem pseudoCovariance_comm (X Y : Ω → 𝕜) (μ : Measure Ω) :
    pseudoCovariance X Y μ = pseudoCovariance Y X μ := by
  simp only [pseudoCovariance, mul_comm]

/-- It suffices to centre one of the two variables. -/
theorem pseudoCovariance_eq_integral_mul_sub [IsProbabilityMeasure μ] (X : Ω → 𝕜)
    (hY : Integrable Y μ) :
    pseudoCovariance X Y μ = ∫ ω, X ω * (Y ω - ∫ x, Y x ∂μ) ∂μ := by
  have hc : Integrable (fun ω ↦ (∫ x, X x ∂μ) * (Y ω - ∫ x, Y x ∂μ)) μ :=
    (hY.sub (integrable_const _)).const_mul _
  have h0 : ∫ ω, (∫ x, X x ∂μ) * (Y ω - ∫ x, Y x ∂μ) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hY (integrable_const _)]
    simp
  simp only [pseudoCovariance, sub_mul]
  by_cases hXY : Integrable (fun ω ↦ X ω * (Y ω - ∫ x, Y x ∂μ)) μ
  · rw [integral_sub hXY hc, h0, sub_zero]
  · rw [integral_undef hXY, integral_undef fun h ↦ hXY ?_]
    simpa only [Pi.add_def, sub_add_cancel] using h.add hc

/-- The pseudocovariance of square integrable variables is `E[X Y] - E[X] E[Y]`. -/
theorem pseudoCovariance_eq_sub [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    pseudoCovariance X Y μ = ∫ ω, X ω * Y ω ∂μ - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ := by
  have hXY : Integrable (fun ω ↦ X ω * Y ω) μ := hX.integrable_mul hY
  rw [pseudoCovariance_eq_integral_mul_sub X (hY.integrable one_le_two)]
  simp only [mul_sub]
  rw [integral_sub hXY ((hX.integrable one_le_two).mul_const _), integral_mul_const]

/-- The pseudocovariance with a constant vanishes. -/
@[simp]
theorem pseudoCovariance_const_right [IsProbabilityMeasure μ] (X : Ω → 𝕜) (c : 𝕜) :
    pseudoCovariance X (fun _ ↦ c) μ = 0 := by
  simp [pseudoCovariance]

/-- Subtracting a constant does not change the pseudocovariance. -/
@[simp]
theorem pseudoCovariance_sub_const_right [IsProbabilityMeasure μ] (X : Ω → 𝕜)
    (hY : Integrable Y μ) (c : 𝕜) :
    pseudoCovariance X (fun ω ↦ Y ω - c) μ = pseudoCovariance X Y μ := by
  have h : ∫ ω, (Y ω - c) ∂μ = ∫ ω, Y ω ∂μ - c := by
    rw [integral_sub hY (integrable_const c)]
    simp
  simp only [pseudoCovariance, h, sub_sub_sub_cancel_right]

/-- The pseudocovariance is homogeneous. -/
theorem pseudoCovariance_const_mul_right (X Y : Ω → 𝕜) (c : 𝕜) (μ : Measure Ω) :
    pseudoCovariance X (fun ω ↦ c * Y ω) μ = c * pseudoCovariance X Y μ := by
  simp only [pseudoCovariance, integral_const_mul, ← mul_sub, mul_left_comm _ c]

/-- The pseudocovariance is additive on square integrable variables. -/
@[to_fun pseudoCovariance_fun_add_right]
theorem pseudoCovariance_add_right [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) :
    pseudoCovariance X (Y + Z) μ = pseudoCovariance X Y μ + pseudoCovariance X Z μ := by
  have hint {W : Ω → 𝕜} (hW : MemLp W 2 μ) :
      Integrable (fun ω ↦ (X ω - ∫ x, X x ∂μ) * (W ω - ∫ x, W x ∂μ)) μ :=
    (hX.sub (memLp_const _)).integrable_mul (hW.sub (memLp_const _))
  simp only [pseudoCovariance, Pi.add_apply]
  rw [← integral_add (hint hY) (hint hZ),
    integral_add (hY.integrable one_le_two) (hZ.integrable one_le_two)]
  simp only [← mul_add, add_sub_add_comm]

/-- The pseudocovariance with a finite sum of square integrable variables is the sum of the
pseudocovariances. -/
@[to_fun pseudoCovariance_fun_sum_right]
theorem pseudoCovariance_sum_right [IsFiniteMeasure μ] {ι : Type*} {s : Finset ι} {Y : ι → Ω → 𝕜}
    (hX : MemLp X 2 μ) (hY : ∀ i ∈ s, MemLp (Y i) 2 μ) :
    pseudoCovariance X (∑ i ∈ s, Y i) μ = ∑ i ∈ s, pseudoCovariance X (Y i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pseudoCovariance]
  | insert i s hi ih =>
    have hs (j : ι) (hj : j ∈ s) : MemLp (Y j) 2 μ := hY j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih hs,
      pseudoCovariance_add_right hX (hY i (Finset.mem_insert_self i s)) (memLp_finsetSum' s hs)]

/-- **Expanding a product about two constants.** For `a = E Y` and `b = E Z` this writes the
pseudocovariance of `X` with `Y Z` as a term with the product of the centred variables and two terms
that are linear in `Y` and `Z`; the identity holds for all `a` and `b`. -/
theorem pseudoCovariance_mul_right [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) (hYZ : MemLp (fun ω ↦ Y ω * Z ω) 2 μ) (a b : 𝕜) :
    pseudoCovariance X (fun ω ↦ Y ω * Z ω) μ =
      pseudoCovariance X (fun ω ↦ (Y ω - a) * (Z ω - b)) μ + a * pseudoCovariance X Z μ +
        b * pseudoCovariance X Y μ := by
  have hlin : MemLp (fun ω ↦ a * Z ω + b * Y ω) 2 μ := (hZ.const_mul a).add (hY.const_mul b)
  have hprod (ω : Ω) :
      (Y ω - a) * (Z ω - b) = Y ω * Z ω - (a * Z ω + b * Y ω) - -(a * b) := by
    ring
  have hsub : MemLp (fun ω ↦ Y ω * Z ω - (a * Z ω + b * Y ω)) 2 μ := hYZ.sub hlin
  simp only [hprod]
  rw [pseudoCovariance_sub_const_right X (hsub.integrable one_le_two), add_assoc,
    ← pseudoCovariance_const_mul_right, ← pseudoCovariance_const_mul_right,
    ← pseudoCovariance_fun_add_right hX (hZ.const_mul a) (hY.const_mul b),
    ← pseudoCovariance_fun_add_right hX hsub hlin]
  simp only [sub_add_cancel]

/-- If `‖X‖ ≤ C` almost everywhere, the pseudocovariance of `X` and `Y` is at most `C` times the
mean absolute deviation of `Y`. -/
theorem norm_pseudoCovariance_le [IsProbabilityMeasure μ] {C : ℝ} (hX : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C)
    (hY : Integrable Y μ) :
    ‖pseudoCovariance X Y μ‖ ≤ C * ∫ ω, ‖Y ω - ∫ x, Y x ∂μ‖ ∂μ := by
  rw [pseudoCovariance_eq_integral_mul_sub X hY, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hY.sub (integrable_const _)).norm.const_mul C) ?_
  filter_upwards [hX] with ω hω
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)

/-- If `‖X‖ ≤ C` almost everywhere, the pseudocovariance of `X` and `Y` is at most `2 C E‖Y‖`. -/
theorem norm_pseudoCovariance_le_two_mul [IsProbabilityMeasure μ] {C : ℝ}
    (hX : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C) (hY : Integrable Y μ) :
    ‖pseudoCovariance X Y μ‖ ≤ 2 * C * ∫ ω, ‖Y ω‖ ∂μ := by
  have hC : 0 ≤ C := hX.exists.elim fun _ ↦ (norm_nonneg _).trans
  have h : ∫ ω, ‖Y ω - ∫ x, Y x ∂μ‖ ∂μ ≤ 2 * ∫ ω, ‖Y ω‖ ∂μ := by
    calc ∫ ω, ‖Y ω - ∫ x, Y x ∂μ‖ ∂μ ≤ ∫ ω, (‖Y ω‖ + ‖∫ x, Y x ∂μ‖) ∂μ :=
          integral_mono (hY.sub (integrable_const _)).norm (hY.norm.add (integrable_const _))
            fun ω ↦ norm_sub_le _ _
      _ = ∫ ω, ‖Y ω‖ ∂μ + ‖∫ x, Y x ∂μ‖ := by
          rw [integral_add hY.norm (integrable_const _)]
          simp
      _ ≤ 2 * ∫ ω, ‖Y ω‖ ∂μ := by
          linarith [norm_integral_le_integral_norm (μ := μ) Y]
  calc ‖pseudoCovariance X Y μ‖ ≤ C * ∫ ω, ‖Y ω - ∫ x, Y x ∂μ‖ ∂μ := norm_pseudoCovariance_le hX hY
    _ ≤ C * (2 * ∫ ω, ‖Y ω‖ ∂μ) := mul_le_mul_of_nonneg_left h hC
    _ = 2 * C * ∫ ω, ‖Y ω‖ ∂μ := by ring

/-- The pseudocovariance of two square integrable random variables is at most the mean of their
variances `E‖X - E X‖²` and `E‖Y - E Y‖²`. -/
theorem norm_pseudoCovariance_le_add_integral_norm_sub_sq [IsFiniteMeasure μ] (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) :
    ‖pseudoCovariance X Y μ‖ ≤
      (∫ ω, ‖X ω - ∫ x, X x ∂μ‖ ^ 2 ∂μ + ∫ ω, ‖Y ω - ∫ x, Y x ∂μ‖ ^ 2 ∂μ) / 2 := by
  have hX₀ : Integrable (fun ω ↦ ‖X ω - ∫ x, X x ∂μ‖ ^ 2) μ :=
    (hX.sub (memLp_const _)).integrable_norm_pow two_ne_zero
  have hY₀ : Integrable (fun ω ↦ ‖Y ω - ∫ x, Y x ∂μ‖ ^ 2) μ :=
    (hY.sub (memLp_const _)).integrable_norm_pow two_ne_zero
  rw [pseudoCovariance_def, ← integral_add hX₀ hY₀, ← integral_div]
  refine norm_integral_le_of_norm_le ((hX₀.fun_add hY₀).div_const 2) (.of_forall fun ω ↦ ?_)
  rw [norm_mul]
  linarith [two_mul_le_add_sq ‖X ω - ∫ x, X x ∂μ‖ ‖Y ω - ∫ x, Y x ∂μ‖]

end TauCeti.Probability
