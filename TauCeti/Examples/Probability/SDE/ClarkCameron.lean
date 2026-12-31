/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.BigOperators.Fin.EndpointAverage
import TauCeti.Probability.BrownianMotion.Enlargement
import TauCeti.Probability.BrownianMotion.Integral.Ito.BrownianIntegrand
import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.Probability.BrownianMotion.Integral.Ito.Square
import TauCeti.Probability.Process.Indistinguishable
public import TauCeti.Probability.SDE.ClarkCameron

/-!
# Examples for the Clark–Cameron example

* The hypotheses of the theorem can be met for every pair of independent Brownian motions with
  measurable coordinates.
* Without a step the error is zero.
* On `[0, 1]` with step `1 / m` the root-mean-square error is `(1 / m)^(1/2) / 2`: strong order one
  half.
* The scheme using the left endpoint has mean-square error `N h² / 2`, twice as large, and no
  constant weight improves on the weight one half.
* Independence cannot be dropped: if both Brownian motions are the same, the mean-square error is
  `(N h)² / 4`, which does not tend to zero with the step at a fixed final time.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- For every pair of independent Brownian motions with measurable coordinates there are a
filtration, a predictable version of the first one, and an Itô integral of it against the second
one, as in the theorem. -/
example {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W P)
    (hWm : ∀ i t, StronglyMeasurable (W i t)) :
    ∃ (ℱ : Filtration ℝ≥0 mΩ) (H I : ℝ≥0 → Ω → ℝ), IsFilteredPreBrownianReal ℱ (W 1) P ∧
      Adapted ℱ (W 0) ∧
      (∀ T, Function.uncurry (W 0) =ᵐ[(timeMeasure T).prod P] Function.uncurry H) ∧
      IsItoIntegral ℱ P (W 1) H I := by
  have := hW.isProbabilityMeasure
  have hZ : Measurable fun ω t ↦ W 0 t ω := Measurable.of_eval fun t ↦ (hWm 0 t).measurable
  have hW₁ := (hW.isPreBrownianReal 1).isFilteredPreBrownianReal_natural_sup_const (hWm 1) hZ
    (hW.iIndepFun.indepFun one_ne_zero)
  have hadapted : Adapted
      (Filtration.natural (W 1) (hWm 1) ⊔ Filtration.const ℝ≥0 _ hZ.comap_le) (W 0) := fun t ↦
    ((measurable_pi_apply t).comp (comap_measurable fun ω t ↦ W 0 t ω)).mono le_sup_right le_rfl
  obtain ⟨H, hH, -, hHW⟩ :=
    hadapted.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous
      (hW.ae_continuous 0)
  have hver (T : ℝ≥0) :
      Function.uncurry (W 0) =ᵐ[(timeMeasure T).prod P] Function.uncurry H :=
    hHW.symm.uncurry_ae_eq_prod _
  obtain ⟨I, hI, -⟩ := ((hW.isPreBrownianReal 0).brownianIntegrable_of_ae_eq hH hver)
    |>.exists_isItoIntegral hW₁
  exact ⟨_, H, I, hW₁, hadapted, hver, hI⟩

section Independent

variable {W : Fin 2 → ℝ≥0 → Ω → ℝ} {H I : ℝ≥0 → Ω → ℝ}

/-- Without a step the approximation is zero, and so is the error. -/
example (hW : IsFilteredPreBrownianReal ℱ (W 1) P) (hWa : Adapted ℱ (W 0))
    (hWv : IsPreBrownianVector W P)
    (hH : ∀ T, Function.uncurry (W 0) =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    (hI : IsItoIntegral ℱ P (W 1) H I) (h : ℝ≥0) : ∫ ω, I ((0 : ℕ) * h) ω ^ 2 ∂P = 0 := by
  simpa using clarkCameron_meanSquareError hW hWa hWv hH hI 0 h

/-- On `[0, 1]` with step `1 / m`, the root-mean-square error is `(1 / m)^(1/2) / 2`. -/
example (hW : IsFilteredPreBrownianReal ℱ (W 1) P) (hWa : Adapted ℱ (W 0))
    (hWv : IsPreBrownianVector W P)
    (hH : ∀ T, Function.uncurry (W 0) =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    (hI : IsItoIntegral ℱ P (W 1) H I) {m : ℕ} (hm : 0 < m) :
    √(∫ ω, (I 1 ω - ∑ n ∈ range m,
      (W 0 (n * (1 / m)) ω + (W 0 ((n + 1 : ℕ) * (1 / m)) ω - W 0 (n * (1 / m)) ω) / 2) *
        (W 1 ((n + 1 : ℕ) * (1 / m)) ω - W 1 (n * (1 / m)) ω)) ^ 2 ∂P) = √(1 / m) / 2 := by
  have hm' : (m : ℝ≥0) ≠ 0 := by exact_mod_cast hm.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := clarkCameron_meanSquareError hW hWa hWv hH hI m (1 / m)
  rw [mul_one_div_cancel hm'] at h
  rw [h, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm,
    Real.mul_self_sqrt (by positivity)]
  push_cast
  field_simp
  norm_num

/-- The scheme that uses the value of `W 0` at the left endpoint has mean-square error `N h² / 2`,
twice the error of the Clark–Cameron scheme. -/
example (hW : IsFilteredPreBrownianReal ℱ (W 1) P) (hWa : Adapted ℱ (W 0))
    (hWv : IsPreBrownianVector W P)
    (hH : ∀ T, Function.uncurry (W 0) =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    (hI : IsItoIntegral ℱ P (W 1) H I) (N : ℕ) (h : ℝ≥0) :
    ∫ ω, (I (N * h) ω - ∑ n ∈ range N,
      W 0 (n * h) ω * (W 1 ((n + 1 : ℕ) * h) ω - W 1 (n * h) ω)) ^ 2 ∂P = N * (h : ℝ) ^ 2 / 2 := by
  simpa [div_eq_mul_inv] using integral_sq_itoIntegral_sub_sum_mul_sub_of_indepFun hW
    (hWv.isPreBrownianReal 0) hWa (hWv.iIndepFun.indepFun zero_ne_one) hH hI 0 N h

/-- No constant weight has a smaller mean-square error than the weight one half. -/
example (hW : IsFilteredPreBrownianReal ℱ (W 1) P) (hWa : Adapted ℱ (W 0))
    (hWv : IsPreBrownianVector W P)
    (hH : ∀ T, Function.uncurry (W 0) =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    (hI : IsItoIntegral ℱ P (W 1) H I) (θ : ℝ) (N : ℕ) (h : ℝ≥0) :
    N * (h : ℝ) ^ 2 / 4 ≤ ∫ ω, (I (N * h) ω - ∑ n ∈ range N,
      (W 0 (n * h) ω + θ * (W 0 ((n + 1 : ℕ) * h) ω - W 0 (n * h) ω)) *
        (W 1 ((n + 1 : ℕ) * h) ω - W 1 (n * h) ω)) ^ 2 ∂P := by
  rw [integral_sq_itoIntegral_sub_sum_mul_sub_of_indepFun hW
    (hWv.isPreBrownianReal 0) hWa (hWv.iIndepFun.indepFun zero_ne_one) hH hI θ N h, div_eq_mul_inv]
  gcongr
  linarith [sq_nonneg (2 * θ - 1)]

end Independent

/-- Independence cannot be dropped. If the same Brownian motion is used for both components, the
scheme is exact up to the quadratic variation, and its mean-square error is `(N h)² / 4`. -/
example {W H I : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hH : ∀ T, Function.uncurry W =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    (hI : IsItoIntegral ℱ P W H I) (N : ℕ) (h : ℝ≥0) :
    ∫ ω, (I (N * h) ω - ∑ n ∈ range N, (W (n * h) ω + (W ((n + 1 : ℕ) * h) ω - W (n * h) ω) / 2) *
      (W ((n + 1 : ℕ) * h) ω - W (n * h) ω)) ^ 2 ∂P = (N * h : ℝ) ^ 2 / 4 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsq := (hW.isItoIntegral_iff_indist_sq_sub hcont hI.isStronglyPredictable
    fun T ↦ (hH T).symm).1 hI
  have herr : (fun ω ↦ (I (N * h) ω - ∑ n ∈ range N,
      (W (n * h) ω + (W ((n + 1 : ℕ) * h) ω - W (n * h) ω) / 2) *
        (W ((n + 1 : ℕ) * h) ω - W (n * h) ω)) ^ 2) =ᵐ[P] fun _ ↦ (N * h : ℝ) ^ 2 / 4 := by
    filter_upwards [hsq.ae_eq_eval (N * h), hW.eval_zero_ae_eq_zero] with ω hω h0
    have havg (x y : ℝ) : x + (y - x) / 2 = (x + y) / 2 := by ring
    -- The sum of the averages at the two endpoints times the increments telescopes.
    have hsum := Fin.sum_univ_add_div_two_mul_sub fun i : Fin (N + 1) ↦ W (i.val * h) ω
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero, Nat.cast_zero, zero_mul,
      h0] at hsum
    simp only [havg]
    rw [hω, ← Fin.sum_univ_eq_sum_range fun n : ℕ ↦ (W (n * h) ω + W ((n + 1 : ℕ) * h) ω) / 2 *
      (W ((n + 1 : ℕ) * h) ω - W (n * h) ω), hsum]
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    ring
  rw [integral_congr_ae herr]
  simp

end TauCeti.Probability
