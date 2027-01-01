/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogConcave
public import TauCeti.Probability.Moments.ThinShell.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Thin-shell quantities of product measures

Let `ν i` be probability measures on `ℝ` with mean `0` and second moment `1`, and let `μ` be their
product, as a measure on `EuclideanSpace ℝ ι`. Then `μ` is isotropic, and its thin-shell
quantities are given by the third and fourth moments of the factors: the thin-shell variance is
`∑ i, (∫ x⁴ ∂ν i - 1)`, and the vector of mixed third moments `∫ ‖x‖² x ∂μ` has coordinates
`∫ x³ ∂ν i`. For `n` equal factors the thin-shell variance is `n (∫ x⁴ - 1)` and the directional
width is `|∫ x³|`, whatever the dimension. So products of skewed laws bound the directional width
from below in every dimension.

## Main results

* `TauCeti.isCenteredWithCovariance_map_toLp_pi`: the product is isotropic.
* `TauCeti.hasLogConcaveDensity_map_toLp_pi`: it is log-concave when the factors are.
* `TauCeti.thinShellVar_map_toLp_pi`: its thin-shell variance.
* `TauCeti.integral_norm_sq_smul_map_toLp_pi`, `TauCeti.directionalThinShellWidth_map_toLp_pi`: its
  third moment vector and its directional thin-shell width;
  `TauCeti.directionalThinShellWidth_map_toLp_pi_const` is the case of equal factors.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}

/-- A finite product of log-concave measures on `ℝ` is a log-concave measure on Euclidean
space. -/
theorem hasLogConcaveDensity_map_toLp_pi [∀ i, SigmaFinite (ν i)]
    (hν : ∀ i, (ν i).HasLogConcaveDensity volume) :
    ((Measure.pi ν).map (WithLp.toLp 2)).HasLogConcaveDensity
      (volume : Measure (EuclideanSpace ℝ ι)) :=
  (Measure.HasLogConcaveDensity.pi hν).map_linearEquiv (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm _

variable [∀ i, IsProbabilityMeasure (ν i)]

/-- A product of probability measures on `ℝ` with mean `0` and second moment `1` is isotropic. -/
theorem isCenteredWithCovariance_map_toLp_pi (h1 : ∀ i, ∫ x, x ∂ν i = 0)
    (h2 : ∀ i, ∫ x, x ^ 2 ∂ν i = 1) :
    IsCenteredWithCovariance id LinearMap.id
      ((Measure.pi ν).map (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)) := by
  classical
  have hL (i : ι) : MemLp id 2 (ν i) := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 <|
    .of_integral_ne_zero (by simp [h2 i])
  have hX (i : ι) : MemLp (fun x : ι → ℝ ↦ x i) 2 (Measure.pi ν) :=
    (hL i).comp_measurePreserving (measurePreserving_eval ν i)
  have hm (i : ι) : ∫ x : ι → ℝ, x i ∂Measure.pi ν = 0 :=
    (integral_comp_eval (μ := ν) (i := i) (f := fun x ↦ x) (by fun_prop)).trans (h1 i)
  have hcov (i j : ι) :
      cov[fun x : ι → ℝ ↦ x i, fun x ↦ x j; Measure.pi ν] = if i = j then 1 else 0 := by
    simp only [covariance, hm, sub_zero]
    split_ifs with hij
    · subst hij
      simp only [← sq]
      rw [integral_comp_eval (μ := ν) (i := i) (f := fun x ↦ x ^ 2) (by fun_prop), h2]
    · simpa [h1] using integral_comp_eval_mul_comp_eval ν hij (fun x : ℝ ↦ x) fun x : ℝ ↦ x
  rw [isCenteredWithCovariance_id_map_iff (by fun_prop),
    isCenteredWithCovariance_iff_covarianceBilin]
  refine ⟨.of_eval_piLp hX, ?_, fun u v ↦ ?_⟩
  · ext i
    rw [eval_integral_piLp fun i ↦ (hX i).integrable one_le_two]
    exact hm i
  · rw [covarianceBilin_apply_pi hX]
    simp [hcov, PiLp.inner_apply, mul_comm]

/-- The thin-shell variance of a product of probability measures on `ℝ` with second moment `1` is
the sum of the variances `∫ x⁴ ∂ν i - 1` of the squared coordinates. -/
theorem thinShellVar_map_toLp_pi (h2 : ∀ i, ∫ x, x ^ 2 ∂ν i = 1)
    (h4 : ∀ i, Integrable (fun x ↦ x ^ 4) (ν i)) :
    ((Measure.pi ν).map (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).thinShellVar =
      ∑ i, (∫ x, x ^ 4 ∂ν i - 1) := by
  have hL (i : ι) : MemLp (fun x : ℝ ↦ x ^ 2) 2 (ν i) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (by simpa only [← pow_mul] using h4 i)
  have hint (i : ι) : Integrable (fun x : ι → ℝ ↦ x i ^ 2) (Measure.pi ν) :=
    integrable_comp_eval (μ := ν) (i := i) (f := fun x ↦ x ^ 2) ((hL i).integrable one_le_two)
  have hmean : ∫ x : ι → ℝ, ∑ i, x i ^ 2 ∂Measure.pi ν = Fintype.card ι := by
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    simp [integral_comp_eval (μ := ν) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop), h2]
  have hvar := variance_sum_pi hL
  rw [variance_eq_integral (by fun_prop)] at hvar
  simp only [Finset.sum_apply, hmean] at hvar
  rw [Measure.thinShellVar_def, integral_map (by fun_prop) (by fun_prop)]
  simp only [EuclideanSpace.real_norm_sq_eq, finrank_euclideanSpace, hvar]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [variance_eq_sub (hL i)]
  simp [h2, ← pow_mul]

private theorem integrable_norm_sq_smul_toLp_pi (h3 : ∀ i, Integrable (fun x ↦ x ^ 3) (ν i)) :
    Integrable (fun x : ι → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ 2 • WithLp.toLp 2 x) (Measure.pi ν) := by
  have h3r : (3 : ℝ≥0∞).toReal = (3 : ℕ) := by norm_num
  have hL (i : ι) : MemLp (fun x : ℝ ↦ x) 3 (ν i) :=
    (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).1 <| by
      simpa only [h3r, Real.rpow_natCast, norm_pow] using (h3 i).norm
  have hX : MemLp (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) 3 (Measure.pi ν) :=
    .of_eval_piLp fun i ↦ (hL i).comp_measurePreserving (measurePreserving_eval ν i)
  refine (hX.integrable_norm_pow three_ne_zero).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  simp [norm_smul, pow_succ]

/-- The function `‖x‖² x` is integrable under a product of probability measures on `ℝ` with finite
third moments. -/
theorem integrable_norm_sq_smul_map_toLp_pi (h3 : ∀ i, Integrable (fun x ↦ x ^ 3) (ν i)) :
    Integrable (fun x ↦ ‖x‖ ^ 2 • x)
      ((Measure.pi ν).map (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)) :=
  (integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_norm_sq_smul_toLp_pi h3)

/-- The third moment vector `∫ ‖x‖² x` of a product of probability measures on `ℝ` with mean `0`
has the third moments of the factors as coordinates. -/
theorem integral_norm_sq_smul_map_toLp_pi (h1 : ∀ i, ∫ x, x ∂ν i = 0)
    (h3 : ∀ i, Integrable (fun x ↦ x ^ 3) (ν i)) :
    ∫ x, ‖x‖ ^ 2 • x ∂(Measure.pi ν).map (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) =
      WithLp.toLp 2 fun i ↦ ∫ x, x ^ 3 ∂ν i := by
  classical
  have hint := integrable_norm_sq_smul_toLp_pi h3
  rw [integral_map (by fun_prop) (by fun_prop)]
  ext i
  rw [eval_integral_piLp fun i ↦ hint.eval_piLp i]
  have hmul (j : ι) : Integrable (fun x : ι → ℝ ↦ x j ^ 2 * x i) (Measure.pi ν) := by
    refine (hint.eval_piLp i).mono (by fun_prop) (.of_forall fun x ↦ ?_)
    have hj : x j ^ 2 ≤ ∑ k, x k ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ x k ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, EuclideanSpace.real_norm_sq_eq]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using abs_le_abs_of_nonneg (sq_nonneg _) hj) (norm_nonneg _)
  have hval (j : ι) :
      ∫ x : ι → ℝ, x j ^ 2 * x i ∂Measure.pi ν = if j = i then ∫ x, x ^ 3 ∂ν i else 0 := by
    split_ifs with hji
    · subst hji
      simp only [← pow_succ]
      exact integral_comp_eval (μ := ν) (i := j) (f := fun x ↦ x ^ 3) (by fun_prop)
    · simpa [h1] using integral_comp_eval_mul_comp_eval ν hji (fun x : ℝ ↦ x ^ 2) fun x : ℝ ↦ x
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ ↦ hmul j]
  simp [hval]

/-- The directional thin-shell width of a product of `n` probability measures on `ℝ` with mean `0`
is the Euclidean norm of the vector of their third moments, divided by `√n`. -/
theorem directionalThinShellWidth_map_toLp_pi (h1 : ∀ i, ∫ x, x ∂ν i = 0)
    (h3 : ∀ i, Integrable (fun x ↦ x ^ 3) (ν i)) :
    ((Measure.pi ν).map
        (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).directionalThinShellWidth =
      √(∑ i, (∫ x, x ^ 3 ∂ν i) ^ 2) / √(Fintype.card ι) := by
  rw [Measure.directionalThinShellWidth_eq_norm_integral_div _
      (integrable_norm_sq_smul_map_toLp_pi h3),
    integral_norm_sq_smul_map_toLp_pi h1 h3, finrank_euclideanSpace, EuclideanSpace.norm_eq]
  simp

/-- The directional thin-shell width of a product of equal factors with mean `0` is the
absolute third moment `|∫ x³|` of a factor, in every positive dimension. -/
theorem directionalThinShellWidth_map_toLp_pi_const [Nonempty ι] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h1 : ∫ x, x ∂ν = 0)
    (h3 : Integrable (fun x ↦ x ^ 3) ν) :
    ((Measure.pi fun _ ↦ ν).map
        (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).directionalThinShellWidth =
      |∫ x, x ^ 3 ∂ν| := by
  rw [directionalThinShellWidth_map_toLp_pi (fun _ ↦ h1) fun _ ↦ h3]
  have hn : √(Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [Real.sqrt_sq_eq_abs, hn]

end TauCeti
