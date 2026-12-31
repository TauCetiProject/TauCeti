/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.Semicircle.Pastur
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Analysis.Matrix.Resolvent.Derivative
import TauCeti.Analysis.Matrix.Resolvent.Integrable
import TauCeti.Analysis.Matrix.SpectralMeasure.ResolventStability
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Completeness

/-!
# The mean resolvent of a deformed Gaussian ensemble

Let `H = gaussianEnsemble β n G` be the GOE (`β = 1`) or GUE (`β ≠ 1`) matrix of an array `G` of
independent standard Gaussian coordinates, let `D` be a deterministic Hermitian matrix and `s` a
real number, and write `R = (D + s H - z)⁻¹` for the resolvent of the *deformed* matrix and `m` for
its normalized trace. This file proves that, for `Im z > 0`, the mean of `R` is within
`s² (1 + 2 |s| / Im z) / (n (Im z)³)` of the resolvent `(D - (z + s² E m))⁻¹` of `D` at a shifted
point, in operator norm. The bound is uniform in `D`. Taking normalized traces, `E m` solves the
equation `E m = m_D(z + s² E m)` up to the same error, where `m_D` is the normalized resolvent
trace of `D`. When the spectral measures of `D` tend to `ν` as the dimension grows, this becomes
the Pastur equation `m = m_ν(z + t m)` (`TauCeti.Probability.IsPasturSolution`) for `t = s²`, whose
stability gives the limit of `E m` and a deterministic equivalent of the mean of `R`.

The proof starts from `(D - z) R = 1 - s H R`. Expanding `H = ∑ ab, g ab • E ab` in the coordinate
directions `E ab = gaussianEnsemble β n (Pi.single ab 1)`, Gaussian integration by parts gives
`E[H R] = -s E[∑ ab, E ab R E ab R]`, and the inner sum is `m R` for the GUE and
`m R + n⁻¹ Rᵀ R` for the GOE. Hence

`(D - (z + s² E m)) E R = 1 + s² E[(m - E m) R] + O(1 / n)`,

where the last term is absent for the GUE. The trace `m` is a Lipschitz function of the
coordinates with constant `√2 |s| / (n (Im z)²)`, so the Gaussian Poincaré inequality bounds
`E |m - E m|` by `2 |s| / (n (Im z)²)`.

## Main results

* `TauCeti.Probability.lipschitzWith_normalizedResolventTrace_add_smul_gaussianEnsemble`: the
  normalized resolvent trace is a Lipschitz function of the Gaussian coordinates.
* `HasLaw.integral_norm_normalizedResolventTrace_add_smul_gaussianEnsemble_sub_le`:
  its mean absolute deviation is at most `2 |s| / (n (Im z)²)`.
* `HasLaw.norm_integral_inv_add_smul_gaussianEnsemble_sub_le`: the comparison of
  the mean resolvent with the resolvent of `D` at the shifted point.
* `HasLaw.norm_integral_normalizedResolventTrace_add_smul_gaussianEnsemble_sub_le`:
  the approximate Pastur equation in finite dimension.
* `TauCeti.Probability.tendsto_integral_normalizedResolventTrace_add_smul_gaussianEnsemble`: the
  mean normalized resolvent trace tends to the solution of the Pastur equation.
* `TauCeti.Probability.tendsto_norm_integral_inv_add_smul_gaussianEnsemble_sub`: the deterministic
  equivalent of the mean resolvent.

## References

* L. A. Pastur, *On the spectrum of random matrices*, Theoret. and Math. Phys. 10 (1972), 67–74.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Lemma 2.4.5 (Gaussian integration by parts) and §5.4.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Topology Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {β n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ} {s : ℝ} {z : ℂ}

namespace TauCeti.Probability

/-- The resolvent of `D + s H`, as a function of the Gaussian coordinates. -/
private def deformedResolvent (β : ℕ) (D : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (z : ℂ)
    (g : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (D + s • gaussianEnsemble β n g - z • 1)⁻¹

private theorem deformedResolvent_apply (β : ℕ) (D : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (z : ℂ)
    (g : Fin n × Fin n → ℝ) :
    deformedResolvent β D s z g = (D + s • gaussianEnsemble β n g - z • 1)⁻¹ := by
  rw [deformedResolvent]

private theorem normalizedTraceCLM_deformedResolvent (β : ℕ) (D : Matrix (Fin n) (Fin n) ℂ)
    (s : ℝ) (z : ℂ) (g : Fin n × Fin n → ℝ) :
    normalizedTraceCLM (deformedResolvent β D s z g) =
      (D + s • gaussianEnsemble β n g).normalizedResolventTrace z := by
  rw [deformedResolvent_apply, normalizedResolventTrace_eq_normalizedTraceCLM]

private theorem continuous_add_smul_gaussianEnsemble (β : ℕ) (D : Matrix (Fin n) (Fin n) ℂ)
    (s : ℝ) : Continuous fun g ↦ D + s • gaussianEnsemble β n g := by
  fun_prop

private theorem continuous_deformedResolvent (β : ℕ) (hD : D.IsHermitian) (s : ℝ)
    (hz : z.im ≠ 0) : Continuous (deformedResolvent β D s z) := by
  unfold deformedResolvent
  exact (continuous_add_smul_gaussianEnsemble β D s).matrix_inv_sub_smul_one
    (isHermitian_add_smul_gaussianEnsemble hD β s) hz

private theorem integrable_deformedResolvent (β : ℕ) (hD : D.IsHermitian) (s : ℝ)
    (hz : z.im ≠ 0) :
    Integrable (deformedResolvent β D s z) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  unfold deformedResolvent
  exact (continuous_add_smul_gaussianEnsemble β D s).integrable_inv_sub_smul_one
    (isHermitian_add_smul_gaussianEnsemble hD β s) hz

private theorem norm_deformedResolvent_le (β : ℕ) (hD : D.IsHermitian) (s : ℝ) (hz : z.im ≠ 0)
    (g : Fin n × Fin n → ℝ) : ‖deformedResolvent β D s z g‖ ≤ |z.im|⁻¹ := by
  rw [deformedResolvent_apply]
  exact (isHermitian_add_smul_gaussianEnsemble hD β s g).l2_opNorm_inv_sub_smul_one_le hz

/-- The derivative of the resolvent along the coordinate `ab` is `-s R E R`, where `E` is the
corresponding direction of the ensemble. -/
private theorem hasFDerivAt_deformedResolvent (β : ℕ) (hD : D.IsHermitian) (s : ℝ)
    (hz : z.im ≠ 0) (g : Fin n × Fin n → ℝ) :
    HasFDerivAt (deformedResolvent β D s z)
      (-(ContinuousLinearMap.mulLeftRight ℝ _ (deformedResolvent β D s z g)
        (deformedResolvent β D s z g) ∘L (s • gaussianEnsembleCLM β n))) g := by
  have hA : HasFDerivAt (fun g ↦ D + s • gaussianEnsemble β n g)
      (s • gaussianEnsembleCLM β n) g := by
    simpa using ((s • gaussianEnsembleCLM β n).hasFDerivAt (x := g)).const_add D
  unfold deformedResolvent
  exact hA.matrix_inv_sub_smul_one
    ((isHermitian_add_smul_gaussianEnsemble hD β s g).isUnit_sub_smul_one_of_im_ne_zero hz)

/-- Gaussian integration by parts in the coordinate `ab`. -/
private theorem integral_smul_single_mul_deformedResolvent (β : ℕ) (hD : D.IsHermitian) (s : ℝ)
    (hz : z.im ≠ 0) (ab : Fin n × Fin n) :
    Integrable (fun g ↦
        g ab • (gaussianEnsemble β n (Pi.single ab 1) * deformedResolvent β D s z g))
      (Measure.pi fun _ ↦ gaussianReal 0 1) ∧
    ∫ g, g ab • (gaussianEnsemble β n (Pi.single ab 1) * deformedResolvent β D s z g)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ g, -(s • (gaussianEnsemble β n (Pi.single ab 1) * deformedResolvent β D s z g *
        gaussianEnsemble β n (Pi.single ab 1) * deformedResolvent β D s z g))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ∧
    Integrable (fun g ↦ -(s • (gaussianEnsemble β n (Pi.single ab 1) * deformedResolvent β D s z g *
        gaussianEnsemble β n (Pi.single ab 1) * deformedResolvent β D s z g)))
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  set E := gaussianEnsemble β n (Pi.single ab 1) with hE
  set R := deformedResolvent β D s z
  have hRc : Continuous R := continuous_deformedResolvent β hD s hz
  have hRb := norm_deformedResolvent_le β hD s hz
  have hd (g : Fin n × Fin n → ℝ) : HasFDerivAt (fun g ↦ E * R g)
      ((ContinuousLinearMap.mul ℝ _ E) ∘L (-(ContinuousLinearMap.mulLeftRight ℝ _ (R g) (R g) ∘L
        (s • gaussianEnsembleCLM β n)))) g :=
    (ContinuousLinearMap.mul ℝ _ E).hasFDerivAt.comp g (hasFDerivAt_deformedResolvent β hD s hz g)
  have hline (g : Fin n × Fin n → ℝ) : lineDeriv ℝ (fun g ↦ E * R g) g (Pi.single ab 1) =
      -(s • (E * R g * E * R g)) := by
    rw [(hd g).differentiableAt.lineDeriv_eq_fderiv, (hd g).fderiv]
    simp [hE, Matrix.mul_assoc]
  have hcoord : Integrable (fun g : Fin n × Fin n → ℝ ↦ g ab)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin n × Fin n ↦ gaussianReal 0 1) ab)
      |>.integrable_comp_of_integrable IsGaussian.integrable_id
  have h₁ : Integrable (fun g ↦ g ab • (E * R g)) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    hcoord.smul_bdd (‖E‖ * |z.im|⁻¹) (by fun_prop) (.of_forall fun g ↦
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hRb g) (norm_nonneg _)))
  have h₂ : Integrable (fun g ↦ -(s • (E * R g * E * R g)))
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    refine Integrable.of_bound (by fun_prop) (|s| * (‖E‖ * |z.im|⁻¹ * ‖E‖ * |z.im|⁻¹))
      (.of_forall fun g ↦ ?_)
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    gcongr
    refine (norm_mul_le _ _).trans ?_
    gcongr
    · refine (norm_mul_le _ _).trans ?_
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      exact hRb g
    · exact hRb g
  refine ⟨h₁, ?_, h₂⟩
  have h := integral_apply_sub_smul_eq_smul_integral_lineDeriv_pi_gaussianReal
    (fun _ ↦ 0) (fun _ ↦ 1) ab (fun g ↦ (hd g).differentiableAt.lineDifferentiableAt)
    (by simpa only [sub_zero] using h₁) (by simpa only [hline] using h₂)
  simpa only [hline, sub_zero, NNReal.coe_one, one_smul] using h

/-- The part of the average `∑ ab, E ab X E ab` which is not scalar: it is `n⁻¹ Xᵀ` for the GOE and
`0` for the GUE. -/
private def covarianceRemainder (β : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  if β = 1 then (n : ℂ)⁻¹ • Xᵀ else 0

private theorem sum_single_mul_mul_single (β : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, gaussianEnsemble β n (Pi.single ab 1) * X * gaussianEnsemble β n (Pi.single ab 1) =
      normalizedTraceCLM X • 1 + covarianceRemainder β X := by
  rw [normalizedTraceCLM_apply, Fintype.card_fin, covarianceRemainder]
  split_ifs with hβ
  · rw [hβ, sum_gaussianEnsemble_one_single_mul_mul_gaussianEnsemble_one_single, smul_add,
      smul_smul, add_comm]
  · rw [sum_gaussianEnsemble_single_mul_mul_gaussianEnsemble_single_of_ne_one hβ, add_zero]

private theorem norm_covarianceRemainder_le (β : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ‖covarianceRemainder β X‖ ≤ ‖X‖ / n := by
  rw [covarianceRemainder]
  split_ifs
  · rw [norm_smul, l2_opNorm_transpose, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  · rw [norm_zero]
    positivity

private theorem continuous_covarianceRemainder (β : ℕ) :
    Continuous (covarianceRemainder β : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := by
  unfold covarianceRemainder
  split_ifs <;> fun_prop

/-- The mean of `H R` for the resolvent `R` of `D + s H`, by Gaussian integration by parts. -/
private theorem integral_gaussianEnsemble_mul_deformedResolvent (β : ℕ) (hD : D.IsHermitian)
    (s : ℝ) (hz : z.im ≠ 0) :
    Integrable (fun g ↦ gaussianEnsemble β n g * deformedResolvent β D s z g)
      (Measure.pi fun _ ↦ gaussianReal 0 1) ∧
    ∫ g, gaussianEnsemble β n g * deformedResolvent β D s z g
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      -(s • ∫ g, (normalizedTraceCLM (deformedResolvent β D s z g) • deformedResolvent β D s z g +
        covarianceRemainder β (deformedResolvent β D s z g) * deformedResolvent β D s z g)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  set R := deformedResolvent β D s z
  have h := integral_smul_single_mul_deformedResolvent β hD s hz
  have hsum (g : Fin n × Fin n → ℝ) : gaussianEnsemble β n g * R g =
      ∑ ab, g ab • (gaussianEnsemble β n (Pi.single ab 1) * R g) := by
    conv_lhs => rw [gaussianEnsemble_eq_sum_smul_single, Finset.sum_mul]
    simp only [smul_mul_assoc]
  simp_rw [hsum]
  refine ⟨integrable_finsetSum _ fun ab _ ↦ (h ab).1, ?_⟩
  rw [integral_finsetSum _ fun ab _ ↦ (h ab).1, Finset.sum_congr rfl fun ab _ ↦ (h ab).2.1,
    ← integral_finsetSum _ fun ab _ ↦ (h ab).2.2, ← integral_smul, ← integral_neg]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [Finset.sum_neg_distrib, ← Finset.smul_sum, ← Finset.sum_mul]
  rw [sum_single_mul_mul_single, add_mul, smul_one_mul]

/-- The master equation for the mean resolvent, under the Gaussian law of the coordinates. -/
private theorem mul_integral_deformedResolvent (β : ℕ) (hD : D.IsHermitian) (s : ℝ)
    (hz : z.im ≠ 0) :
    (D - z • 1) * ∫ g, deformedResolvent β D s z g ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      1 + s ^ 2 • ∫ g, (normalizedTraceCLM (deformedResolvent β D s z g) •
          deformedResolvent β D s z g +
        covarianceRemainder β (deformedResolvent β D s z g) * deformedResolvent β D s z g)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  -- The defining equation `(D + s H - z) R = 1` of the resolvent.
  have hdef (g : Fin n × Fin n → ℝ) : (D - z • 1) * deformedResolvent β D s z g =
      1 - s • (gaussianEnsemble β n g * deformedResolvent β D s z g) := by
    have hu := (isUnit_iff_isUnit_det _).1
      ((isHermitian_add_smul_gaussianEnsemble hD β s g).isUnit_sub_smul_one_of_im_ne_zero hz)
    rw [eq_sub_iff_add_eq, ← smul_mul_assoc, ← add_mul, sub_add_eq_add_sub,
      deformedResolvent_apply, mul_nonsing_inv _ hu]
  have hR := integrable_deformedResolvent β hD s hz
  obtain ⟨hi, he⟩ := integral_gaussianEnsemble_mul_deformedResolvent β hD s hz
  set R := deformedResolvent β D s z
  have hL := (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ) (D - z • 1))
    |>.integral_comp_comm hR
  simp only [ContinuousLinearMap.mul_apply', hdef] at hL
  rw [← hL, integral_sub (integrable_const _) (hi.fun_smul s), integral_smul, he, integral_const,
    probReal_univ, one_smul, smul_neg, sub_neg_eq_add, smul_smul, sq]

/-- The normalized resolvent trace of `D + s H` is a Lipschitz function of the Gaussian
coordinates, with a constant of order `1 / n`. -/
theorem lipschitzWith_normalizedResolventTrace_add_smul_gaussianEnsemble (β : ℕ)
    (hD : D.IsHermitian) (s : ℝ) (hz : z.im ≠ 0) :
    LipschitzWith (‖z.im‖₊⁻¹ ^ 2 * ‖s‖₊ * (NNReal.sqrt 2 / n))
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        (D + s • gaussianEnsemble β n x.ofLp).normalizedResolventTrace z) := by
  refine lipschitzWith_iff_norm_sub_le.2 fun x y ↦ ?_
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · rw [Subsingleton.elim (D + s • gaussianEnsemble β n x.ofLp)
      (D + s • gaussianEnsemble β n y.ofLp), sub_self, norm_zero]
    positivity
  have hx := isHermitian_add_smul_gaussianEnsemble hD β s x.ofLp
  have hy := isHermitian_add_smul_gaussianEnsemble hD β s y.ofLp
  rw [← resolventTransform_spectralMeasure _ hx (hx.notMem_spectrum_of_im_ne_zero hz),
    ← resolventTransform_spectralMeasure _ hy (hy.notMem_spectrum_of_im_ne_zero hz)]
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast Fin.pos_iff_nonempty.2 hn
  open scoped Matrix.Norms.Frobenius in
  have hF := lipschitzWith_iff_norm_sub_le.1 (lipschitzWith_gaussianEnsemble β n) x y
  refine (norm_resolventTransform_spectralMeasure_sub_le_frobenius hx hy hz).trans ?_
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Fintype.card_fin]
  calc |z.im|⁻¹ ^ 2 * (‖s‖ * ‖gaussianEnsemble β n x.ofLp - gaussianEnsemble β n y.ofLp‖) / √n
      ≤ |z.im|⁻¹ ^ 2 * (‖s‖ * ((NNReal.sqrt 2 / NNReal.sqrt n : ℝ≥0) * ‖x - y‖)) / √n := by
        gcongr
    _ = |z.im|⁻¹ ^ 2 * ‖s‖ * (√2 / (√n * √n)) * ‖x - y‖ := by
        push_cast
        field_simp
    _ = _ := by
        rw [Real.mul_self_sqrt hn₀.le]
        push_cast
        rw [Real.norm_eq_abs z.im]

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Fin n × Fin n → ℝ}

/-- **Fluctuations of the normalized resolvent trace.** Let `G` have independent standard Gaussian
coordinates and let `D` be Hermitian. The mean absolute deviation of the normalized resolvent trace
of `D + s gaussianEnsemble β n G` at a non-real `z` is at most `2 |s| / (n (Im z)²)`, by the
Gaussian Poincaré inequality. -/
theorem integral_norm_normalizedResolventTrace_add_smul_gaussianEnsemble_sub_le
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) (hD : D.IsHermitian) (s : ℝ)
    (hz : z.im ≠ 0) :
    ∫ ω, ‖(D + s • gaussianEnsemble β n (G ω)).normalizedResolventTrace z -
        ∫ ω', (D + s • gaussianEnsemble β n (G ω')).normalizedResolventTrace z ∂P‖ ∂P ≤
      2 * |s| / (n * z.im ^ 2) := by
  let F : EuclideanSpace ℝ (Fin n × Fin n) → ℂ := fun x ↦
    (D + s • gaussianEnsemble β n x.ofLp).normalizedResolventTrace z
  have hF : LipschitzWith _ F :=
    lipschitzWith_normalizedResolventTrace_add_smul_gaussianEnsemble β hD s hz
  have hL : MemLp F 2 (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))) :=
    MemLp.of_bound hF.continuous.aestronglyMeasurable |z.im|⁻¹ (.of_forall fun x ↦ by
      dsimp only [F]
      rw [normalizedResolventTrace_eq_normalizedTraceCLM]
      exact (norm_normalizedTraceCLM_apply_le _).trans
        ((isHermitian_add_smul_gaussianEnsemble hD β s x.ofLp).l2_opNorm_inv_sub_smul_one_le hz))
  have hY := hG.toLp_stdGaussian
  have hmean := hY.integral_comp hF.continuous.aestronglyMeasurable
  have hdev := hY.integral_comp (f := fun x ↦ ‖F x - ∫ y, F y ∂stdGaussian _‖)
    (hF.continuous.sub continuous_const).norm.aestronglyMeasurable
  simp only [Function.comp_def] at hmean hdev
  have hsq := (poincareInequality_stdGaussian (EuclideanSpace ℝ (Fin n × Fin n)))
    |>.integral_norm_sub_integral_sq_le_of_lipschitzWith zero_le_one hF
  have hcs := Integrable.abs_integral_le_sqrt_integral_sq
    (hL.sub (memLp_const (∫ y, F y ∂stdGaussian _))).norm.integrable_sq prob_le_one
  refine (Eq.trans ?_ hdev).trans_le
    (((le_abs_self _).trans hcs).trans (Real.sqrt_le_iff.2 ⟨?_, ?_⟩))
  · rw [← hmean]
  · exact div_nonneg (by positivity) (mul_nonneg n.cast_nonneg (sq_nonneg _))
  refine hsq.trans_eq ?_
  push_cast
  rw [Real.norm_eq_abs, Real.norm_eq_abs, inv_pow, sq_abs]
  linear_combination (2 * ((z.im ^ 2)⁻¹ * |s| / n) ^ 2) * Real.sq_sqrt zero_le_two

end ProbabilityTheory.HasLaw

namespace TauCeti.Probability

/-- The error term of the master equation is `O(1 / n)`. -/
private theorem norm_integral_smul_add_covarianceRemainder_mul_le (β : ℕ) (hD : D.IsHermitian)
    (s : ℝ) (hz : 0 < z.im) :
    ‖∫ g, ((normalizedTraceCLM (deformedResolvent β D s z g) -
          ∫ g', normalizedTraceCLM (deformedResolvent β D s z g')
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) • deformedResolvent β D s z g +
        covarianceRemainder β (deformedResolvent β D s z g) * deformedResolvent β D s z g)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)‖ ≤ (1 + 2 * |s| / z.im) / (n * z.im ^ 2) := by
  set γ : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  set R := deformedResolvent β D s z
  set M := ∫ g', normalizedTraceCLM (R g') ∂γ
  have hRb (g : Fin n × Fin n → ℝ) : ‖R g‖ ≤ z.im⁻¹ := by
    simpa only [abs_of_pos hz] using norm_deformedResolvent_le β hD s hz.ne' g
  have hm : Integrable (fun g ↦ normalizedTraceCLM (R g)) γ :=
    (normalizedTraceCLM (n := Fin n) (𝕜 := ℂ)).integrable_comp
      (integrable_deformedResolvent β hD s hz.ne')
  have hdev : ∫ g, ‖normalizedTraceCLM (R g) - M‖ ∂γ ≤ 2 * |s| / (n * z.im ^ 2) := by
    have h := (HasLaw.id (μ := γ))
      |>.integral_norm_normalizedResolventTrace_add_smul_gaussianEnsemble_sub_le (β := β) hD s
        hz.ne'
    simpa only [← normalizedTraceCLM_deformedResolvent, id_eq] using h
  have hdi : Integrable (fun g ↦ ‖normalizedTraceCLM (R g) - M‖) γ :=
    (hm.sub (integrable_const M)).norm
  have hint : Integrable
      (fun g ↦ ‖normalizedTraceCLM (R g) - M‖ * z.im⁻¹ + z.im⁻¹ / n * z.im⁻¹) γ :=
    (hdi.mul_const _).add (integrable_const _)
  refine (norm_integral_le_of_norm_le hint (.of_forall fun g ↦ ?_)).trans ?_
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      gcongr
      exact hRb g
    · exact norm_mul_le_of_le ((norm_covarianceRemainder_le β _).trans (by gcongr; exact hRb g))
        (hRb g)
  · rw [integral_add (hdi.mul_const _) (integrable_const _), integral_mul_const, integral_const,
      probReal_univ, one_smul]
    refine (add_le_add_left (mul_le_mul_of_nonneg_right hdev (inv_nonneg.2 hz.le)) _).trans_eq ?_
    field_simp
    ring

/-- The master equation with the centred trace: the mean `M` of the normalized trace moves into the
spectral parameter. -/
private theorem mul_integral_deformedResolvent_eq_one_add (β : ℕ) (hD : D.IsHermitian) (s : ℝ)
    (hz : z.im ≠ 0) :
    (D - (z + s ^ 2 * ∫ g, normalizedTraceCLM (deformedResolvent β D s z g)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) • 1) *
        ∫ g, deformedResolvent β D s z g ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      1 + s ^ 2 • ∫ g, ((normalizedTraceCLM (deformedResolvent β D s z g) -
          ∫ g', normalizedTraceCLM (deformedResolvent β D s z g')
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) • deformedResolvent β D s z g +
        covarianceRemainder β (deformedResolvent β D s z g) * deformedResolvent β D s z g)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hW := mul_integral_deformedResolvent β hD s hz
  set γ : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  set R := deformedResolvent β D s z
  set M := ∫ g', normalizedTraceCLM (R g') ∂γ
  have hR : Integrable R γ := integrable_deformedResolvent β hD s hz
  have hmR : Integrable (fun g ↦ normalizedTraceCLM (R g) • R g) γ := by
    have h := (continuous_add_smul_gaussianEnsemble β D s)
      |>.integrable_normalizedResolventTrace_smul_inv_sub_smul_one (ρ := γ)
        (isHermitian_add_smul_gaussianEnsemble hD β s) hz
    simpa only [← normalizedTraceCLM_deformedResolvent, ← deformedResolvent_apply] using h
  have hrem : Integrable (fun g ↦ covarianceRemainder β (R g) * R g) γ := by
    have hRc : Continuous R := continuous_deformedResolvent β hD s hz
    refine Integrable.of_bound (((continuous_covarianceRemainder β).comp hRc).mul
      hRc).aestronglyMeasurable (|z.im|⁻¹ / n * |z.im|⁻¹) (.of_forall fun g ↦ ?_)
    have hb := norm_deformedResolvent_le β hD s hz g
    exact norm_mul_le_of_le ((norm_covarianceRemainder_le β _).trans (by gcongr)) hb
  have hsplit : ∫ g, (normalizedTraceCLM (R g) • R g + covarianceRemainder β (R g) * R g) ∂γ =
      ∫ g, ((normalizedTraceCLM (R g) - M) • R g + covarianceRemainder β (R g) * R g) ∂γ +
        M • ∫ g, R g ∂γ := by
    rw [← integral_smul, ← integral_add]
    · exact integral_congr_ae (.of_forall fun g ↦ by module)
    · refine (hmR.sub (hR.smul M)).add hrem |>.congr (.of_forall fun g ↦ ?_)
      simp [sub_smul]
    · exact hR.smul M
  rw [hsplit] at hW
  rw [add_smul, ← sub_sub, sub_mul, hW, smul_one_mul, smul_add, mul_smul, ← Complex.ofReal_pow,
    Complex.coe_smul]
  abel

/-- The mean resolvent of `D + s H` is close to the resolvent of `D` at the shifted point, under
the Gaussian law of the coordinates. -/
private theorem norm_integral_deformedResolvent_sub_le (β : ℕ) (hD : D.IsHermitian) (s : ℝ)
    (hz : 0 < z.im) :
    ‖∫ g, deformedResolvent β D s z g ∂(Measure.pi fun _ ↦ gaussianReal 0 1) -
        (D - (z + s ^ 2 * ∫ g, normalizedTraceCLM (deformedResolvent β D s z g)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) • 1)⁻¹‖ ≤
      s ^ 2 * (1 + 2 * |s| / z.im) / (n * z.im ^ 3) := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · rw [Subsingleton.elim (_ - _) (0 : Matrix (Fin n) (Fin n) ℂ), norm_zero]
    positivity
  have hE := norm_integral_smul_add_covarianceRemainder_mul_le β hD s hz
  have hΔ := mul_integral_deformedResolvent_eq_one_add β hD s hz.ne'
  have hM := (continuous_add_smul_gaussianEnsemble β D s).im_integral_normalizedResolventTrace_pos
    (ρ := Measure.pi fun _ ↦ gaussianReal 0 1) (isHermitian_add_smul_gaussianEnsemble hD β s) hz
  simp only [← normalizedTraceCLM_deformedResolvent] at hM
  set M := ∫ g, normalizedTraceCLM (deformedResolvent β D s z g)
    ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
  set w := z + s ^ 2 * M with hw_def
  have hwim : z.im ≤ w.im := by
    rw [hw_def, ← Complex.ofReal_pow]
    exact im_le_im_add_mul_of_nonneg (t := ⟨s ^ 2, sq_nonneg s⟩) hM.le
  have hw : 0 < w.im := hz.trans_le hwim
  have hu := (isUnit_iff_isUnit_det _).1 (hD.isUnit_sub_smul_one_of_im_ne_zero (z := w) hw.ne')
  rw [← nonsing_inv_mul_cancel_left (A := D - w • 1)
    (∫ g, deformedResolvent β D s z g ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) hu, hΔ, mul_add,
    mul_one, add_sub_cancel_left]
  have hQn : ‖(D - w • 1)⁻¹‖ ≤ z.im⁻¹ := by
    refine (hD.l2_opNorm_inv_sub_smul_one_le hw.ne').trans ?_
    rw [RCLike.im_eq_complex_im, abs_of_pos hw]
    exact inv_anti₀ hz hwim
  refine (norm_mul_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg s)]
  calc _ ≤ z.im⁻¹ * (s ^ 2 * ((1 + 2 * |s| / z.im) / (n * z.im ^ 2))) := by gcongr
    _ = _ := by ring

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Fin n × Fin n → ℝ}

/-- In positive dimension, the mean normalized resolvent trace of `D + s gaussianEnsemble β n G` has
positive imaginary part at every point of the upper half-plane. -/
theorem im_integral_normalizedResolventTrace_add_smul_gaussianEnsemble_pos
    [Nonempty (Fin n)]
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) (hD : D.IsHermitian) (s : ℝ)
    (hz : 0 < z.im) :
    0 < (∫ ω, (D + s • gaussianEnsemble β n (G ω)).normalizedResolventTrace z ∂P).im := by
  have hA := continuous_add_smul_gaussianEnsemble β D s
  have hAH := isHermitian_add_smul_gaussianEnsemble hD β s
  have h := hG.integral_comp
    (f := fun g ↦ (D + s • gaussianEnsemble β n g).normalizedResolventTrace z)
    (hA.integrable_normalizedResolventTrace hAH hz.ne').aestronglyMeasurable
  simp only [Function.comp_def] at h
  rw [h]
  exact hA.im_integral_normalizedResolventTrace_pos hAH hz

/-- **The mean resolvent of a deformed Gaussian ensemble.** Let `G` have independent standard
Gaussian coordinates, let `D` be a Hermitian `n × n` matrix and let `Im z > 0`. With `R` the
resolvent at `z` of `D + s gaussianEnsemble β n G` and `M` the mean of its normalized trace, the
mean of `R` is within `s² (1 + 2 |s| / Im z) / (n (Im z)³)` of the resolvent of `D` at the point
`z + s² M`, in operator norm and uniformly in `D`. -/
theorem norm_integral_inv_add_smul_gaussianEnsemble_sub_le
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) (hD : D.IsHermitian) (s : ℝ)
    (hz : 0 < z.im) :
    ‖∫ ω, (D + s • gaussianEnsemble β n (G ω) - z • 1)⁻¹ ∂P -
        (D - (z + s ^ 2 * ∫ ω, (D + s • gaussianEnsemble β n (G ω)).normalizedResolventTrace z ∂P) •
          1)⁻¹‖ ≤ s ^ 2 * (1 + 2 * |s| / z.im) / (n * z.im ^ 3) := by
  have hRc := continuous_deformedResolvent β hD s hz.ne'
  have h₁ := hG.integral_comp (f := deformedResolvent β D s z) hRc.aestronglyMeasurable
  have h₂ := hG.integral_comp (f := fun g ↦ normalizedTraceCLM (deformedResolvent β D s z g))
    (normalizedTraceCLM.continuous.comp hRc).aestronglyMeasurable
  have h := norm_integral_deformedResolvent_sub_le β hD s hz
  rw [← h₁, ← h₂] at h
  simpa only [Function.comp_apply, deformedResolvent_apply,
    normalizedResolventTrace_eq_normalizedTraceCLM] using h

/-- **The approximate Pastur equation in finite dimension.** Let `G` have independent standard
Gaussian coordinates, let `D` be a Hermitian `n × n` matrix and let `Im z > 0`. The mean `M` of the
normalized resolvent trace of `D + s gaussianEnsemble β n G` at `z` solves the equation
`M = m_D(z + s² M)`, where `m_D` is the normalized resolvent trace of `D`, up to an error
`s² (1 + 2 |s| / Im z) / (n (Im z)³)`. -/
theorem norm_integral_normalizedResolventTrace_add_smul_gaussianEnsemble_sub_le
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) (hD : D.IsHermitian) (s : ℝ)
    (hz : 0 < z.im) :
    ‖∫ ω, (D + s • gaussianEnsemble β n (G ω)).normalizedResolventTrace z ∂P -
        D.normalizedResolventTrace
          (z + s ^ 2 * ∫ ω, (D + s • gaussianEnsemble β n (G ω)).normalizedResolventTrace z ∂P)‖ ≤
      s ^ 2 * (1 + 2 * |s| / z.im) / (n * z.im ^ 3) := by
  have hR : Integrable (fun ω ↦ (D + s • gaussianEnsemble β n (G ω) - z • 1)⁻¹) P := by
    have := hG.isProbabilityMeasure
    exact hG.integrable_comp ((continuous_add_smul_gaussianEnsemble β D s)
      |>.integrable_inv_sub_smul_one (isHermitian_add_smul_gaussianEnsemble hD β s) hz.ne')
  refine le_trans ?_ (hG.norm_integral_inv_add_smul_gaussianEnsemble_sub_le (β := β) hD s hz)
  refine le_trans (le_of_eq ?_) (norm_normalizedTraceCLM_apply_le _)
  rw [map_sub, ← ContinuousLinearMap.integral_comp_comm _ hR]
  simp only [normalizedResolventTrace_eq_normalizedTraceCLM]

end ProbabilityTheory.HasLaw

namespace TauCeti.Probability

/-! ### The mean resolvent as the dimension grows -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
  {D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {ν : ProbabilityMeasure ℝ} {t : ℝ≥0} {m : ℂ}

/-- The error bound of the approximate Pastur equation tends to `0` as the dimension grows. -/
private theorem tendsto_error_bound (t : ℝ≥0) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ (t : ℝ) * (1 + 2 * |√(t : ℝ)| / z.im) /
      ((n + 1 : ℕ) * z.im ^ 3)) atTop (𝓝 0) := by
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    |>.inv_tendsto_atTop.const_mul ((t : ℝ) * (1 + 2 * |√(t : ℝ)| / z.im) / z.im ^ 3)
  rw [mul_zero] at h
  refine h.congr fun n ↦ ?_
  simp only [Pi.inv_apply, Function.comp_apply]
  rw [← div_eq_mul_inv, div_div, mul_comm (z.im ^ 3)]

/-- **Pastur's equation for the mean resolvent trace.** Let `D n` be Hermitian matrices of size
`N = n + 1` whose spectral measures tend weakly to `ν`, and let each array `G n` have independent
standard Gaussian coordinates. For `Im z > 0` the mean normalized resolvent trace of
`D n + √t gaussianEnsemble β N (G n)` at `z` tends to the solution `m` of the Pastur equation
`m = ∫ (x - z - t m)⁻¹ dν(x)`. No bound on the norms of the `D n` is needed. -/
theorem tendsto_integral_normalizedResolventTrace_add_smul_gaussianEnsemble
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν)) (hz : 0 < z.im)
    (hm : IsPasturSolution (ν : Measure ℝ) t z m) :
    Tendsto (fun n ↦
      ∫ ω, (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω)).normalizedResolventTrace z ∂P)
      atTop (𝓝 m) := by
  have him (n : ℕ) := (hG n)
    |>.im_integral_normalizedResolventTrace_add_smul_gaussianEnsemble_pos (β := β) (hD n)
      √(t : ℝ) hz
  refine hm.tendsto_of_tendsto_sub (ν := ν.toFiniteMeasure) hz
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1 hν)
    tendsto_const_nhds tendsto_const_nhds (.of_forall fun n ↦ (him n).le) ?_
  refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_error_bound t z)
  have h := (hG n).norm_integral_normalizedResolventTrace_add_smul_gaussianEnsemble_sub_le (β := β)
    (hD n) √(t : ℝ) hz
  have hw : 0 < (z + t * ∫ ω, (D n + √(t : ℝ) • gaussianEnsemble β (n + 1)
      (G n ω)).normalizedResolventTrace z ∂P).im :=
    hz.trans_le (im_le_im_add_mul_of_nonneg (him n).le)
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
  rw [resolventTransform_spectralMeasure _ _ ((hD n).notMem_spectrum_of_im_ne_zero hw.ne')]
  rwa [← Complex.ofReal_pow, Real.sq_sqrt t.coe_nonneg] at h

/-- **The deterministic equivalent of the mean resolvent.** Let `D n` be Hermitian matrices of size
`N = n + 1` whose spectral measures tend weakly to `ν`, and let each array `G n` have independent
standard Gaussian coordinates. For `Im z > 0` and the solution `m` of the Pastur equation
`m = ∫ (x - z - t m)⁻¹ dν(x)`, the mean of the resolvent of `D n + √t gaussianEnsemble β N (G n)`
at `z` is asymptotic, in operator norm, to the resolvent of `D n` at `z + t m`. -/
theorem tendsto_norm_integral_inv_add_smul_gaussianEnsemble_sub
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν)) (hz : 0 < z.im)
    (hm : IsPasturSolution (ν : Measure ℝ) t z m) :
    Tendsto (fun n ↦ ‖∫ ω, (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ ∂P -
      (D n - (z + t * m) • 1)⁻¹‖) atTop (𝓝 0) := by
  set M : ℕ → ℂ := fun n ↦
    ∫ ω, (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω)).normalizedResolventTrace z ∂P
  have hM : Tendsto M atTop (𝓝 m) :=
    tendsto_integral_normalizedResolventTrace_add_smul_gaussianEnsemble hG hD hν hz hm
  have hbound : Tendsto (fun n ↦ z.im⁻¹ * ‖(t : ℂ) * (M n - m)‖ * z.im⁻¹) atTop (𝓝 0) := by
    simpa using (((hM.sub_const m).const_mul (t : ℂ)).norm.const_mul z.im⁻¹).mul_const z.im⁻¹
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [add_zero] using (tendsto_error_bound t z).add hbound)
  have him : 0 < (M n).im :=
    (hG n).im_integral_normalizedResolventTrace_add_smul_gaussianEnsemble_pos (hD n) √(t : ℝ) hz
  have h₁ := (hG n).norm_integral_inv_add_smul_gaussianEnsemble_sub_le (β := β) (hD n) √(t : ℝ) hz
  rw [← Complex.ofReal_pow, Real.sq_sqrt t.coe_nonneg] at h₁
  have hle := im_le_im_add_mul_of_nonneg (t := t) (z := z) him.le
  have hw₁ : 0 < (z + t * M n).im := hz.trans_le hle
  have hw₂ : 0 < (z + t * m).im := hz.trans_le hm.im_le_im_add_mul
  have h₂ := (hD n).norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter
    (z := z + t * M n) (w := z + t * m) hw₁.ne' hw₂.ne'
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ (h₂.trans ?_))
  · exact h₁
  · simp only [RCLike.im_eq_complex_im]
    rw [abs_of_pos hw₁, abs_of_pos hw₂, add_sub_add_left_eq_sub, ← mul_sub]
    gcongr
    exact hm.im_le_im_add_mul

end TauCeti.Probability
