/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.RandomSums.FirstChaos.Basic
public import TauCeti.Probability.RandomSums.Realization
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.Probability.Distributions.Exponential.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
import TauCeti.Probability.HasLaw

/-!
# Real signs versus circular Gaussians in the complex supremum plane

Consider the two vectors `(1, 1)` and `(1, -1)` in `ℂ × ℂ` with the maximum norm.
Every real sign sum has norm two. For independent standard circular Gaussian
coefficients, the two squared coordinate moduli are independent exponentials of mean
two. Their maximum has mean three.

Thus replacing circular Gaussians by real signs while retaining the coefficients has
operator norm at least `2 / √3` on these two coordinates in `L²`. This exceeds the
reciprocal mean modulus of a circular Gaussian, the bound for replacement by uniform
phases. The example distinguishes the two choices of units in the coefficient space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1 and 6.3, on comparison and completed coefficient spaces.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal Matrix

namespace TauCeti.Examples.RandomSums

/-- The two columns of the unnormalized Hadamard matrix in the complex supremum plane. -/
def hadamardPair : Fin 2 → ℂ × ℂ := ![(1, 1), (1, -1)]

/-- The two vectors in order. -/
theorem hadamardPair_def : hadamardPair = ![(1, 1), (1, -1)] := (rfl)

@[simp] theorem hadamardPair_zero : hadamardPair 0 = (1, 1) := (rfl)
@[simp] theorem hadamardPair_one : hadamardPair 1 = (1, -1) := (rfl)

/-- The random sum has the sum and difference of the scalar coefficients as coordinates. -/
theorem sum_smul_hadamardPair (z : Fin 2 → ℂ) :
    ∑ i, z i • hadamardPair i = (z 0 + z 1, z 0 - z 1) := by
  ext <;> simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- The supremum norm is two for every choice of the two signs. -/
theorem norm_sum_smul_hadamardPair_of_sign {z : Fin 2 → ℂ} (hz : ∀ i, z i = 1 ∨ z i = -1) :
    ‖∑ i, z i • hadamardPair i‖ = 2 := by
  rw [sum_smul_hadamardPair, Prod.norm_def]
  rcases hz 0 with h₀ | h₀ <;> rcases hz 1 with h₁ | h₁ <;> norm_num [h₀, h₁]

/-- The norm of the sum is two for any pair of signs, even dependent or biased ones. -/
theorem eLpNorm_sum_smul_hadamardPair_of_ae_sign
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {u : Fin 2 → Ω → ℂ} (hu : ∀ i, AEStronglyMeasurable (u i) Q)
    (hs : ∀ᵐ ω ∂Q, ∀ i, u i ω = 1 ∨ u i ω = -1) {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (fun ω ↦ ∑ i, u i ω • hadamardPair i) p Q = 2 := by
  refine (eLpNorm_congr_norm_ae (g := fun _ ↦ (2 : ℝ))
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hu i).smul_const _)
    aestronglyMeasurable_const ?_).trans ?_
  · filter_upwards [hs] with ω hω
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact norm_sum_smul_hadamardPair_of_sign (z := fun i ↦ u i ω) hω
  · rw [eLpNorm_const_of_isProbabilityMeasure _ hp, ← ofReal_norm]
    norm_num

/-- Every positive moment norm of the real sign sum is two, including the essential supremum. -/
theorem lawNorm_rademacherMeasure_hadamardPair {p : ℝ≥0∞} (hp : p ≠ 0) :
    rademacherMeasure.lawNorm p hadamardPair = 2 := by
  have h : ∀ᵐ x ∂rademacherMeasure, x = 1 ∨ x = -1 :=
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (by simp)
  rw [Measure.lawNorm_def]
  simp only [← Complex.coe_smul]
  refine eLpNorm_sum_smul_hadamardPair_of_ae_sign
    (u := fun i (z : Fin 2 → ℝ) ↦ (z i : ℂ))
    (fun i ↦ (Complex.continuous_ofReal.comp
      (continuous_apply (A := fun _ : Fin 2 ↦ ℝ) i)).aestronglyMeasurable) ?_ hp
  filter_upwards [Measure.ae_pi_of_ae (μ := fun _ : Fin 2 ↦ rademacherMeasure)
    (p := fun _ x ↦ x = 1 ∨ x = -1) fun _ ↦ h] with z hz i
  rcases hz i with hi | hi <;> simp [hi]

/-- The normalized sum and difference of independent standard circular Gaussians are
again independent standard circular Gaussians. -/
theorem hasLaw_add_sub_div_sqrt_two_properComplexGaussianScalar :
    HasLaw (fun z : Fin 2 → ℂ ↦ ![(z 0 + z 1) / ↑(√2), (z 0 - z 1) / ↑(√2)])
      (Measure.pi fun _ : Fin 2 ↦ properComplexGaussianScalar)
      (Measure.pi fun _ : Fin 2 ↦ properComplexGaussianScalar) := by
  let c : ℂ := (↑(√2) : ℂ)⁻¹
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![c, c; c, -c]
  have hc : c * c = 1 / 2 := by
    unfold c
    rw [← sq, inv_pow, ← Complex.ofReal_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  have hH : H * Hᴴ = 1 := by
    have hc' : starRingEnd ℂ c = c := by simp [c]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, Matrix.mul_apply, Fin.sum_univ_two, hc', hc, Matrix.one_apply]
  have hU : HasLaw (fun z ↦ H *ᵥ z) (Measure.pi fun _ ↦ properComplexGaussianScalar)
      (Measure.pi fun _ ↦ properComplexGaussianScalar) :=
    ⟨(continuous_const.matrix_mulVec continuous_id).aemeasurable,
      map_mulVec_pi_properComplexGaussianScalar_of_mul_conjTranspose_eq_one H hH⟩
  refine hU.congr (.of_forall fun z ↦ ?_)
  funext i
  fin_cases i <;>
    simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, div_eq_mul_inv] <;> ring

/-- The squared moduli of the two coordinates of the circular Gaussian sum are independent
exponentials of rate `1 / 2`. -/
theorem hasLaw_norm_sq_add_sub_properComplexGaussianScalar :
    HasLaw (fun z : Fin 2 → ℂ ↦ ![‖z 0 + z 1‖ ^ 2, ‖z 0 - z 1‖ ^ 2])
      (Measure.pi fun _ : Fin 2 ↦ expMeasure (1 / 2))
      (Measure.pi fun _ : Fin 2 ↦ properComplexGaussianScalar) := by
  obtain ⟨hi, hl⟩ := hasLaw_pi_iff.mp hasLaw_add_sub_div_sqrt_two_properComplexGaussianScalar
  let f (z : Fin 2 → ℂ) := ![(z 0 + z 1) / ↑(√2), (z 0 - z 1) / ↑(√2)]
  have hm (i : Fin 2) : HasLaw (fun z ↦ 2 * ‖f z i‖ ^ 2) (expMeasure (1 / 2))
      (Measure.pi fun _ ↦ properComplexGaussianScalar) :=
    ((HasLaw.mk (by fun_prop) map_norm_sq_properComplexGaussianScalar).fun_comp
      (hl i)).const_mul_expMeasure two_pos
  refine ((hi.comp (fun _ z ↦ 2 * ‖z‖ ^ 2) (fun _ ↦ by fun_prop)).hasLaw_pi hm).congr
    (.of_forall fun z ↦ ?_)
  have he (v : ℂ) : ‖v‖ ^ 2 = 2 * ‖v / ↑(√2)‖ ^ 2 := by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel₀ _ (by norm_num)]
  funext i
  fin_cases i
  · exact he (z 0 + z 1)
  · exact he (z 0 - z 1)

/-- The circular Gaussian sum has squared supremum norm of mean three. -/
theorem integral_norm_sq_sum_smul_hadamardPair :
    ∫ z : Fin 2 → ℂ, ‖∑ i, z i • hadamardPair i‖ ^ 2
      ∂Measure.pi (fun _ ↦ properComplexGaussianScalar) = 3 := by
  have : IsProbabilityMeasure (expMeasure (1 / 2)) := isProbabilityMeasure_expMeasure (by norm_num)
  obtain ⟨hi, hl⟩ := hasLaw_pi_iff.mp hasLaw_norm_sq_add_sub_properComplexGaussianScalar
  have hm := (hl 0).integral_max_expMeasure_of_indepFun (hl 1)
    (hi.indepFun (by decide : (0 : Fin 2) ≠ 1))
  simp only [sum_smul_hadamardPair, Prod.norm_def,
    max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _)]
  norm_num at hm
  exact hm

/-- The two columns have circular Gaussian second moment norm `√3`. -/
theorem lawNorm_properComplexGaussianScalar_two_hadamardPair :
    properComplexGaussianScalar.lawNorm 2 hadamardPair = ENNReal.ofReal √3 := by
  have hm := (memLp_id_properComplexGaussianScalar 2 ENNReal.ofNat_ne_top).sum_smul_pi hadamardPair
  rw [Measure.lawNorm_def, hm.eLpNorm_two_eq_ofReal_sqrt_integral,
    integral_norm_sq_sum_smul_hadamardPair]

/-- On the two columns, the ratio of the sign norm to the circular Gaussian norm at
exponent two strictly exceeds the reciprocal mean modulus of the circular Gaussian. -/
theorem inv_integral_norm_lt_lawNorm_ratio :
    (∫ z, ‖z‖ ∂properComplexGaussianScalar)⁻¹ <
      (rademacherMeasure.lawNorm 2 hadamardPair).toReal /
        (properComplexGaussianScalar.lawNorm 2 hadamardPair).toReal := by
  rw [lawNorm_rademacherMeasure_hadamardPair two_ne_zero,
    lawNorm_properComplexGaussianScalar_two_hadamardPair, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat, integral_norm_properComplexGaussianScalar, inv_div]
  exact div_lt_div_of_pos_left two_pos (by positivity) (sqrt_lt_sqrt (by norm_num) pi_gt_three)

/-- Even on two coordinates, a map from the circular Gaussian coefficient space to the
real sign space preserving the generators has operator norm at least `2 / √3`.
The signs may be dependent and may live on a different probability space. -/
theorem two_div_sqrt_three_le_norm_of_map_chaosTerm
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {a : Fin 2 → Lp ℂ 2 P} {b : Fin 2 → Lp ℂ 2 Q}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) P)
    (ha : ∀ i, HasLaw (a i) properComplexGaussianScalar P)
    (hb : ∀ᵐ ω ∂Q, ∀ i, b i ω = 1 ∨ b i ω = -1)
    {T : firstChaos a (ℂ × ℂ) →L[ℂ] firstChaos b (ℂ × ℂ)}
    (hT : ∀ i, T (chaosTerm a i (hadamardPair i)) = chaosTerm b i (hadamardPair i)) :
    2 / √3 ≤ ‖T‖ := by
  have hsign := eLpNorm_sum_smul_hadamardPair_of_ae_sign (u := fun i ↦ ⇑(b i))
    (fun i ↦ Lp.aestronglyMeasurable _) hb (p := 2) two_ne_zero
  have h := T.le_opENorm (∑ i, chaosTerm a i (hadamardPair i))
  simp only [map_sum, hT, eNorm_sum_chaosTerm, hi.eLpNorm_sum_smul_eq_lawNorm ha,
    hsign, lawNorm_properComplexGaussianScalar_two_hadamardPair] at h
  apply (div_le_iff₀ (by positivity : 0 < √3)).2
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, toReal_eNorm,
    ENNReal.toReal_ofReal (sqrt_nonneg _)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top) h

end TauCeti.Examples.RandomSums
