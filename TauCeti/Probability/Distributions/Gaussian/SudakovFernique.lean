/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Interpolation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative
import TauCeti.Analysis.SpecialFunctions.Log.SoftMaximum
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# The Sudakov–Fernique inequality

`Matrix.PosSemidef.sudakov_fernique` compares the expected coordinate maxima of centred
Gaussian vectors, applying Gaussian interpolation to the log-sum-exp soft maximum.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  Theorem 7.2.11 (Sudakov–Fernique inequality).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegative entry combinations `A i i + A j j - 2 * A i j` give a
nonnegative Hessian contraction. -/
private lemma sum_sum_mul_iteratedFDeriv_two_softMaximum_single_nonneg {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i i + A j j - 2 * A i j)
    {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ ι) :
    0 ≤ ∑ i, ∑ j, A i j * iteratedFDeriv ℝ 2 (softMaximum β) x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  let p := softWeight β x
  have hp : ∑ i, p i = 1 := sum_softWeight β x
  simp only [iteratedFDeriv_two_softMaximum_single, mul_left_comm _ β, ← Finset.mul_sum]
  refine mul_nonneg hβ ?_
  have hdiag : (∑ i, ∑ j, A i i * (p i * p j)) = ∑ i, A i i * p i := by
    simp only [← mul_assoc, ← Finset.mul_sum, hp, mul_one]
  have hdiag' : (∑ i, ∑ j, A j j * (p i * p j)) = ∑ i, A i i * p i := by
    rw [Finset.sum_comm, ← hdiag]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (p j)]
  have hh : 0 ≤ ∑ i, ∑ j, (A i i + A j j - 2 * A i j) * (p i * p j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hA i j) (mul_nonneg (softWeight_nonneg β x i) (softWeight_nonneg β x j))
  -- Evaluate the diagonal sums before factoring out the common coefficient of the mixed sum.
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiag, hdiag'] at hh
  have hmixed : 0 ≤ (∑ i, A i i * p i) + (∑ i, A i i * p i) -
      2 * ∑ i, ∑ j, A i j * (p i * p j) := by
    simpa only [mul_assoc, ← Finset.mul_sum] using hh
  simp only [p] at hmixed
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  linarith only [hmixed]

/-- **Sudakov–Fernique inequality** (Vershynin, Theorem 7.2.11). If the entry combinations
`S i i + S j j - 2 * S i j` are bounded by the corresponding combinations for a positive
semidefinite `T`, the expected coordinate maximum under `multivariateGaussian 0 S` is at most
that under `multivariateGaussian 0 T`. When `S` is positive semidefinite the hypothesis
compares the two laws' increment variances; otherwise the law for `S` is Dirac at zero. -/
theorem Matrix.PosSemidef.sudakov_fernique [Nonempty ι] {S T : Matrix ι ι ℝ} (hT : T.PosSemidef)
    (h : ∀ i j, S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j) :
    (∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S) ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 T := by
  let m (x : EuclideanSpace ℝ ι) := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
  let L (i : ι) := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : ι ↦ ℝ) i
  have hL (A : Matrix ι ι ℝ) (i : ι) : Integrable (L i) (multivariateGaussian 0 A) :=
    (L i).integrable_comp IsGaussian.integrable_id
  have hm (A : Matrix ι ι ℝ) : Integrable m (multivariateGaussian 0 A) :=
    integrable_finset_sup' Finset.univ_nonempty fun i _ ↦ hL A i
  by_cases hS : S.PosSemidef
  swap
  · rw [multivariateGaussian_of_not_posSemidef 0 hS, integral_dirac]
    let i : ι := Classical.arbitrary ι
    have hz : (∫ x, L i x ∂multivariateGaussian 0 T) = 0 := by
      simpa only [id_eq, integral_id_multivariateGaussian, map_zero] using
        (L i).integral_comp_comm (μ := multivariateGaussian 0 T) IsGaussian.integrable_id
    simpa using hz ▸ integral_mono (hL T i) (hm T) fun x ↦ Finset.le_sup' x (Finset.mem_univ i)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlog : 0 ≤ Real.log (Fintype.card ι : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  let β := (Real.log (Fintype.card ι : ℝ) + 1) / ε
  have hβ : 0 < β := div_pos (add_pos_of_nonneg_of_pos hlog zero_lt_one) hε
  have hd := norm_iteratedFDeriv_two_softMaximum_le (ι := ι) hβ.le
  have hf := contDiff_softMaximum (ι := ι) β
  have hi (A : Matrix ι ι ℝ) : Integrable (softMaximum β) (multivariateGaussian 0 A) :=
    IsGaussian.integrable_of_norm_le_quadratic
      (differentiable_softMaximum β).continuous.aestronglyMeasurable _ _ _
      (hf.norm_le_of_norm_iteratedFDeriv_two_le hd)
  have hcomp := integral_le_integral_multivariateGaussian_of_sum_nonneg hT hS hf ⟨_, hd⟩
    (sum_sum_mul_iteratedFDeriv_two_softMaximum_single_nonneg (A := T - S) (fun i j ↦ by
      simp only [Matrix.sub_apply]; linarith [h i j]) hβ.le)
  have herr : Real.log (Fintype.card ι : ℝ) / β ≤ ε := by
    rw [div_le_iff₀ hβ, mul_comm, div_mul_cancel₀ _ hε.ne']; linarith
  calc
    ∫ x, m x ∂multivariateGaussian 0 S ≤ ∫ x, softMaximum β x ∂multivariateGaussian 0 S :=
      integral_mono (hm S) (hi S) fun x ↦ sup'_le_softMaximum hβ x
    _ ≤ ∫ x, softMaximum β x ∂multivariateGaussian 0 T := hcomp
    _ ≤ ∫ x, m x + ε ∂multivariateGaussian 0 T :=
      integral_mono (hi T) ((hm T).add (integrable_const _)) fun x ↦
        (softMaximum_le_sup'_add_log_card_div hβ.ne' x).trans (add_le_add_right herr _)
    _ = _ := by rw [integral_add (hm T) (integrable_const ε)]; simp [m]
