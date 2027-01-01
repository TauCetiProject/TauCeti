/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Bivariate.Basic
public import TauCeti.Probability.Distributions.Gaussian.Interpolation
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.FDeriv.Pi.SeparatedProduct
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Gordon
import TauCeti.Probability.Distributions.Gaussian.Maximum
import TauCeti.Probability.Distributions.Gaussian.MomentRecursion
import TauCeti.Probability.Distributions.Gaussian.Slepian
import TauCeti.Probability.Distributions.Gaussian.SudakovFernique
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Examples: Gaussian comparison inequalities

Checks for Gaussian interpolation and for the comparison inequalities of Slepian, Sudakov–Fernique,
Gordon and Sudakov. Most of them compare `(g, …, g)`, whose covariance matrix has all entries `1`,
with independent coordinates, whose covariance is the identity matrix; here `g` is a standard
Gaussian.

* Interpolation (`TauCeti.Probability.hasDerivAt_integral_multivariateGaussian_interpolate`): for
  `f x = x i * x j` both sides are `S i j - T i j`. For `f x = exp (x²)`, `S = 1`, `T = 0` the
  expectations exist only for `s < 1 / 2`, so a growth hypothesis is needed.
* The comparison principle
  (`TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg`): the sign
  condition is needed, as `f x = -x²` shows. For nonincreasing `h` the principle shows that the mean
  of `h (x 0) h (x 1)` under a bivariate law increases with the correlation.
* Slepian's lemma (`TauCeti.Probability.slepian`): at correlation `ρ` some coordinate of a bivariate
  vector is nonnegative with probability `3 / 4 - arcsin ρ / (2π)`, which decreases from `3 / 4` at
  `ρ = 0` to `1 / 2` at `ρ = 1`.
* The Sudakov–Fernique inequality (`Matrix.PosSemidef.sudakov_fernique`): the expected maximum is
  `1 / √π` for two independent coordinates and `0` for equal ones, so the increment hypothesis
  cannot be reversed.
* Gordon's inequality (`TauCeti.Probability.gordon_integral`): for two rows of length one it
  compares the expected minima `-1 / √π` and `0`.
* Sudakov's minoration (`Matrix.PosSemidef.sudakov_minoration`): two coordinates show that its
  constant is at most `1 / √(2π log 2)`, and equal coordinates that separation is needed.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Sections 7.2
  and 7.4.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability

namespace TauCeti.Examples.GaussianComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix with all entries `1`, the covariance of `(g, …, g)` for a standard Gaussian `g`, is
positive semidefinite. -/
private theorem posSemidef_of_one {κ : Type*} : (Matrix.of fun _ _ : κ ↦ (1 : ℝ)).PosSemidef :=
  posSemidef_const_one

/-! ### Gaussian interpolation -/

/-- The mean of `x i * x j` under `N(0, S)` is `S i j`. -/
private theorem integral_eval_mul_eval {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    ∫ x, x i * x j ∂multivariateGaussian 0 S = S i j := by
  simpa using integral_eval_mul_prod_multivariateGaussian hS {j} id i

/-- The second partial derivatives of `x ↦ x i * x j`. -/
private theorem iteratedFDeriv_two_eval_mul_eval (i j k l : ι) (x : EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ x i * x j) x
        ![EuclideanSpace.single k 1, EuclideanSpace.single l 1] =
      (Pi.single k 1 : ι → ℝ) i * (Pi.single l 1 : ι → ℝ) j +
        (Pi.single l 1 : ι → ℝ) i * (Pi.single k 1 : ι → ℝ) j := by
  let p (a : ι) : StrongDual ℝ (EuclideanSpace ℝ ι) := EuclideanSpace.proj a
  have h1 : fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ x i * x j) =
      fun y ↦ p i y • p j + p j y • p i := by
    funext y
    exact ((p i).hasFDerivAt.mul (p j).hasFDerivAt).fderiv
  have h2 := ((p i).hasFDerivAt (x := x)).smul_const (p j)
  have h3 := ((p j).hasFDerivAt (x := x)).smul_const (p i)
  rw [iteratedFDeriv_two_apply, h1, (h2.fun_add h3).fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, p, PiLp.proj_apply,
    PiLp.ofLp_single, smul_eq_mul]
  ring

/-- For `f x = x i * x j`, the interpolated expectation `∫ f dN(0, s S + (1 - s) T)` is
`s S i j + (1 - s) T i j`, of derivative `S i j - T i j` in `s`. -/
example {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) (i j : ι) {s : ℝ}
    (hs : s ∈ Set.Icc 0 1) :
    ∫ x, x i * x j ∂multivariateGaussian 0 (s • S + (1 - s) • T) =
      s * S i j + (1 - s) * T i j := by
  rw [integral_eval_mul_eval ((hS.smul hs.1).add (hT.smul (sub_nonneg.2 hs.2)))]
  simp

/-- For `f x = x i * x j`, the right side of the interpolation formula is `S i j - T i j`. The
factor `1 / 2` is needed: each of the two orders of differentiation contributes `S i j - T i j`. -/
example {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) (i j : ι) (t : ℝ) :
    (1 / 2) * ∑ k, ∑ l, (S k l - T k l) *
        ∫ x, iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ x i * x j) x
          ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]
          ∂multivariateGaussian 0 (t • S + (1 - t) • T) = S i j - T i j := by
  have hS' : S j i = S i j := by simpa using hS.isHermitian.apply i j
  have hT' : T j i = T i j := by simpa using hT.isHermitian.apply i j
  simp [iteratedFDeriv_two_eval_mul_eval, mul_add, Finset.sum_add_distrib, Pi.single_apply, hS',
    hT']
  ring

/-- **The growth hypothesis of the interpolation formula is needed.** For one coordinate, `S = 1`,
`T = 0` and the smooth function `f x = exp (x²)`, the expectation of `f` under
`N(0, s S + (1 - s) T) = N(0, s)` exists only for `s < 1 / 2`. -/
theorem integrable_exp_sq_interpolate_iff (s : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ exp (x 0 ^ 2))
      (multivariateGaussian 0 (s • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 - s) • 0)) ↔ s < 1 / 2 := by
  rw [smul_zero, add_zero]
  rcases le_or_gt 0 s with hs | hs
  · have h := (measurePreserving_eval_multivariateGaussian (μ := 0) (Matrix.PosSemidef.one.smul hs)
      (i := (0 : Fin 1))).hasLaw.integrable_exp_mul_sq_gaussianReal_iff 1
    simp only [one_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      coe_toNNReal s hs] at h
    rw [h]
    constructor <;> intro <;> linarith
  · -- For `s < 0` the matrix `s I` is no covariance matrix, and the law is a point mass.
    have hS : ¬(s • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := fun h ↦
      hs.not_ge (by simpa using h.diag_nonneg (i := 0))
    rw [multivariateGaussian_of_not_posSemidef 0 hS]
    exact iff_of_true (integrable_dirac (by finiteness)) (by linarith)

/-- **The sign condition of the comparison principle is needed.** For one coordinate, `S = 1`,
`T = 0` and `f x = -x²`, the sum `∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f` is `-2`, and
`∫ f dN(0, S) = -1 < 0 = ∫ f dN(0, T)`. -/
example :
    (∀ x, ∑ i, ∑ j, ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j - (0 : Matrix (Fin 1) (Fin 1) ℝ) i j) *
      iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ -(x 0 * x 0)) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] = -2) ∧
    ∫ x, -(x 0 * x 0) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1 = -1 ∧
    ∫ x, -(x 0 * x 0) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · have h : iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ -(x 0 * x 0)) x =
        -iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 * x 0) x :=
      iteratedFDeriv_neg_apply
    simp only [h, neg_apply, Finset.univ_unique, Finset.sum_singleton,
      Fin.default_eq_zero, iteratedFDeriv_two_eval_mul_eval]
    norm_num
  · rw [integral_neg, integral_eval_mul_eval Matrix.PosSemidef.one, Matrix.one_apply_eq]
  · rw [integral_neg, integral_eval_mul_eval Matrix.PosSemidef.zero, Matrix.zero_apply, neg_zero]

/-- **Nonincreasing functions of correlated Gaussians.** Let `h` be a nonincreasing `C²` function
with bounded derivatives of order at most two. The Hessian sum of the comparison principle for
`f x = h (x 0) h (x 1)` and two correlations `σ ≤ ρ` is `2 (ρ - σ) h' (x 0) h' (x 1) ≥ 0`, so the
mean of `h (x 0) h (x 1)` is no larger at `σ` than at `ρ`. For `σ = 0` and `ρ = 1` this says
`E h(g₁) h(g₂) ≤ E h(g)²`. -/
example {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hanti : Antitone h)
    (hbd : ∀ l ≤ 2, ∃ C, ∀ t, ‖iteratedFDeriv ℝ l h t‖ ≤ C) {σ ρ : ℝ} (hσ : |σ| ≤ 1) (hρ : |ρ| ≤ 1)
    (hσρ : σ ≤ ρ) :
    ∫ x, ∏ i, h (x i) ∂multivariateGaussian 0 (corrMatrix2 σ) ≤
      ∫ x, ∏ i, h (x i) ∂multivariateGaussian 0 (corrMatrix2 ρ) := by
  refine integral_le_integral_multivariateGaussian_of_sum_nonneg (posSemidef_corrMatrix2_iff.2 hρ)
    (posSemidef_corrMatrix2_iff.2 hσ) (contDiff_prod fun i _ ↦ hh.comp (by fun_prop)) ?_ fun x ↦ ?_
  · obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_le_of_forall_exists hbd
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 zero_le_two 0)
    let p (i : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj i
    have hp (i : Fin 2) : ‖p i‖ ≤ 1 := (p i).opNorm_le_bound zero_le_one fun y ↦ by
      simpa [p] using PiLp.norm_apply_le y i
    refine ⟨_, fun x ↦ norm_iteratedFDeriv_prod_le_of_forall_le (C := fun _ ↦ C) Finset.univ
      (f := fun i ↦ h ∘ p i) (fun i _ ↦ hh.comp (p i).contDiff) le_rfl (fun i _ l hl ↦ ?_)
      2 le_rfl⟩
    calc _ ≤ ‖iteratedFDeriv ℝ l h (p i x)‖ * ‖p i‖ ^ l :=
          (p i).norm_iteratedFDeriv_comp_right_le hh x (by exact_mod_cast hl)
      _ ≤ C * 1 := mul_le_mul (hC l hl _) (pow_le_one₀ (norm_nonneg _) (hp i)) (by positivity) hC0
      _ = C := mul_one C
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp
    rw [iteratedFDeriv_two_comp_ofLp_apply (fun z : Fin 2 → ℝ ↦ ∏ k, h (z k)),
      PiLp.ofLp_single, PiLp.ofLp_single,
      fderiv_fderiv_prod_comp_eval_apply_single_single_eq_mul_prod_erase
        (φ := fun _ ↦ h) (fun _ ↦ hh.contDiffAt) hij]
    have hd (t : ℝ) : fderiv ℝ h t 1 ≤ 0 := by
      simpa using hanti.deriv_nonpos
    have he : (Finset.univ.erase i).erase j = ∅ := by
      decide +revert
    rw [he, Finset.prod_empty, mul_one, corrMatrix2_apply_of_ne _ hij,
      corrMatrix2_apply_of_ne _ hij]
    exact mul_nonneg (sub_nonneg.2 hσρ) (mul_nonneg_of_nonpos_of_nonpos (hd _) (hd _))

/-! ### Slepian's lemma -/

/-- For a standard bivariate Gaussian vector of correlation `ρ`, some coordinate is nonnegative
with probability `3/4 - arcsin ρ / (2π)`. -/
theorem measureReal_exists_nonneg_corrMatrix2 {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | ∃ i, 0 ≤ x i} =
      3 / 4 - arcsin ρ / (2 * π) := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1} := by measurability
  -- The complement of the event is the image of the open positive quadrant under `x ↦ -x`.
  have hc : {x : EuclideanSpace ℝ (Fin 2) | ∃ i, 0 ≤ x i} =
      (Neg.neg ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1})ᶜ := by
    ext x
    simp [Fin.exists_fin_two, imp_iff_not_or]
  rw [hc, probReal_compl_eq_one_sub (measurable_neg hm), ← map_measureReal_apply measurable_neg hm,
    Measure.map_neg_eq_self, measureReal_quadrant_multivariateGaussian hρ]
  ring

/-- For `(g, g)` the probability is `1/2`. -/
example : (multivariateGaussian 0 (corrMatrix2 1)).real {x | ∃ i, 0 ≤ x i} = 1 / 2 := by
  rw [measureReal_exists_nonneg_corrMatrix2 (by simp), arcsin_one]
  field_simp
  norm_num

/-- For two independent standard Gaussians the probability is `3/4`. -/
example : (multivariateGaussian 0 (corrMatrix2 0)).real {x | ∃ i, 0 ≤ x i} = 3 / 4 := by
  rw [measureReal_exists_nonneg_corrMatrix2 (by simp), arcsin_zero]
  simp

/-- By Slepian's lemma, every level is reached by some coordinate with smaller probability when
the correlation is larger. -/
example {ρ σ : ℝ} (hσ : |σ| ≤ 1) (hρ : |ρ| ≤ 1) (h : σ ≤ ρ) (τ : ℝ) :
    (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | ∃ i, τ ≤ x i} ≤
      (multivariateGaussian 0 (corrMatrix2 σ)).real {x | ∃ i, τ ≤ x i} := by
  refine slepian (posSemidef_corrMatrix2_iff.2 hρ) (posSemidef_corrMatrix2_iff.2 hσ) (by simp)
    (fun i j ↦ ?_) fun _ ↦ τ
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp only [corrMatrix2_apply_self, corrMatrix2_apply_of_ne _ hij]
    linarith

/-! ### The Sudakov–Fernique inequality -/

/-- The expected maximum of a centred Gaussian vector with two coordinates is
`√((S 0 0 + S 1 1 - 2 S 0 1) / (2π))`, increasing in the increment. -/
theorem integral_sup'_fin_two {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S =
      √((S 0 0 + S 1 1 - 2 * S 0 1) / (2 * π)) := by
  rw [← integral_max_eval_multivariateGaussian hS 0 1]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  refine eq_of_forall_ge_iff fun c ↦ ?_
  simp [Fin.forall_fin_two]

/-- For one coordinate the expected maximum is `0`, whatever the variance. -/
example (S : Matrix (Fin 1) (Fin 1) ℝ) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S = 0 := by
  simp

/-- The expected maximum of `n` equal coordinates is `0`: their increments vanish, so the
Sudakov–Fernique inequality holds in both directions against the zero vector. -/
theorem integral_sup'_of_one [Nonempty ι] :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
      ∂multivariateGaussian 0 (Matrix.of fun _ _ : ι ↦ (1 : ℝ)) = 0 := by
  have h0 : ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
      ∂multivariateGaussian 0 (0 : Matrix ι ι ℝ) = 0 := by
    simp
  rw [← h0]
  exact le_antisymm (Matrix.PosSemidef.zero.sudakov_fernique fun i j ↦ by norm_num)
    (posSemidef_of_one.sudakov_fernique fun i j ↦ by norm_num)

/-- `E max (g₁, g₂) = 1 / √π` for independent standard Gaussians. -/
theorem integral_sup'_fin_two_one :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
      ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) = (√π)⁻¹ := by
  rw [integral_sup'_fin_two Matrix.PosSemidef.one, ← sqrt_inv]
  norm_num [div_mul_cancel_left₀]

/-- The increment hypothesis cannot be reversed: independent standard Gaussians `g₁`, `g₂` have
increment `2`, while `(g, g)` has increment `0`, and
`E max (g, g) = 0 < 1 / √π = E max (g₁, g₂)`. -/
example :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
        ∂multivariateGaussian 0 (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) <
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
        ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [integral_sup'_of_one, integral_sup'_fin_two_one]
  positivity

/-! ### Gordon's inequality -/

/-- For two rows of length one, Gordon's inequality compares expected minima: here it gives
`E min (g₁, g₂) ≤ E min (g, g)`. -/
example :
    ∫ x, Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun t ↦ x (u, t))
        ∂multivariateGaussian 0 (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) ≤
      ∫ x, Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun t ↦ x (u, t))
        ∂multivariateGaussian 0 (Matrix.of fun _ _ : Fin 2 × Fin 1 ↦ (1 : ℝ)) :=
  gordon_integral Matrix.PosSemidef.one posSemidef_of_one (by simp)
    (fun u t s ↦ by obtain rfl := Subsingleton.elim t s; simp)
    (fun u v huv t s ↦ by simp [Matrix.one_apply_ne (show (u, t) ≠ (v, s) by simp [huv])])

/-- The min–max of a family with two rows of length one is the minimum of its two entries, of mean
`-√((S p p + S q q - 2 S p q) / (2π))` with `p = (0, 0)` and `q = (1, 0)`. -/
theorem integral_inf'_sup'_fin_two_fin_one {S : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ}
    (hS : S.PosSemidef) :
    ∫ x, Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun t ↦ x (u, t))
        ∂multivariateGaussian 0 S =
      -√((S (0, 0) (0, 0) + S (1, 0) (1, 0) - 2 * S (0, 0) (1, 0)) / (2 * π)) := by
  rw [← integral_min_eval_multivariateGaussian hS (0, 0) (1, 0)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  refine eq_of_forall_le_iff fun c ↦ ?_
  simp [Fin.forall_fin_two]

/-- `E min (g₁, g₂) = -1 / √π` for independent standard Gaussians. -/
example : ∫ x, Finset.univ.inf' Finset.univ_nonempty
      (fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun t ↦ x (u, t))
      ∂multivariateGaussian 0 (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) = -(√π)⁻¹ := by
  rw [integral_inf'_sup'_fin_two_fin_one Matrix.PosSemidef.one, ← sqrt_inv]
  norm_num [div_mul_cancel_left₀]

/-- `E min (g, g) = 0`. -/
example : ∫ x, Finset.univ.inf' Finset.univ_nonempty
      (fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun t ↦ x (u, t))
      ∂multivariateGaussian 0 (Matrix.of fun _ _ : Fin 2 × Fin 1 ↦ (1 : ℝ)) = 0 := by
  rw [integral_inf'_sup'_fin_two_fin_one posSemidef_of_one]
  norm_num

/-! ### Sudakov's minoration -/

/-- For two coordinates at distance exactly `ε` the expected maximum is `ε / √(2π)`. -/
theorem integral_sup'_fin_two_of_increment_eq {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : 0 ≤ ε) (h : S 0 0 + S 1 1 - 2 * S 0 1 = ε ^ 2) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S =
      ε / √(2 * π) := by
  rw [integral_sup'_fin_two hS, h, sqrt_div (sq_nonneg ε), sqrt_sq hε]

/-- **An upper bound for the constant of Sudakov's minoration.** A constant `c` for which the
minoration holds with two coordinates is at most `1 / √(2π log 2)`. -/
theorem le_of_forall_sudakov_minoration_fin_two {c : ℝ}
    (hc : ∀ (S : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ), S.PosSemidef →
      (∀ i j, i ≠ j → ε ^ 2 ≤ S i i + S j j - 2 * S i j) →
      c * ε * √(log 2) ≤
        ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S) :
    c ≤ 1 / √(2 * π * log 2) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h := hc 1 √2 Matrix.PosSemidef.one fun i j hij ↦ by
    simp [Matrix.one_apply_ne hij]; norm_num
  rw [integral_sup'_fin_two_of_increment_eq Matrix.PosSemidef.one h2.le (by norm_num)] at h
  have hlog : 0 < √(log 2) := sqrt_pos.2 (log_pos one_lt_two)
  rw [sqrt_mul (by positivity), ← div_div, le_div_iff₀ hlog]
  refine le_of_mul_le_mul_right ?_ h2
  calc c * √(log 2) * √2 = c * √2 * √(log 2) := by ring
    _ ≤ √2 / √(2 * π) := h
    _ = _ := by ring

/-- **Separation cannot be dropped from Sudakov's minoration.** For `n ≥ 2` equal coordinates the
expected maximum is `0`, less than `c ε √(log n)` for all `c, ε > 0`. -/
example [Nontrivial ι] {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
        ∂multivariateGaussian 0 (Matrix.of fun _ _ : ι ↦ (1 : ℝ)) <
      c * ε * √(log (Fintype.card ι)) := by
  rw [integral_sup'_of_one]
  have hlog : 0 < log (Fintype.card ι) := log_pos (by exact_mod_cast Fintype.one_lt_card)
  positivity

end TauCeti.Examples.GaussianComparison
