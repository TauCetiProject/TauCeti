/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Tail
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Basic
import Mathlib.Algebra.Order.Field.Pointwise
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Determinant
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Sign
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Determinant.DeBruijn
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Pfaffian

/-!
# The largest particle of the Hermite ensemble at `β = 1`

This file expresses the square of the distribution function of the largest particle of the Hermite
ensemble at `β = 1` with `2m` particles by the determinant of a perturbation of rank at most two of
`1 - G`, where `G` is the Gram matrix of the first `2m` Hermite functions on a half-line. The
determinant of `1 - G` alone is the corresponding probability at `β = 2`
(`TauCeti.Probability.measureReal_hermiteBetaEnsemble_two_forall_le`).

Let `φ₀, φ₁, …` be the Hermite functions dilated by `c = √m`. By de Bruijn's formula
(`MeasureTheory.integral_det_mul_pfaffian`), the probability that all particles lie in `B` is
`κ pf M(B)`, where `κ` does not depend on `B` and `M(B)` is the skew-symmetric matrix
`[∫∫_{B × B} φᵢ(x) ½ sign(x - y) φⱼ(y) dx dy]`, `i, j < 2m`. Let `D` be the matrix of the derivative
on `φ₀, …, φ₂ₘ₋₁` (`TauCeti.dilatedHermiteDerivMatrix`); its column `k` expands the projection of
`φ'ₖ`, which is `φ'ₖ` itself except for `k = 2m - 1`. Integration of `φ'ₖ` gives `M(ℝ) D = 1`, so
`κ² = det D` and the square of the probability is `det (M(B) D)`. For `B = (-∞, τ]` the same
integration gives `M(B) D = 1 - G + L Rᵀ`, where `G = [∫_τ^∞ φᵢ φₖ]` and `L Rᵀ` collects the
boundary terms at `τ` and the correction in the last column. By a change of variables, `M(B) D` for
`B = (-∞, t]` and the dilation `√m` equals `M(B) D` for `B = (-∞, τ]` and any other dilation
`c > 0`, if `√m t = c τ`.

## Main definitions

* `TauCeti.Probability.halfLinePerturbationLeft`, `TauCeti.Probability.halfLinePerturbationRight`:
  the two-column factors `L` and `R` of the perturbation.

## Main results

* `TauCeti.Probability.sq_measureReal_hermiteBetaEnsemble_one_forall_le`: the square of the
  distribution function of the largest particle is `det (1 - G + L Rᵀ)`.

## References

* N. G. de Bruijn, *On some multiple integrals involving determinants*, J. Indian Math. Soc. 19
  (1955), 133–151.
* C. A. Tracy and H. Widom, *On orthogonal and symplectic matrix ensembles*, Comm. Math. Phys. 177
  (1996), 727–754.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.9.
-/

public section

noncomputable section

open MeasureTheory Matrix Set
open scoped Pointwise RealInnerProductSpace

namespace TauCeti.Probability

variable {c τ : ℝ} {m : ℕ}

/-! ### The skew-symmetric Gram matrix of a set -/

/-- The matrix `[∫∫_{B × B} φᵢ(x) ½ sign(x - y) φⱼ(y) dx dy]` for the first `2m` dilated Hermite
functions. -/
private def skewGram (c : ℝ) (m : ℕ) (B : Set ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  of fun i j ↦ ∫ p : ℝ × ℝ, dilatedHermiteFunction c i p.1 * ((SignType.sign (p.1 - p.2) : ℝ) / 2) *
    dilatedHermiteFunction c j p.2 ∂(volume.restrict B).prod (volume.restrict B)

private theorem integrable_skewGram (c : ℝ) (B : Set ℝ) (i j : ℕ) : Integrable
    (fun p : ℝ × ℝ ↦ dilatedHermiteFunction c i p.1 * ((SignType.sign (p.1 - p.2) : ℝ) / 2) *
    dilatedHermiteFunction c j p.2) ((volume.restrict B).prod (volume.restrict B)) := by
  refine ((((integrable_dilatedHermiteFunction c i).restrict (s := B)).mul_prod
    ((integrable_dilatedHermiteFunction c j).restrict (s := B))).bdd_mul (c := 1 / 2)
    measurable_sign_sub_div_two.aestronglyMeasurable (.of_forall fun p ↦
    by simpa only [Real.norm_eq_abs] using abs_sign_div_two_le _)).congr (.of_forall fun p ↦ ?_)
  ring

/-- The coefficient of the correction by `φ₂ₘ` in column `k` of the matrix of the derivative
(`TauCeti.sum_dilatedHermiteFunction_mul_dilatedHermiteDerivMatrix`): `c √m` for `k = 2m - 1`, and
`0` for the other `k`. -/
private def lastCoeff (c : ℝ) (k : Fin (2 * m)) : ℝ :=
  if (k : ℕ) + 1 = 2 * m then c * √((2 * m : ℕ) / 2) else 0

/-- The product of the skew Gram matrix with the matrix of the derivative. -/
private theorem skewGram_mul_derivMatrix (c : ℝ) (B : Set ℝ) (i k : Fin (2 * m)) :
    (skewGram c m B * dilatedHermiteDerivMatrix c (2 * m)) i k =
      ∫ x in B, dilatedHermiteFunction c i x *
        ((∫ y in Iic x ∩ B, ∑ j : Fin (2 * m), dilatedHermiteFunction c j y *
          dilatedHermiteDerivMatrix c (2 * m) j k) - (∫ y in B, ∑ j : Fin (2 * m),
            dilatedHermiteFunction c j y * dilatedHermiteDerivMatrix c (2 * m) j k) / 2) := by
  have hs : Integrable fun y ↦ ∑ j : Fin (2 * m), dilatedHermiteFunction c j y *
      dilatedHermiteDerivMatrix c (2 * m) j k :=
    integrable_finsetSum _ fun j _ ↦ (integrable_dilatedHermiteFunction c j).mul_const _
  simp only [← hs.integrableOn.setIntegral_sign_sub_div_two_mul (measure_singleton _)]
  have hj (j : Fin (2 * m)) := (integrable_skewGram c B i j).mul_const
    (dilatedHermiteDerivMatrix c (2 * m) j k)
  have h1 := integral_finsetSum Finset.univ fun j _ ↦ hj j
  have h2 := integral_prod _ (integrable_finsetSum Finset.univ fun j _ ↦ hj j)
  simp only [Matrix.mul_apply, skewGram, of_apply, ← integral_mul_const]
  refine (h1.symm.trans h2).trans (integral_congr_ae (.of_forall fun x ↦ ?_))
  simp only [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The entries of the product of the skew Gram matrix with the matrix of the derivative, for a
lower set `B`. -/
private theorem skewGram_mul_derivMatrix_apply (c : ℝ) {B : Set ℝ} (hB : IsLowerSet B)
    (i k : Fin (2 * m)) : (skewGram c m B * dilatedHermiteDerivMatrix c (2 * m)) i k =
      (∫ x in B, dilatedHermiteFunction c i x * dilatedHermiteFunction c k x) +
        lastCoeff c k * (∫ x in B, dilatedHermiteFunction c i x *
          ∫ y in Iic x, dilatedHermiteFunction c (2 * m) y) -
        (∫ x in B, dilatedHermiteFunction c i x) * ((∫ y in B, ∑ j : Fin (2 * m),
          dilatedHermiteFunction c j y * dilatedHermiteDerivMatrix c (2 * m) j k) / 2) := by
  have hi := integrable_dilatedHermiteFunction c
  have h1 := ((memLp_two_dilatedHermiteFunction c i).integrable_mul
    (memLp_two_dilatedHermiteFunction c k)).restrict (s := B)
  have h2 := (((hi i).mul_setIntegral_Iic (hi (2 * m))).const_mul (lastCoeff c k)).restrict (s := B)
  rw [skewGram_mul_derivMatrix, ← integral_const_mul, ← integral_mul_const]
  refine Eq.trans (setIntegral_congr_fun hB.ordConnected.measurableSet fun x hx ↦ ?_) ((integral_sub
    (h1.add h2) ((hi i).restrict.mul_const _)).trans (congrArg (· - _) (integral_add h1 h2)))
  simp only [inter_eq_left.2 (hB.Iic_subset hx), lastCoeff, Pi.add_apply, Pi.mul_apply,
    integral_Iic_sum_dilatedHermiteFunction_mul_dilatedHermiteDerivMatrix]
  ring

/-- **For `0 < c` the skew Gram matrix of the line is the inverse of the matrix of the
derivative.** -/
private theorem skewGram_univ_mul_derivMatrix (hc : 0 < c) :
    skewGram c m univ * dilatedHermiteDerivMatrix c (2 * m) = 1 := by
  have hi := integrable_dilatedHermiteFunction c
  ext i k
  have hd : ∫ y, ∑ j : Fin (2 * m), dilatedHermiteFunction c j y *
      dilatedHermiteDerivMatrix c (2 * m) j k =
        lastCoeff c k * ∫ y, dilatedHermiteFunction c (2 * m) y := by
    simp_rw [sum_dilatedHermiteFunction_mul_dilatedHermiteDerivMatrix]
    rw [integral_add (integrable_deriv_dilatedHermiteFunction c k) ((hi _).const_mul _),
      integral_const_mul, integral_eq_zero_of_hasDerivAt_of_integrable
        (fun y ↦ (hasDerivAt_dilatedHermiteFunction c k y).differentiableAt.hasDerivAt)
        (integrable_deriv_dilatedHermiteFunction c k) (hi k), zero_add, lastCoeff]
  rw [skewGram_mul_derivMatrix_apply c isLowerSet_univ, Measure.restrict_univ, hd,
    integral_dilatedHermiteFunction_mul_setIntegral_Iic hc i.isLt,
    integral_dilatedHermiteFunction_mul_dilatedHermiteFunction hc, Matrix.one_apply]
  simp only [← Fin.ext_iff]
  ring

/-- For `0 < c` the product of the skew Gram matrix with the matrix of the derivative does not
change if the set is dilated by `c` instead of the Hermite functions. -/
private theorem skewGram_mul_derivMatrix_eq (hc : 0 < c) (B : Set ℝ) :
    skewGram c m B * dilatedHermiteDerivMatrix c (2 * m) =
      skewGram 1 m (c • B) * dilatedHermiteDerivMatrix 1 (2 * m) := by
  have h1 : dilatedHermiteDerivMatrix c (2 * m) = c • dilatedHermiteDerivMatrix 1 (2 * m) := by
    rw [← dilatedHermiteDerivMatrix_mul, mul_one]
  have h2 : skewGram 1 m (c • B) = c • skewGram c m B := by
    ext i j
    have h := Measure.setIntegral_comp_smul_of_pos (volume.prod volume) (fun p : ℝ × ℝ ↦
      dilatedHermiteFunction 1 i p.1 * ((SignType.sign (p.1 - p.2) : ℝ) / 2) *
        dilatedHermiteFunction 1 j p.2) (B ×ˢ B) hc
    rw [smul_set_prod, Module.finrank_prod, Module.finrank_self, eq_inv_smul_iff₀ (by positivity),
      ← integral_smul] at h
    simp only [skewGram, of_apply, Matrix.smul_apply, Measure.prod_restrict, ← integral_smul, ← h]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [dilatedHermiteFunction_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_sub,
      sign_mul, sign_pos hc, one_mul, Real.sqrt_one]
    linear_combination (-c * hermiteFunction i (c * p.1) * (SignType.sign (p.1 - p.2) / 2) *
      hermiteFunction j (c * p.2)) * Real.mul_self_sqrt hc.le
  rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul]

/-! ### The perturbation of rank at most two -/

/-- The left factor of the perturbation. Its columns are `-½ ∫_{-∞}^τ φᵢ` and
`c √m (∫_τ^∞ φᵢ(x) ∫ₓ^∞ φ₂ₘ dx - ½ ∫_τ^∞ φᵢ ∫ φ₂ₘ)`. -/
def halfLinePerturbationLeft (c τ : ℝ) (m : ℕ) : Matrix (Fin (2 * m)) (Fin 2) ℝ :=
  of fun i ↦ ![-(∫ x in Iic τ, dilatedHermiteFunction c i x) / 2,
    c * √m * (⟪tailTranslate (dilatedHermiteFunction c i) τ,
      tailTranslate (fun x ↦ ∫ y in Ioi x, dilatedHermiteFunction c (2 * m) y) τ⟫ -
        (∫ x, dilatedHermiteFunction c (2 * m) x) / 2 * ∫ x in Ioi τ, dilatedHermiteFunction c i x)]

/-- The first column of the left factor. -/
@[simp]
theorem halfLinePerturbationLeft_apply_zero (c τ : ℝ) (m : ℕ) (i : Fin (2 * m)) :
    halfLinePerturbationLeft c τ m i 0 = -(∫ x in Iic τ, dilatedHermiteFunction c i x) / 2 := by
  rw [halfLinePerturbationLeft, of_apply, cons_val_zero]

/-- The second column of the left factor. -/
@[simp]
theorem halfLinePerturbationLeft_apply_one (c τ : ℝ) (m : ℕ) (i : Fin (2 * m)) :
    halfLinePerturbationLeft c τ m i 1 = c * √m * (⟪tailTranslate (dilatedHermiteFunction c i) τ,
      tailTranslate (fun x ↦ ∫ y in Ioi x, dilatedHermiteFunction c (2 * m) y) τ⟫ -
        (∫ x, dilatedHermiteFunction c (2 * m) x) / 2 *
          ∫ x in Ioi τ, dilatedHermiteFunction c i x) := by
  rw [halfLinePerturbationLeft, of_apply, cons_val_one, cons_val_fin_one]

/-- The right factor of the perturbation. Its columns are the values `φₖ(τ)`, corrected by
`-c √m ∫_τ^∞ φ₂ₘ` in the last row, and the last basis vector. -/
def halfLinePerturbationRight (c τ : ℝ) (m : ℕ) : Matrix (Fin (2 * m)) (Fin 2) ℝ :=
  of fun k ↦ ![dilatedHermiteFunction c k τ - if (k : ℕ) + 1 = 2 * m then
    c * √m * ∫ x in Ioi τ, dilatedHermiteFunction c (2 * m) x else 0,
      if (k : ℕ) + 1 = 2 * m then 1 else 0]

/-- The first column of the right factor. -/
@[simp]
theorem halfLinePerturbationRight_apply_zero (c τ : ℝ) (m : ℕ) (k : Fin (2 * m)) :
    halfLinePerturbationRight c τ m k 0 = dilatedHermiteFunction c k τ - if (k : ℕ) + 1 = 2 * m then
      c * √m * ∫ x in Ioi τ, dilatedHermiteFunction c (2 * m) x else 0 := by
  rw [halfLinePerturbationRight, of_apply, cons_val_zero]

/-- The second column of the right factor. -/
@[simp]
theorem halfLinePerturbationRight_apply_one (c τ : ℝ) (m : ℕ) (k : Fin (2 * m)) :
    halfLinePerturbationRight c τ m k 1 = if (k : ℕ) + 1 = 2 * m then 1 else 0 := by
  rw [halfLinePerturbationRight, of_apply, cons_val_one, cons_val_fin_one]

/-- For the half-line `(-∞, τ]`, the product of the skew Gram matrix with the matrix of the
derivative is `1 - G + L Rᵀ`. -/
private theorem one_sub_gram_add_eq (hc : 0 < c) (τ : ℝ) :
    1 - gram ℝ (fun i : Fin (2 * m) ↦ tailTranslate (dilatedHermiteFunction c i) τ) +
      halfLinePerturbationLeft c τ m * (halfLinePerturbationRight c τ m)ᵀ =
        skewGram c m (Iic τ) * dilatedHermiteDerivMatrix c (2 * m) := by
  have hi := integrable_dilatedHermiteFunction c
  have hs := superexponentialDecay_dilatedHermiteFunction c
  have hinner (i : ℕ) {g : ℝ → ℝ} (hg : SuperexponentialDecay g) :
      ⟪tailTranslate (dilatedHermiteFunction c i) τ, tailTranslate g τ⟫ =
        ∫ x in Ioi τ, dilatedHermiteFunction c i x * g x :=
    (((hs i).comp_add_const τ).memLp 0
      two_ne_zero).inner_tailTranslate_tailTranslate_eq_integral_Ioi
        ((hg.comp_add_const τ).memLp 0 two_ne_zero)
  ext i k
  -- The integrals over `(-∞, τ]` in terms of those over `(τ, ∞)`.
  have h1 := setIntegral_compl (measurableSet_Ioi (a := τ))
    ((memLp_two_dilatedHermiteFunction c i).integrable_mul (memLp_two_dilatedHermiteFunction c k))
  have h2 := setIntegral_compl (measurableSet_Ioi (a := τ))
    ((hi i).mul_setIntegral_Iic (hi (2 * m)))
  have h3 : ∫ x in Ioi τ, dilatedHermiteFunction c i x *
      ∫ y in Iic x, dilatedHermiteFunction c (2 * m) y =
        (∫ x in Ioi τ, dilatedHermiteFunction c i x) * (∫ x, dilatedHermiteFunction c (2 * m) x) -
          ∫ x in Ioi τ, dilatedHermiteFunction c i x *
            ∫ y in Ioi x, dilatedHermiteFunction c (2 * m) y := by
    simp only [integral_Iic_dilatedHermiteFunction, mul_sub]
    rw [integral_sub ((hi _).mul_const _).restrict
      (((hs i).mul (hs (2 * m)).integral_Ioi).integrableOn_Ioi τ), integral_mul_const]
  simp only [compl_Ioi, Pi.mul_apply, ← Fin.ext_iff,
    integral_dilatedHermiteFunction_mul_dilatedHermiteFunction hc] at h1
  rw [compl_Ioi, integral_dilatedHermiteFunction_mul_setIntegral_Iic hc i.isLt, h3] at h2
  have h4 := skewGram_mul_derivMatrix_apply c (IsLowerSet.Iic τ) i k
  rw [integral_Iic_sum_dilatedHermiteFunction_mul_dilatedHermiteDerivMatrix, h1, h2] at h4
  have hm : √((2 * m : ℕ) / 2) = √(m : ℝ) := by simp
  -- The entries of the matrices.
  simp only [h4, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, gram_apply, Matrix.mul_apply,
    transpose_apply, Fin.sum_univ_two, halfLinePerturbationLeft_apply_zero,
    halfLinePerturbationLeft_apply_one, halfLinePerturbationRight_apply_zero,
    halfLinePerturbationRight_apply_one, hinner i (hs k), hinner i (hs (2 * m)).integral_Ioi,
    integral_Iic_dilatedHermiteFunction, lastCoeff, hm]
  split_ifs <;> ring

/-! ### The largest particle -/

/-- For a constant `κ`, the probability that all particles of the ensemble of size `2m` lie in `B`
is `κ` times the Pfaffian of the skew Gram matrix of `B`, by de Bruijn's formula. -/
private theorem exists_measureReal_forall_mem_eq (m : ℕ) : ∃ κ : ℝ, ∀ B : Set ℝ, MeasurableSet B →
    (hermiteBetaEnsemble 1 (2 * m)).real {x | ∀ i, x i ∈ B} = κ *
    (skewGram √((2 * m : ℕ) / 2) m B).pfaffian := by
  obtain ⟨a, ha⟩ := exists_kernelPfaffian_skewHermiteKernel_eq √((2 * m : ℕ) / 2) m
  have hf : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * m).factorial_ne_zero
  refine ⟨a / (-1 / 2) ^ m, fun B hB ↦ ?_⟩
  have hq : (-1 / 2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpdf (x : Fin (2 * m) → ℝ) : hermiteBetaPDFReal 1 (2 * m) x = ((2 * m).factorial : ℝ)⁻¹ *
      (a / (-1 / 2) ^ m) * ((of fun i j : Fin (2 * m) ↦ dilatedHermiteFunction √((2 * m : ℕ) / 2) i
      (x j)).det * (of fun i j ↦ (SignType.sign (x i - x j) : ℝ) / 2).pfaffian) := by
    have h := ha x
    rw [← goeKernel_def, kernelPfaffian_goeKernel] at h
    rw [(eq_inv_mul_iff_mul_eq₀ hf).2 h, pfaffian_of_sign_sub_swap_div_two,
      Fintype.card_fin, Nat.mul_div_cancel_left _ two_pos]
    generalize (-1 / 2 : ℝ) ^ m = q at hq
    field_simp
  have hset : {x : Fin (2 * m) → ℝ | ∀ i, x i ∈ B} = univ.pi fun _ ↦ B := by ext; simp
  rw [hermiteBetaEnsemble_def, funext (hermiteBetaPDF_def 1 (2 * m)), hset,
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal (.of_forall fun x ↦
    hermiteBetaPDFReal_nonneg 1 _ x) (MeasurableSet.univ_pi fun _ ↦ hB).nullMeasurableSet
    (measurable_hermiteBetaPDFReal 1 _).aemeasurable, volume_pi, Measure.restrict_pi_pi]
  simp only [hpdf]
  rw [integral_const_mul, integral_det_mul_pfaffian (fun x y ↦ sign_sub_div_two_swap x y)
    fun i j _ ↦ integrable_skewGram _ B i j, skewGram, mul_comm _ (a / _), mul_assoc,
    inv_mul_cancel_left₀ hf]

/-- The square of the Pfaffian of the skew Gram matrix is its determinant. -/
private theorem pfaffian_skewGram_sq (c : ℝ) (m : ℕ) (B : Set ℝ) :
    (skewGram c m B).pfaffian ^ 2 = (skewGram c m B).det := by
  have h : (skewGram c m B)ᵀ = -skewGram c m B :=
    transpose_of_integral_mul_mul_eq_neg (fun i : Fin (2 * m) ↦ dilatedHermiteFunction c i)
      fun x y ↦ sign_sub_div_two_swap x y
  exact pfaffian_sq _ h fun i ↦ self_eq_neg.1 (congr_fun₂ h i i)

/-- **The distribution function of the largest particle of the Hermite ensemble at `β = 1`.** For
`2m` particles, `c > 0` and `√m t = c τ`, the square of the probability that all particles are at
most `t` is the determinant of `1 - G + L Rᵀ`, where `G = [∫_τ^∞ φᵢ φₖ]` is the Gram matrix of the
translates of the first `2m` Hermite functions `φₖ`, dilated by `c`, and the factors `L`
and `R` have two columns. The determinant of `1 - G` alone is the probability of the corresponding
event at `β = 2` (`TauCeti.Probability.measureReal_hermiteBetaEnsemble_two_forall_le`). -/
theorem sq_measureReal_hermiteBetaEnsemble_one_forall_le (hc : 0 < c) {t : ℝ} (h : √m * t = c * τ) :
    (hermiteBetaEnsemble 1 (2 * m)).real {x | ∀ i, x i ≤ t} ^ 2 =
      (1 - gram ℝ (fun i : Fin (2 * m) ↦ tailTranslate (dilatedHermiteFunction c i) τ) +
        halfLinePerturbationLeft c τ m * (halfLinePerturbationRight c τ m)ᵀ).det := by
  have := isProbabilityMeasure_hermiteBetaEnsemble one_pos (2 * m)
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm0 : √((2 * m : ℕ) / 2) = √(m : ℝ) := by simp
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨κ, hκ⟩ := exists_measureReal_forall_mem_eq m
  rw [hm0] at hκ
  have h1 : 1 = κ * (skewGram √(m : ℝ) m univ).pfaffian := by simpa using hκ univ .univ
  have h2 : (skewGram √(m : ℝ) m univ).det *
      (dilatedHermiteDerivMatrix √(m : ℝ) (2 * m)).det = 1 := by
    rw [← det_mul, skewGram_univ_mul_derivMatrix hs, det_one]
  have h3 : κ ^ 2 = (dilatedHermiteDerivMatrix √(m : ℝ) (2 * m)).det := by
    rw [← pfaffian_skewGram_sq] at h2
    linear_combination (-(κ ^ 2)) * h2 - (dilatedHermiteDerivMatrix √(m : ℝ) (2 * m)).det *
      (1 + κ * (skewGram √(m : ℝ) m univ).pfaffian) * h1
  -- Both products are the one of the undilated functions on the half-line `(-∞, c τ]`.
  have h4 : skewGram √(m : ℝ) m (Iic t) * dilatedHermiteDerivMatrix √(m : ℝ) (2 * m) =
      skewGram c m (Iic τ) * dilatedHermiteDerivMatrix c (2 * m) := by
    rw [skewGram_mul_derivMatrix_eq hs, skewGram_mul_derivMatrix_eq hc,
      LinearOrderedField.smul_Iic hs, LinearOrderedField.smul_Iic hc, h]
  calc
    _ = (κ * (skewGram √(m : ℝ) m (Iic t)).pfaffian) ^ 2 := by
      simpa only [mem_Iic] using congrArg (· ^ 2) (hκ _ measurableSet_Iic)
    _ = (skewGram √(m : ℝ) m (Iic t) * dilatedHermiteDerivMatrix √(m : ℝ) (2 * m)).det := by
      rw [mul_pow, h3, pfaffian_skewGram_sq, det_mul, mul_comm]
    _ = _ := by rw [h4, one_sub_gram_add_eq hc]

end TauCeti.Probability
