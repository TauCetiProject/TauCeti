/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Tail
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Basic
import Mathlib.Algebra.Order.Field.Pointwise
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Determinant
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Determinant.DeBruijn
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Pfaffian

/-!
# The largest particle of the Hermite ensemble at `β = 1`

This file expresses the square of the distribution function of the largest particle of the Hermite
ensemble at `β = 1` with `2m` particles by the determinant of a perturbation of rank two of `1 - G`,
where `G` is the Gram matrix of the first `2m` Hermite functions on a half-line. The determinant of
`1 - G` alone is the corresponding probability at `β = 2`.

Let `φ₀, φ₁, …` be the Hermite functions dilated by `c > 0`. By de Bruijn's formula
(`MeasureTheory.integral_det_mul_pfaffian`), the probability that all particles lie in `B` is
`κ pf M(B)`, where `κ` does not depend on `B` and `M(B)` is the skew-symmetric matrix
`[∫∫_{B × B} φᵢ(x) ½ sign(x - y) φⱼ(y) dx dy]`, `i, j < 2m`. Let `D` be the matrix of the derivative
on `φ₀, …, φ₂ₘ₋₁`; its column `k` expands the projection of `φ'ₖ`, which is `φ'ₖ` itself except for
`k = 2m - 1`. Integration of `φ'ₖ` gives `M(ℝ) D = 1`, so `κ² = det D` and the square of the
probability is `det (M(B) D)`. For `B = (-∞, τ]` the same integration gives `M(B) D = 1 - G + L Rᵀ`,
where `G = [∫_τ^∞ φᵢ φₖ]` and `L Rᵀ` collects the boundary terms at `τ` and the correction in the
last column.

## Main definitions

* `TauCeti.Probability.halfLineLeft`, `TauCeti.Probability.halfLineRight`: the factors `L` and `R`
  of the perturbation of rank two.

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
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {c τ : ℝ} {m : ℕ}

/-! ### The matrix of the derivative -/

/-- The matrix `[∫ φⱼ φ'ₖ]` of the derivative on the first `2m` dilated Hermite functions. -/
private def ladderMatrix (c : ℝ) (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  of fun j k ↦ (if (j : ℕ) + 1 = k then c * √((k : ℕ) / 2) else 0) -
    if (j : ℕ) = k + 1 then c * √(((k : ℕ) + 1) / 2) else 0

/-- The projection of `φ'ₖ` onto the first `2m` dilated Hermite functions is `φ'ₖ`, except for the
last one, where it is `φ'ₖ + c √m φ₂ₘ`. -/
private theorem sum_mul_ladderMatrix (c : ℝ) (k : Fin (2 * m)) (x : ℝ) :
    ∑ j : Fin (2 * m), dilatedHermiteFunction c j x * ladderMatrix c m j k =
      deriv (dilatedHermiteFunction c k) x +
        if (k : ℕ) + 1 = 2 * m then c * √m * dilatedHermiteFunction c (2 * m) x else 0 := by
  have hk := k.isLt
  simp only [ladderMatrix, of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ if j + 1 = k then dilatedHermiteFunction c j x * (c * √((k : ℕ) / 2)) else 0),
    Fin.sum_univ_eq_sum_range (fun j ↦
      if j = k + 1 then dilatedHermiteFunction c j x * (c * √(((k : ℕ) + 1) / 2)) else 0),
    Finset.sum_ite_eq', deriv_dilatedHermiteFunction]
  have h1 : (∑ j ∈ Finset.range (2 * m),
      if j + 1 = k then dilatedHermiteFunction c j x * (c * √((k : ℕ) / 2)) else 0) =
      c * √((k : ℕ) / 2) * dilatedHermiteFunction c (k - 1) x := by
    rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
    · simp [h0]
    · rw [Finset.sum_eq_single_of_mem ((k : ℕ) - 1) (Finset.mem_range.2 (by omega))
        fun j _ hj ↦ ite_eq_right (by omega), ite_eq_left (by omega), mul_comm]
  rw [h1]
  by_cases h : (k : ℕ) + 1 = 2 * m
  · have h2 : (((k : ℕ) : ℝ) + 1) / 2 = m := by
      have : (((k : ℕ) + 1 : ℕ) : ℝ) = (2 * m : ℕ) := congrArg _ h
      push_cast at this
      linarith
    rw [ite_eq_right (by simp [h]), ite_eq_left h, h2, h]
    ring
  · rw [ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_right h]
    ring

/-- The projections of the `φ'ₖ` are integrable. -/
private theorem integrable_sum_mul_ladderMatrix (c : ℝ) (k : Fin (2 * m)) :
    Integrable fun x ↦ ∑ j : Fin (2 * m), dilatedHermiteFunction c j x * ladderMatrix c m j k :=
  integrable_finsetSum _ fun j _ ↦ (integrable_dilatedHermiteFunction c j).mul_const _

/-- The primitives of the projections of the `φ'ₖ`. -/
private theorem setIntegral_Iic_sum_mul_ladderMatrix (c : ℝ) (k : Fin (2 * m)) (x : ℝ) :
    ∫ y in Iic x, ∑ j : Fin (2 * m), dilatedHermiteFunction c j y * ladderMatrix c m j k =
      dilatedHermiteFunction c k x + if (k : ℕ) + 1 = 2 * m then
        c * √m * ∫ y in Iic x, dilatedHermiteFunction c (2 * m) y else 0 := by
  simp_rw [sum_mul_ladderMatrix]
  have hd := (integrable_deriv_dilatedHermiteFunction c k)
  have hbot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x)
    (fun y _ ↦ (hasDerivAt_dilatedHermiteFunction c k y).differentiableAt.hasDerivAt)
    hd.integrableOn (integrable_dilatedHermiteFunction c k).integrableOn
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (fun y _ ↦ (hasDerivAt_dilatedHermiteFunction c k y).differentiableAt.hasDerivAt)
    hd.integrableOn hbot
  rw [sub_zero] at h
  split_ifs with hk
  · rw [integral_add hd.integrableOn
      ((integrable_dilatedHermiteFunction c _).const_mul _).integrableOn, h, integral_const_mul]
  · simpa using h

/-! ### The skew-symmetric Gram matrix of a set -/

/-- The matrix `[∫∫_{B × B} φᵢ(x) ½ sign(x - y) φⱼ(y) dx dy]` for the first `2m` dilated Hermite
functions. -/
private def skewGram (c : ℝ) (m : ℕ) (B : Set ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  of fun i j ↦ ∫ p : ℝ × ℝ, dilatedHermiteFunction c i p.1 * ((SignType.sign (p.1 - p.2) : ℝ) / 2) *
    dilatedHermiteFunction c j p.2 ∂(volume.restrict B).prod (volume.restrict B)

private theorem integrable_skewGram (c : ℝ) (B : Set ℝ) (i j : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ dilatedHermiteFunction c i p.1 *
      ((SignType.sign (p.1 - p.2) : ℝ) / 2) * dilatedHermiteFunction c j p.2)
      ((volume.restrict B).prod (volume.restrict B)) := by
  refine ((((integrable_dilatedHermiteFunction c i).restrict (s := B)).mul_prod
    ((integrable_dilatedHermiteFunction c j).restrict (s := B))).bdd_mul
    (c := 1 / 2) measurable_sign_sub_div_two.aestronglyMeasurable
      (.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using abs_sign_div_two_le _)).congr
    (.of_forall fun p ↦ ?_)
  ring

/-- The product of the skew Gram matrix with the matrix of the derivative. -/
private theorem skewGram_mul_ladderMatrix (c : ℝ) (B : Set ℝ) (i k : Fin (2 * m)) :
    (skewGram c m B * ladderMatrix c m) i k = ∫ x in B, dilatedHermiteFunction c i x *
      ((∫ y in Iic x ∩ B, ∑ j : Fin (2 * m), dilatedHermiteFunction c j y * ladderMatrix c m j k) -
        (∫ y in B, ∑ j : Fin (2 * m), dilatedHermiteFunction c j y *
          ladderMatrix c m j k) / 2) := by
  simp only [← setIntegral_sign_sub_div_two_mul (integrable_sum_mul_ladderMatrix c k)]
  have hj (j : Fin (2 * m)) := (integrable_skewGram c B i j).mul_const (ladderMatrix c m j k)
  have h1 := integral_finsetSum Finset.univ fun j _ ↦ hj j
  have h2 := integral_prod _ (integrable_finsetSum Finset.univ fun j _ ↦ hj j)
  simp only [Matrix.mul_apply, skewGram, of_apply, ← integral_mul_const]
  refine (h1.symm.trans h2).trans (integral_congr_ae (.of_forall fun x ↦ ?_))
  simp only [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Linearity of the integral, in the form in which it is used below. -/
private theorem integral_add_mul_sub_mul {μ : Measure ℝ} {f g h : ℝ → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) (a b : ℝ) :
    ∫ x, (f x + a * g x - h x * b) ∂μ = ∫ x, f x ∂μ + a * ∫ x, g x ∂μ - (∫ x, h x ∂μ) * b := by
  have h1 := integral_sub (hf.add (hg.const_mul a)) (hh.mul_const b)
  have h2 := integral_add hf (hg.const_mul a)
  rw [integral_mul_const] at h1
  rw [integral_const_mul] at h2
  exact h1.trans (congrArg (· - _) h2)

/-- `∫ φᵢ(x) ∫_{y ≤ x} φ₂ₘ(y) dy dx = ½ ∫ φᵢ ∫ φ₂ₘ` for `i < 2m`. -/
private theorem integral_mul_setIntegral_Iic (hc : 0 < c) (i : Fin (2 * m)) :
    ∫ x, dilatedHermiteFunction c i x * ∫ y in Iic x, dilatedHermiteFunction c (2 * m) y =
      (∫ x, dilatedHermiteFunction c i x) * (∫ x, dilatedHermiteFunction c (2 * m) x) / 2 := by
  have hi := integrable_dilatedHermiteFunction c
  have h := integral_dilatedHermiteFunction_mul_meanPrimitive_eq_zero hc i.isLt
  simp only [meanPrimitive_eq_setIntegral_Iic (hi _), mul_sub] at h
  rw [integral_sub (integrable_mul_setIntegral_Iic (hi _) (hi _)) ((hi _).mul_const _),
    integral_mul_const, sub_eq_zero] at h
  rw [h]
  ring

/-- **The skew Gram matrix of the line is the inverse of the matrix of the derivative.** -/
private theorem skewGram_univ_mul_ladderMatrix (hc : 0 < c) :
    skewGram c m univ * ladderMatrix c m = 1 := by
  have hi := integrable_dilatedHermiteFunction c
  ext i k
  have hd : ∫ y, ∑ j : Fin (2 * m), dilatedHermiteFunction c j y * ladderMatrix c m j k =
      if (k : ℕ) + 1 = 2 * m then c * √m * ∫ y, dilatedHermiteFunction c (2 * m) y else 0 := by
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable
      (fun y ↦ (hasDerivAt_dilatedHermiteFunction c k y).differentiableAt.hasDerivAt)
      (integrable_deriv_dilatedHermiteFunction c k) (hi k)
    simp_rw [sum_mul_ladderMatrix]
    split_ifs with hk
    · rw [integral_add (integrable_deriv_dilatedHermiteFunction c k) ((hi _).const_mul _), h0,
        integral_const_mul, zero_add]
    · simpa using h0
  have horth := integral_dilatedHermiteFunction_mul_dilatedHermiteFunction hc i k
  simp only [← Fin.ext_iff] at horth
  have h2 : Integrable fun x ↦ dilatedHermiteFunction c i x * dilatedHermiteFunction c k x :=
    (memLp_two_dilatedHermiteFunction c i).integrable_mul (memLp_two_dilatedHermiteFunction c k)
  rw [skewGram_mul_ladderMatrix, Measure.restrict_univ, hd, Matrix.one_apply, ← horth]
  simp only [inter_univ, setIntegral_Iic_sum_mul_ladderMatrix]
  split_ifs with hk
  · set d := ∫ y, dilatedHermiteFunction c (2 * m) y
    calc _ = ∫ x, (dilatedHermiteFunction c i x * dilatedHermiteFunction c k x + c * √m *
            (dilatedHermiteFunction c i x * ∫ y in Iic x, dilatedHermiteFunction c (2 * m) y) -
              dilatedHermiteFunction c i x * (c * √m * d / 2)) :=
          integral_congr_ae (.of_forall fun x ↦ by ring)
      _ = _ := by
          rw [integral_add_mul_sub_mul h2 (integrable_mul_setIntegral_Iic (hi i) (hi (2 * m)))
            (hi i), integral_mul_setIntegral_Iic hc]
          ring
  · simp

/-! ### The skew Gram matrix of a half-line -/

/-- The entries of the product of the skew Gram matrix of `(-∞, τ]` with the matrix of the
derivative, in terms of the Hermite functions at the point `u = c τ`. -/
private def halfLineMatrix (m : ℕ) (u : ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  of fun i k ↦ (∫ x in Iic u, hermiteFunction i x * hermiteFunction k x) +
    (if (k : ℕ) + 1 = 2 * m then
      √m * ∫ x in Iic u, hermiteFunction i x * ∫ y in Iic x, hermiteFunction (2 * m) y else 0) -
    (∫ x in Iic u, hermiteFunction i x) * (hermiteFunction k u +
      if (k : ℕ) + 1 = 2 * m then √m * ∫ x in Iic u, hermiteFunction (2 * m) x else 0) / 2

/-- The substitution `y = c x` on a half-line `(-∞, τ]`. -/
private theorem setIntegral_Iic_comp_mul_left (f : ℝ → ℝ) (hc : 0 < c) (τ : ℝ) :
    ∫ x in Iic τ, f (c * x) = c⁻¹ * ∫ x in Iic (c * τ), f x := by
  simpa [LinearOrderedField.smul_Iic hc] using
    Measure.setIntegral_comp_smul_of_pos volume f (Iic τ) hc

/-- The entries of the product of the skew Gram matrix of `(-∞, τ]` with the matrix of the
derivative. -/
private theorem skewGram_Iic_mul_ladderMatrix_apply (c τ : ℝ) (i k : Fin (2 * m)) :
    (skewGram c m (Iic τ) * ladderMatrix c m) i k =
      (∫ x in Iic τ, dilatedHermiteFunction c i x * dilatedHermiteFunction c k x) +
        (if (k : ℕ) + 1 = 2 * m then c * √m * ∫ x in Iic τ, dilatedHermiteFunction c i x *
          ∫ y in Iic x, dilatedHermiteFunction c (2 * m) y else 0) -
        (∫ x in Iic τ, dilatedHermiteFunction c i x) * (dilatedHermiteFunction c k τ +
          if (k : ℕ) + 1 = 2 * m then
            c * √m * ∫ x in Iic τ, dilatedHermiteFunction c (2 * m) x else 0) / 2 := by
  have hi := integrable_dilatedHermiteFunction c
  have h2 : Integrable fun x ↦ dilatedHermiteFunction c i x * dilatedHermiteFunction c k x :=
    (memLp_two_dilatedHermiteFunction c i).integrable_mul (memLp_two_dilatedHermiteFunction c k)
  rw [skewGram_mul_ladderMatrix, setIntegral_congr_fun measurableSet_Iic (g := fun x ↦
    dilatedHermiteFunction c i x * ((∫ y in Iic x, ∑ j : Fin (2 * m),
      dilatedHermiteFunction c j y * ladderMatrix c m j k) - (∫ y in Iic τ, ∑ j : Fin (2 * m),
        dilatedHermiteFunction c j y * ladderMatrix c m j k) / 2)) fun x hx ↦ by
    simp only [Iic_inter_Iic, min_eq_left (mem_Iic.1 hx)]]
  simp only [setIntegral_Iic_sum_mul_ladderMatrix]
  split_ifs with hk
  · set d := ∫ y in Iic τ, dilatedHermiteFunction c (2 * m) y
    calc _ = ∫ x in Iic τ, (dilatedHermiteFunction c i x * dilatedHermiteFunction c k x + c * √m *
            (dilatedHermiteFunction c i x * ∫ y in Iic x, dilatedHermiteFunction c (2 * m) y) -
              dilatedHermiteFunction c i x * ((dilatedHermiteFunction c k τ + c * √m * d) / 2)) :=
          integral_congr_ae (.of_forall fun x ↦ by ring)
      _ = _ := by
          rw [integral_add_mul_sub_mul h2.restrict
            (integrable_mul_setIntegral_Iic (hi i) (hi (2 * m))).restrict (hi i).restrict]
          ring
  · simp only [add_zero, mul_sub]
    rw [integral_sub h2.restrict ((hi i).mul_const _).restrict, integral_mul_const]
    ring

/-- The product of the skew Gram matrix of `(-∞, τ]` with the matrix of the derivative depends on
the dilation `c` and on `τ` only through `c τ`. -/
private theorem skewGram_Iic_mul_ladderMatrix (hc : 0 < c) (τ : ℝ) :
    skewGram c m (Iic τ) * ladderMatrix c m = halfLineMatrix m (c * τ) := by
  have hcc : √c * √c = c := Real.mul_self_sqrt hc.le
  have hc0 := hc.ne'
  have hA (j : ℕ) (x : ℝ) : ∫ y in Iic x, dilatedHermiteFunction c j y =
      √c * (c⁻¹ * ∫ y in Iic (c * x), hermiteFunction j y) := by
    simp only [dilatedHermiteFunction_def]
    rw [integral_const_mul, setIntegral_Iic_comp_mul_left _ hc]
  ext i k
  have h2 : ∫ x in Iic τ, dilatedHermiteFunction c i x * dilatedHermiteFunction c k x =
      ∫ x in Iic (c * τ), hermiteFunction i x * hermiteFunction k x := by
    simp only [dilatedHermiteFunction_def, mul_mul_mul_comm (√c), hcc]
    rw [integral_const_mul, setIntegral_Iic_comp_mul_left
      (fun x ↦ hermiteFunction i x * hermiteFunction k x) hc, mul_inv_cancel_left₀ hc0]
  have h3 : ∫ x in Iic τ, dilatedHermiteFunction c i x *
      ∫ y in Iic x, dilatedHermiteFunction c (2 * m) y =
      c⁻¹ * ∫ x in Iic (c * τ), hermiteFunction i x *
        ∫ y in Iic x, hermiteFunction (2 * m) y := by
    simp_rw [hA, dilatedHermiteFunction_def]
    rw [← setIntegral_Iic_comp_mul_left _ hc]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    linear_combination (hermiteFunction i (c * x) * c⁻¹ *
      ∫ y in Iic (c * x), hermiteFunction (2 * m) y) * hcc + (hermiteFunction i (c * x) *
      ∫ y in Iic (c * x), hermiteFunction (2 * m) y) * mul_inv_cancel₀ hc0
  rw [skewGram_Iic_mul_ladderMatrix_apply, h2, h3, hA, hA, dilatedHermiteFunction_def,
    halfLineMatrix, of_apply]
  split_ifs with hk
  · field_simp
    linear_combination (-(∫ y in Iic (c * τ), hermiteFunction i y) *
      (hermiteFunction k (c * τ) + √m * ∫ y in Iic (c * τ), hermiteFunction (2 * m) y)) * hcc
  · field_simp
    linear_combination (-(∫ y in Iic (c * τ), hermiteFunction i y) *
      hermiteFunction k (c * τ)) * hcc

/-! ### The rank-two perturbation -/

/-- The left factor of the rank-two perturbation. Its columns are `-½ ∫_{-∞}^τ φᵢ` and
`c √m (∫_τ^∞ φᵢ(x) ∫ₓ^∞ φ₂ₘ dx - ½ ∫_τ^∞ φᵢ ∫ φ₂ₘ)`. -/
@[expose] def halfLineLeft (c τ : ℝ) (m : ℕ) : Matrix (Fin (2 * m)) (Fin 2) ℝ :=
  of fun i ↦ ![-(∫ x in Iic τ, dilatedHermiteFunction c i x) / 2,
    c * √m * (⟪tailTranslate (dilatedHermiteFunction c i) τ,
      tailTranslate (fun x ↦ ∫ y in Ioi x, dilatedHermiteFunction c (2 * m) y) τ⟫ -
        (∫ x, dilatedHermiteFunction c (2 * m) x) / 2 *
          ∫ x in Ioi τ, dilatedHermiteFunction c i x)]

/-- The right factor of the rank-two perturbation. Its columns are the values `φₖ(τ)`, corrected by
`-c √m ∫_τ^∞ φ₂ₘ` in the last row, and the last basis vector. -/
@[expose] def halfLineRight (c τ : ℝ) (m : ℕ) : Matrix (Fin (2 * m)) (Fin 2) ℝ :=
  of fun k ↦ ![dilatedHermiteFunction c k τ - if (k : ℕ) + 1 = 2 * m then
    c * √m * ∫ x in Ioi τ, dilatedHermiteFunction c (2 * m) x else 0,
      if (k : ℕ) + 1 = 2 * m then 1 else 0]

/-- For the half-line `(-∞, τ]`, the product of the skew Gram matrix with the matrix of the
derivative is `1 - G + L Rᵀ`. -/
private theorem one_sub_gram_add_eq (hc : 0 < c) (τ : ℝ) :
    1 - gram ℝ (fun i : Fin (2 * m) ↦ tailTranslate (dilatedHermiteFunction c i) τ) +
      halfLineLeft c τ m * (halfLineRight c τ m)ᵀ = halfLineMatrix m (c * τ) := by
  have hi := integrable_dilatedHermiteFunction c
  have hs := superexponentialDecay_dilatedHermiteFunction hc
  have hIic {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
      ∫ x in Iic t, f x = (∫ x, f x) - ∫ x in Ioi t, f x := by
    rw [← compl_Ioi, setIntegral_compl measurableSet_Ioi hf]
  rw [← skewGram_Iic_mul_ladderMatrix hc]
  ext i k
  have h2 : Integrable fun x ↦ dilatedHermiteFunction c i x * dilatedHermiteFunction c k x :=
    (memLp_two_dilatedHermiteFunction c i).integrable_mul (memLp_two_dilatedHermiteFunction c k)
  have hgram : ⟪tailTranslate (dilatedHermiteFunction c i) τ,
      tailTranslate (dilatedHermiteFunction c k) τ⟫ =
      ∫ x in Ioi τ, dilatedHermiteFunction c i x * dilatedHermiteFunction c k x := by
    rw [(hs i).inner_tailTranslate_tailTranslate (hs k), integral_comp_add_right_Ioi
      (fun x ↦ dilatedHermiteFunction c i x * dilatedHermiteFunction c k x), zero_add]
  have htail : ⟪tailTranslate (dilatedHermiteFunction c i) τ,
      tailTranslate (fun x ↦ ∫ y in Ioi x, dilatedHermiteFunction c (2 * m) y) τ⟫ =
      ∫ x in Ioi τ, dilatedHermiteFunction c i x *
        ∫ y in Ioi x, dilatedHermiteFunction c (2 * m) y := by
    rw [(hs i).inner_tailTranslate_tailTranslate (hs _).integral_Ioi, integral_comp_add_right_Ioi
      (fun x ↦ dilatedHermiteFunction c i x *
        ∫ y in Ioi x, dilatedHermiteFunction c (2 * m) y), zero_add]
  have h3 : ∫ x in Iic τ, dilatedHermiteFunction c i x *
      ∫ y in Iic x, dilatedHermiteFunction c (2 * m) y =
      (∫ x, dilatedHermiteFunction c i x) * (∫ x, dilatedHermiteFunction c (2 * m) x) / 2 -
        ((∫ x in Ioi τ, dilatedHermiteFunction c i x) * (∫ x, dilatedHermiteFunction c (2 * m) x) -
          ∫ x in Ioi τ, dilatedHermiteFunction c i x *
            ∫ y in Ioi x, dilatedHermiteFunction c (2 * m) y) := by
    rw [hIic (integrable_mul_setIntegral_Iic (hi _) (hi _)),
      integral_mul_setIntegral_Iic hc]
    simp only [hIic (hi (2 * m)), mul_sub]
    rw [integral_sub ((hi _).mul_const _).restrict
      (((hs i).mul (hs (2 * m)).integral_Ioi).integrableOn_Ioi τ), integral_mul_const]
  have horth := integral_dilatedHermiteFunction_mul_dilatedHermiteFunction hc i k
  simp only [← Fin.ext_iff] at horth
  rw [skewGram_Iic_mul_ladderMatrix_apply, hIic h2, horth, h3, ← hgram, ← htail,
    Matrix.add_apply, Matrix.sub_apply, gram_apply, Matrix.one_apply, Matrix.mul_apply,
    Fin.sum_univ_two, hIic (hi (2 * m)) τ,
    eq_add_of_sub_eq' (hIic (hi i) τ).symm]
  simp only [halfLineLeft, halfLineRight, of_apply, transpose_apply, cons_val_zero, cons_val_one]
  generalize (if i = k then (1 : ℝ) else 0) = z
  split_ifs <;> ring

/-! ### The largest particle -/

/-- For a constant `κ`, the probability that all particles of the ensemble of size `2m` lie in `B`
is `κ` times the Pfaffian of the skew Gram matrix of `B`, by de Bruijn's formula. -/
private theorem exists_measureReal_forall_mem_eq (m : ℕ) :
    ∃ κ : ℝ, ∀ B : Set ℝ, MeasurableSet B →
      (hermiteBetaEnsemble 1 (2 * m)).real {x | ∀ i, x i ∈ B} =
        κ * (skewGram √((2 * m : ℕ) / 2) m B).pfaffian := by
  obtain ⟨a, ha⟩ := exists_kernelPfaffian_skewHermiteKernel_eq √((2 * m : ℕ) / 2) m
  have hf : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * m).factorial_ne_zero
  refine ⟨a * (-2) ^ m, fun B hB ↦ ?_⟩
  have hsign (x : Fin (2 * m) → ℝ) : (of fun i j ↦ (SignType.sign (x j - x i) : ℝ)).pfaffian =
      (-2) ^ m * (of fun i j ↦ (SignType.sign (x i - x j) : ℝ) / 2).pfaffian := by
    have h : (of fun i j ↦ (SignType.sign (x j - x i) : ℝ)) =
        (-2 : ℝ) • of fun i j ↦ (SignType.sign (x i - x j) : ℝ) / 2 := by
      ext i j
      simp only [of_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination 2 * sign_sub_div_two_swap (x i) (x j)
    rw [h, pfaffian_smul, Fintype.card_fin, Nat.mul_div_cancel_left _ two_pos]
  have hpdf (x : Fin (2 * m) → ℝ) : hermiteBetaPDFReal 1 (2 * m) x =
      ((2 * m).factorial : ℝ)⁻¹ * (a * (-2) ^ m) *
        ((of fun i j : Fin (2 * m) ↦ dilatedHermiteFunction √((2 * m : ℕ) / 2) i (x j)).det *
          (of fun i j ↦ (SignType.sign (x i - x j) : ℝ) / 2).pfaffian) := by
    have h := ha x
    rw [← goeKernel_def, kernelPfaffian_goeKernel, hsign] at h
    rw [(eq_inv_mul_iff_mul_eq₀ hf).2 h]
    ring
  have hset : {x : Fin (2 * m) → ℝ | ∀ i, x i ∈ B} = univ.pi fun _ ↦ B := by
    ext x
    simp
  rw [hermiteBetaEnsemble_def, funext (hermiteBetaPDF_def 1 (2 * m)), hset,
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (.of_forall fun x ↦ hermiteBetaPDFReal_nonneg 1 _ x)
      (MeasurableSet.univ_pi fun _ ↦ hB).nullMeasurableSet
      (measurable_hermiteBetaPDFReal 1 _).aemeasurable, volume_pi,
    Measure.restrict_pi_pi]
  simp only [hpdf]
  rw [integral_const_mul, integral_det_mul_pfaffian (fun x y ↦ sign_sub_div_two_swap x y)
    fun i j ↦ integrable_skewGram _ B i j, skewGram, mul_comm _ (a * _), mul_assoc,
    inv_mul_cancel_left₀ hf]

/-- The square of the Pfaffian of the skew Gram matrix is its determinant. -/
private theorem pfaffian_skewGram_sq (c : ℝ) (m : ℕ) (B : Set ℝ) :
    (skewGram c m B).pfaffian ^ 2 = (skewGram c m B).det := by
  have h : (skewGram c m B)ᵀ = -skewGram c m B := by
    ext i j
    rw [transpose_apply, Matrix.neg_apply, skewGram, of_apply, of_apply, ← integral_neg,
      ← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [sign_sub_div_two_swap p.1 p.2]
    ring
  refine pfaffian_sq _ h fun i ↦ ?_
  have := congr_fun₂ h i i
  rw [transpose_apply, Matrix.neg_apply] at this
  linarith

/-- **The distribution function of the largest particle of the Hermite ensemble at `β = 1`.** For
`2m` particles, `c > 0` and `√m t = c τ`, the square of the probability that all particles are at
most `t` is the determinant of `1 - G + L Rᵀ`, where `G = [∫_τ^∞ φᵢ φₖ]` is the Gram matrix of the
translates of the first `2m` Hermite functions `φₖ`, dilated by `c`, and `L Rᵀ` has rank two. The
determinant of `1 - G` alone is the probability of the corresponding event at `β = 2`. -/
theorem sq_measureReal_hermiteBetaEnsemble_one_forall_le (hm : m ≠ 0) (hc : 0 < c) {t : ℝ}
    (h : √m * t = c * τ) :
    (hermiteBetaEnsemble 1 (2 * m)).real {x | ∀ i, x i ≤ t} ^ 2 =
      (1 - gram ℝ (fun i : Fin (2 * m) ↦ tailTranslate (dilatedHermiteFunction c i) τ) +
        halfLineLeft c τ m * (halfLineRight c τ m)ᵀ).det := by
  have := isProbabilityMeasure_hermiteBetaEnsemble one_pos (2 * m)
  have hm0 : √((2 * m : ℕ) / 2) = √(m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨κ, hκ⟩ := exists_measureReal_forall_mem_eq m
  rw [hm0] at hκ
  have h1 : 1 = κ * (skewGram √(m : ℝ) m univ).pfaffian := by simpa using hκ univ .univ
  have h2 : (skewGram √(m : ℝ) m univ).det * (ladderMatrix √(m : ℝ) m).det = 1 := by
    rw [← det_mul, skewGram_univ_mul_ladderMatrix hs, det_one]
  have h3 : κ ^ 2 = (ladderMatrix √(m : ℝ) m).det := by
    rw [← pfaffian_skewGram_sq] at h2
    linear_combination (-(κ ^ 2)) * h2 - (ladderMatrix √(m : ℝ) m).det *
      (1 + κ * (skewGram √(m : ℝ) m univ).pfaffian) * h1
  rw [one_sub_gram_add_eq hc, ← h, ← skewGram_Iic_mul_ladderMatrix hs, det_mul,
    ← pfaffian_skewGram_sq, ← h3, ← mul_pow, mul_comm _ κ, ← hκ _ measurableSet_Iic]
  rfl

end TauCeti.Probability
