/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Kernel.Parity
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Pfaffian
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.MeasureTheory.Integral.Determinant.SymmetricGap
import TauCeti.Probability.Determinantal.Kernel.FiniteRank

/-!
# Gaudin's formula for the gap probability of the Hermite ensemble at `β = 1`

The probability that no particle of the Hermite beta ensemble at `β = 1` lies in a window is a
Fredholm Pfaffian of a `2 × 2` matrix kernel. For a symmetric interval `(-s, s)` and an even number
`2m` of particles, Gaudin found that it is a Fredholm determinant of a scalar kernel: the even part
of the Hermite kernel of the ensemble at `β = 2`,

`P(no particle in (-s, s)) = det(I - K₊) = det [δᵢⱼ - ∫_{-s}^{s} φ₂ᵢ φ₂ⱼ]`, `i, j < m`,

where `φₖ` are the Hermite functions at the scale of the ensemble. Integrating the density over the
configurations off `(-s, s)` by de Bruijn's formula gives a multiple of
`det [∫_{|x| ≥ s} φ₂ᵢ φ₂ⱼ]`, by `TauCeti.integral_det_mul_pfaffian_sign_compl_Ioo`. The factor does
not depend on `s`, and `s = 0` shows that it is `1`.

## Main results

* `TauCeti.Probability.evenKernel_hermiteKernel_two_mul`,
  `TauCeti.Probability.oddKernel_hermiteKernel_two_mul`: the parts of the Hermite kernel.
* `TauCeti.Probability.measureReal_hermiteBetaEnsemble_one_particleCount_Ioo_neg_eq_zero_eq_det`,
  `TauCeti.Probability.measureReal_hermiteBetaEnsemble_one_particleCount_Ioo_neg_eq_zero`: Gaudin's
  formula, as a finite determinant and as a Fredholm determinant.
* `TauCeti.Probability.fredholmPfaffian_goeKernel_restrict_Ioo_neg`: the Fredholm Pfaffian of the
  matrix kernel on a symmetric interval as a Fredholm determinant.

## References

* M. Gaudin, *Sur la loi limite de l'espacement des valeurs propres d'une matrice aléatoire*,
  Nucl. Phys. 25 (1961), 447–458.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  Chapter 7.
-/

public section

noncomputable section

open MeasureTheory Matrix Real Set
open scoped Nat

namespace TauCeti.Probability

/-! ### The parts of the Hermite kernel -/

/-- **The even part of the Hermite kernel** of size `2m` is the kernel of the Hermite functions of
even index. -/
theorem evenKernel_hermiteKernel_two_mul (m : ℕ) (x y : ℝ) :
    evenKernel (hermiteKernel (2 * m)) x y = ∑ i : Fin m,
      hermiteEnsembleFunction (2 * m) (2 * i) x * hermiteEnsembleFunction (2 * m) (2 * i) y := by
  rw [evenKernel_apply, hermiteKernel_eq_sum, hermiteKernel_eq_sum, ← Finset.sum_add_distrib,
    Finset.sum_range_two_mul, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hermiteEnsembleFunction_eq_dilatedHermiteFunction, dilatedHermiteFunction_neg,
    (even_two_mul _).neg_one_pow, (even_two_mul _).add_one.neg_one_pow]
  ring

/-- **The odd part of the Hermite kernel** of size `2m` is the kernel of the Hermite functions of
odd index. -/
theorem oddKernel_hermiteKernel_two_mul (m : ℕ) (x y : ℝ) :
    oddKernel (hermiteKernel (2 * m)) x y = ∑ i : Fin m,
      hermiteEnsembleFunction (2 * m) (2 * i + 1) x *
        hermiteEnsembleFunction (2 * m) (2 * i + 1) y := by
  rw [oddKernel_apply, hermiteKernel_eq_sum, hermiteKernel_eq_sum, ← Finset.sum_sub_distrib,
    Finset.sum_range_two_mul, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hermiteEnsembleFunction_eq_dilatedHermiteFunction, dilatedHermiteFunction_neg,
    (even_two_mul _).neg_one_pow, (even_two_mul _).add_one.neg_one_pow]
  ring

/-! ### Gaudin's formula -/

/-- The Gram matrix of the even Hermite functions off `(-s, s)`. -/
private theorem of_setIntegral_compl_Ioo_eq (m : ℕ) (s : ℝ) :
    (of fun i j : Fin m ↦ ∫ x in (Ioo (-s) s)ᶜ, hermiteEnsembleFunction (2 * m) (2 * i) x *
        hermiteEnsembleFunction (2 * m) (2 * j) x) =
      1 - of fun i j : Fin m ↦ ∫ x in Ioo (-s) s, hermiteEnsembleFunction (2 * m) (2 * i) x *
        hermiteEnsembleFunction (2 * m) (2 * j) x := by
  ext i j
  have hi := (memLp_two_hermiteEnsembleFunction (2 * m) (2 * i)).integrable_mul
    (memLp_two_hermiteEnsembleFunction (2 * m) (2 * j))
  have hm : 2 * m ≠ 0 := by have := i.pos; omega
  have h := integral_add_compl (measurableSet_Ioo (a := -s) (b := s)) hi
  simp only [Pi.mul_apply, integral_hermiteEnsembleFunction_mul_hermiteEnsembleFunction hm] at h
  rw [Matrix.sub_apply, of_apply, of_apply, Matrix.one_apply, eq_sub_iff_add_eq', h]
  exact if_congr (by rw [Fin.ext_iff]; omega) rfl rfl

/-- The gap probability is, up to a factor that does not depend on the interval, the Gram
determinant of the even Hermite functions off the interval. -/
private theorem exists_measureReal_particleCount_Ioo_neg_eq (m : ℕ) : ∃ C : ℝ, ∀ s : ℝ,
    (hermiteBetaEnsemble 1 (2 * m)).real {x | particleCount x (Ioo (-s) s) = 0} =
      C * (of fun i j : Fin m ↦ ∫ x in (Ioo (-s) s)ᶜ, hermiteEnsembleFunction (2 * m) (2 * i) x *
        hermiteEnsembleFunction (2 * m) (2 * j) x).det := by
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm
  set c := √((2 * m : ℕ) / 2) with hc
  obtain ⟨a, ha⟩ := exists_kernelPfaffian_correctedPairKernel_eq
    (Matrix.J_transpose (Fin m) ℝ) (Matrix.J_apply_self _ _)
    (fun x ↦ of fun i ↦
      ![skewHermiteFunction c m i x, meanPrimitive (skewHermiteFunction c m i) x])
    (fun x y ↦ (SignType.sign (x - y) : ℝ) / 2) e
  refine ⟨((2 * m)! : ℝ)⁻¹ * (a * ((2 * m)! * ((J (Fin m) ℝ).submatrix e e).pfaffian)),
    fun s ↦ ?_⟩
  -- The density, as a determinant times a Pfaffian.
  have hpdf (x : Fin (2 * m) → ℝ) : hermiteBetaPDFReal 1 (2 * m) x = ((2 * m)! : ℝ)⁻¹ * (a *
      ((of fun i j ↦ Sum.elim (fun k : Fin m ↦ deriv (dilatedHermiteFunction c (2 * k)))
          (fun k : Fin m ↦ dilatedHermiteFunction c (2 * k)) (e i) (x j)).det *
        (of fun i j ↦ (SignType.sign (x i - x j) : ℝ) / 2).pfaffian)) := by
    have h := kernelPfaffian_goeKernel m x
    rw [goeKernel_def, skewHermiteKernel_def, ha] at h
    have hf (i : Fin m ⊕ Fin m) (y : ℝ) : skewHermiteFunction c m i y =
        Sum.elim (fun k : Fin m ↦ deriv (dilatedHermiteFunction c (2 * k)))
          (fun k : Fin m ↦ dilatedHermiteFunction c (2 * k)) i y := by
      rcases i with i | i <;> simp
    simp only [of_apply, cons_val_zero, hf] at h
    rw [eq_inv_mul_iff_mul_eq₀ (by positivity), ← h, mul_assoc]
  have hset : {x : Fin (2 * m) → ℝ | particleCount x (Ioo (-s) s) = 0} =
      univ.pi fun _ ↦ (Ioo (-s) s)ᶜ := by
    ext x
    simp [particleCount_eq_zero_iff]
  have hmeas : MeasurableSet (univ.pi fun _ : Fin (2 * m) ↦ (Ioo (-s) s)ᶜ) :=
    .univ_pi fun _ ↦ measurableSet_Ioo.compl
  rw [hset, measureReal_def, hermiteBetaEnsemble_def, withDensity_apply _ hmeas]
  simp only [hermiteBetaPDF_def]
  rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ hermiteBetaPDFReal_nonneg 1 _ x)
    (measurable_hermiteBetaPDFReal 1 _).aestronglyMeasurable, volume_pi, Measure.restrict_pi_pi]
  simp only [hpdf]
  rw [integral_const_mul, integral_const_mul, integral_det_mul_pfaffian_sign_compl_Ioo
    (fun i x ↦ (hasDerivAt_dilatedHermiteFunction c (2 * i) x).differentiableAt.hasDerivAt)
    (fun i ↦ integrable_dilatedHermiteFunction c _)
    (fun i ↦ integrable_deriv_dilatedHermiteFunction c _)
    (fun i x ↦ by rw [dilatedHermiteFunction_neg, pow_mul, neg_one_sq, one_pow, one_mul])]
  simp only [mul_assoc, hermiteEnsembleFunction_eq_dilatedHermiteFunction, ← hc]

/-- **Gaudin's formula, as a finite determinant.** The probability that none of the `2m` particles
of the Hermite ensemble at `β = 1` lies in `(-s, s)` is `det [δᵢⱼ - ∫_{-s}^{s} φ₂ᵢ φ₂ⱼ]`,
`i, j < m`, for the Hermite functions `φₖ` at the scale of the ensemble. -/
theorem measureReal_hermiteBetaEnsemble_one_particleCount_Ioo_neg_eq_zero_eq_det (m : ℕ) (s : ℝ) :
    (hermiteBetaEnsemble 1 (2 * m)).real {x | particleCount x (Ioo (-s) s) = 0} =
      (1 - of fun i j : Fin m ↦ ∫ x in Ioo (-s) s, hermiteEnsembleFunction (2 * m) (2 * i) x *
        hermiteEnsembleFunction (2 * m) (2 * j) x).det := by
  obtain ⟨C, hC⟩ := exists_measureReal_particleCount_Ioo_neg_eq m
  simp only [of_setIntegral_compl_Ioo_eq] at hC
  -- For `s = 0` the interval is empty, and both sides are `1`.
  have h0 := hC 0
  have := isProbabilityMeasure_hermiteBetaEnsemble one_pos (2 * m)
  have hz : (of fun i j : Fin m ↦ ∫ x in Ioo (-0 : ℝ) 0, hermiteEnsembleFunction (2 * m) (2 * i) x *
      hermiteEnsembleFunction (2 * m) (2 * j) x) = 0 := by
    ext i j
    simp
  rw [hz, sub_zero, det_one, mul_one] at h0
  have hu : {x : Fin (2 * m) → ℝ | particleCount x (Ioo (-0 : ℝ) 0) = 0} = univ := by
    ext x
    simp
  rw [hu, probReal_univ] at h0
  rw [hC s, ← h0, one_mul]

/-- **Gaudin's formula.** The probability that none of the `2m` particles of the Hermite ensemble at
`β = 1` lies in `(-s, s)` is the Fredholm determinant on `(-s, s)` of the even part of the Hermite
kernel, the kernel of the ensemble at `β = 2`. -/
theorem measureReal_hermiteBetaEnsemble_one_particleCount_Ioo_neg_eq_zero (m : ℕ) (s : ℝ) :
    (hermiteBetaEnsemble 1 (2 * m)).real {x | particleCount x (Ioo (-s) s) = 0} =
      fredholmDet (evenKernel (hermiteKernel (2 * m))) (volume.restrict (Ioo (-s) s)) := by
  have hK : evenKernel (hermiteKernel (2 * m)) = fun x y ↦ ∑ i : Fin m,
      hermiteEnsembleFunction (2 * m) (2 * i) x * hermiteEnsembleFunction (2 * m) (2 * i) y :=
    funext₂ (evenKernel_hermiteKernel_two_mul m)
  rw [measureReal_hermiteBetaEnsemble_one_particleCount_Ioo_neg_eq_zero_eq_det, hK,
    fredholmDet_sum_mul fun i j ↦ ((memLp_two_hermiteEnsembleFunction _ _).integrable_mul
      (memLp_two_hermiteEnsembleFunction _ _)).restrict]

/-- On a symmetric interval, the Fredholm Pfaffian of the matrix kernel of the Gaussian orthogonal
ensemble of size `2m` is the Fredholm determinant of the even part of the Hermite kernel. -/
theorem fredholmPfaffian_goeKernel_restrict_Ioo_neg (m : ℕ) (s : ℝ) :
    fredholmPfaffian (goeKernel m) (volume.restrict (Ioo (-s) s)) =
      fredholmDet (evenKernel (hermiteKernel (2 * m))) (volume.restrict (Ioo (-s) s)) := by
  rw [← measureReal_hermiteBetaEnsemble_one_particleCount_eq_zero m measurableSet_Ioo,
    measureReal_hermiteBetaEnsemble_one_particleCount_Ioo_neg_eq_zero]

end TauCeti.Probability
