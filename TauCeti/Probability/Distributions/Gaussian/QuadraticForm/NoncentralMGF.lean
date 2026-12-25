/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Basic
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Moment-generating function of a noncentral Gaussian quadratic form

Let `C` be a positive-semidefinite real covariance matrix, `A` a real symmetric matrix, and `μ` a
mean vector in `EuclideanSpace ℝ ι`. Under the multivariate Gaussian law `multivariateGaussian μ C`,
this file determines the exact exponential-integrability domain of the quadratic form
`x ↦ ⟪x, A.toEuclideanLin x⟫` and computes its moment- and cumulant-generating functions there.

Writing `K = CFC.sqrt C`, `B = K * A * K`, and `c = (K * A).toEuclideanLin μ`, pulling the form
back along `z ↦ μ + K z` yields `⟪μ, A μ⟫ + ⟪z, B z⟫ + 2 ⟪c, z⟫` under `stdGaussian`. In an
orthonormal eigenbasis of `B`, the coordinates are independent standard real Gaussians and the
quadratic-plus-linear form separates into one-dimensional pieces `a * w ^ 2 + b * w`. Each nonzero
piece reduces by completing the square to the noncentral chi-squared law of degree one, while zero
pieces reduce to the real Gaussian moment-generating function. Reassembling via the spectral
representation of `(1 - (2 * t) • B)⁻¹` and the intertwining identity
`K * (1 - s • (K * A * K))⁻¹ * K = (1 - s • (C * A))⁻¹ * C` produces the matrix formula:

```
mgf (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (multivariateGaussian μ C) t =
  (1 - (2 * t) • (A * C)).det ^ (-1 / 2 : ℝ) *
    Real.exp (t * ⟪μ, A.toEuclideanLin μ⟫ +
      2 * t ^ 2 * ⟪μ, (A * (1 - (2 * t) • (C * A))⁻¹ * C * A).toEuclideanLin μ⟫)
```

whenever `(1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C)).PosDef`.

## Main results

* `Matrix.det_one_sub_smul_mul_comm` and `Matrix.isUnit_one_sub_smul_mul_comm` — Sylvester's
  determinant and invertibility commutativity for scaled pencils `1 - s • (A * B)`;
* `Matrix.PosSemidef.det_one_sub_smul_mul_pos`, `Matrix.PosSemidef.isUnit_one_sub_smul_mul`, and
  `Matrix.PosSemidef.sqrt_mul_inv_one_sub_smul_mul_sqrt` — positivity, invertibility, and resolvent
  intertwining for `1 - s • (A * C)` and `1 - s • (C * A)`;
* `Matrix.IsHermitian.inner_toEuclideanLin_inv_one_sub_smul` — spectral expansion of the quadratic
  form of `(1 - s • B)⁻¹`;
* `TauCeti.Probability.mem_integrableExpSet_mul_sq_add_mul_gaussianReal_iff` and
  `TauCeti.Probability.mgf_mul_sq_add_mul_gaussianReal` — exponential-integrability domain and
  moment-generating function of `a * w ^ 2 + b * w` under `gaussianReal 0 1`;
* `TauCeti.Probability.mem_integrableExpSet_quadratic_linear_stdGaussian_iff` and
  `TauCeti.Probability.mgf_quadratic_linear_stdGaussian` — exponential-integrability domain and
  moment-generating function of `⟪z, B z⟫ + ⟪b, z⟫` under the standard Gaussian;
* `TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_mean_iff`,
  `TauCeti.Probability.mgf_inner_toEuclideanLin_multivariateGaussian_mean_sqrt`,
  `TauCeti.Probability.mgf_inner_toEuclideanLin_multivariateGaussian_mean`, and
  `TauCeti.Probability.cgf_inner_toEuclideanLin_multivariateGaussian_mean` — the domain, MGF, and
  CGF of a noncentral Gaussian quadratic form;
* `TauCeti.Probability.mgf_inner_toEuclideanLin_multivariateGaussian_fin_one` — specialization to
  the one-dimensional noncentral chi-squared case.

## References

* J. Zhang, *On the distribution of a quadratic form in normal variates*, REVSTAT 16 (2018),
  Section 3, p. 319.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix MatrixOrder NNReal

/-! ### Matrix pencil positivity, invertibility, and resolvent identities -/

namespace Matrix

section CommRing

variable {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Sylvester's determinant identity for a scaled pencil:
`det (1 - s • (A * B)) = det (1 - s • (B * A))`. -/
theorem det_one_sub_smul_mul_comm (A : Matrix m n R) (B : Matrix n m R) (s : R) :
    (1 - s • (A * B)).det = (1 - s • (B * A)).det := by
  rw [← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul]

/-- Scaled-pencil invertibility commutes: `1 - s • (A * B)` is a unit if and only if
`1 - s • (B * A)` is a unit. -/
theorem isUnit_one_sub_smul_mul_comm (A : Matrix m n R) (B : Matrix n m R) (s : R) :
    IsUnit (1 - s • (A * B)) ↔ IsUnit (1 - s • (B * A)) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_one_sub_smul_mul_comm]

end CommRing

section RealPencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `C` is positive semidefinite and `1 - s • (√C * A * √C)` is positive definite, then
`det (1 - s • (A * C)) > 0`. -/
theorem PosSemidef.det_one_sub_smul_mul_pos {C A : Matrix ι ι ℝ} (hC : C.PosSemidef) {s : ℝ}
    (hs : (1 - s • (CFC.sqrt C * A * CFC.sqrt C)).PosDef) :
    0 < (1 - s • (A * C)).det := by
  rw [← hC.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul A s]
  exact hs.det_pos

/-- If `C` is positive semidefinite and `1 - s • (√C * A * √C)` is positive definite, then
`1 - s • (A * C)` is invertible. -/
theorem PosSemidef.isUnit_one_sub_smul_mul {C A : Matrix ι ι ℝ} (hC : C.PosSemidef) {s : ℝ}
    (hs : (1 - s • (CFC.sqrt C * A * CFC.sqrt C)).PosDef) :
    IsUnit (1 - s • (A * C)) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hC.det_one_sub_smul_mul_pos hs).ne')

/-- Resolvent intertwining for a positive-semidefinite matrix `C`: whenever
`1 - s • (√C * A * √C)` is invertible,
`√C * (1 - s • (√C * A * √C))⁻¹ * √C = (1 - s • (C * A))⁻¹ * C`. -/
theorem PosSemidef.sqrt_mul_inv_one_sub_smul_mul_sqrt {C A : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {s : ℝ} (hs : IsUnit (1 - s • (CFC.sqrt C * A * CFC.sqrt C))) :
    CFC.sqrt C * (1 - s • (CFC.sqrt C * A * CFC.sqrt C))⁻¹ * CFC.sqrt C =
      (1 - s • (C * A))⁻¹ * C := by
  set K := CFC.sqrt C
  have hsq : K * K = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hdet_ca : (1 - s • (C * A)).det = (1 - s • (K * A * K)).det := by
    rw [det_one_sub_smul_mul_comm,
      hC.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul A s]
  have hU_sand : IsUnit (1 - s • (K * A * K)).det := (isUnit_iff_isUnit_det _).mp hs
  have hU_ca : IsUnit (1 - s • (C * A)).det := hdet_ca ▸ hU_sand
  have hintertwine : (1 - s • (C * A)) * K = K * (1 - s • (K * A * K)) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, ← hsq]
    simp only [Matrix.mul_assoc]
  have hcomm : K * (1 - s • (K * A * K))⁻¹ = (1 - s • (C * A))⁻¹ * K := by
    calc K * (1 - s • (K * A * K))⁻¹
        = (1 - s • (C * A))⁻¹ * ((1 - s • (C * A)) * K) * (1 - s • (K * A * K))⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hU_ca, Matrix.one_mul]
      _ = (1 - s • (C * A))⁻¹ * (K * (1 - s • (K * A * K))) * (1 - s • (K * A * K))⁻¹ := by
          rw [hintertwine]
      _ = (1 - s • (C * A))⁻¹ * K := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hU_sand, Matrix.mul_one]
  rw [hcomm, Matrix.mul_assoc, hsq]

/-- Spectral expansion of the quadratic form of `(1 - s • B)⁻¹` for a real symmetric matrix `B`:
whenever `s * λ j ≠ 1` for every eigenvalue `λ j` of `B`,
`⟪c, (1 - s • B)⁻¹ c⟫ = ∑ j, ⟪e j, c⟫ ^ 2 / (1 - s * λ j)`. -/
theorem IsHermitian.inner_toEuclideanLin_inv_one_sub_smul {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    {s : ℝ} (hs : ∀ j, s * hB.eigenvalues j ≠ 1) (c : EuclideanSpace ℝ ι) :
    ⟪c, (1 - s • B)⁻¹.toEuclideanLin c⟫ =
      ∑ j, ⟪hB.eigenvectorBasis j, c⟫ ^ 2 / (1 - s * hB.eigenvalues j) := by
  have hne (j : ι) : 1 - s * hB.eigenvalues j ≠ 0 := sub_ne_zero.mpr (hs j).symm
  have hU : IsUnit (1 - s • B).det := by
    have hdet : (1 - s • B).det = ∏ j, (1 - s * hB.eigenvalues j) := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.det_one_sub_smul s
    rw [isUnit_iff_ne_zero, hdet]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j
  have heig_inv (j : ι) :
      (1 - s • B)⁻¹.toEuclideanLin (hB.eigenvectorBasis j) =
        (1 - s * hB.eigenvalues j)⁻¹ • hB.eigenvectorBasis j := by
    have h1 : (1 - s • B).toEuclideanLin (hB.eigenvectorBasis j) =
        (1 - s * hB.eigenvalues j) • hB.eigenvectorBasis j := by
      simp [map_sub, map_smul, hB.toEuclideanLin_eigenvectorBasis, sub_smul, smul_smul]
    have h2 : (1 - s • B)⁻¹.toEuclideanLin ((1 - s • B).toEuclideanLin (hB.eigenvectorBasis j)) =
        hB.eigenvectorBasis j := by
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul _ hU]
      simp
    rw [h1, map_smul] at h2
    have h3 := congrArg ((1 - s * hB.eigenvalues j)⁻¹ • ·) h2
    simpa [smul_smul, inv_mul_cancel₀ (hne j)] using h3
  have hc : (1 - s • B)⁻¹.toEuclideanLin c =
      ∑ j, (⟪hB.eigenvectorBasis j, c⟫ / (1 - s * hB.eigenvalues j)) •
        hB.eigenvectorBasis j := by
    conv_lhs => rw [← hB.eigenvectorBasis.sum_repr' c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, heig_inv, smul_smul, div_eq_mul_inv]
  rw [hc]
  nth_rewrite 1 [← hB.eigenvectorBasis.sum_repr' c]
  rw [hB.eigenvectorBasis.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [conj_trivial]
  ring

end RealPencil

end Matrix

namespace TauCeti.Probability

/-! ### One-dimensional quadratic-plus-linear Gaussian MGF -/

section OneDim

/-- The square of a shifted standard real Gaussian `w + m` has law `χ²(1; m²)`. -/
private theorem map_sq_add_gaussianReal_zero_one (m : ℝ) :
    (gaussianReal 0 1).map (fun w : ℝ ↦ (w + m) ^ 2) =
      noncentralChiSquaredMeasure 1 (‖m‖₊ ^ 2) := by
  have hcomp : (fun w : ℝ ↦ (w + m) ^ 2) = (fun y : ℝ ↦ y ^ 2) ∘ (· + m) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_add_const m, zero_add,
    gaussianReal_map_sq_noncentral m]

/-- The exponential moment of order `t` of `a * w ^ 2 + b * w` under the standard real Gaussian is
finite if and only if `2 * t * a < 1`. -/
theorem mem_integrableExpSet_mul_sq_add_mul_gaussianReal_iff (a b t : ℝ) :
    t ∈ integrableExpSet (fun w : ℝ ↦ a * w ^ 2 + b * w) (gaussianReal 0 1) ↔
      2 * t * a < 1 := by
  by_cases ha : a = 0
  · subst ha
    have hint : Integrable (fun w : ℝ ↦ Real.exp ((t * b) * w)) (gaussianReal 0 1) := by
      have h : t * b ∈ integrableExpSet (fun w : ℝ ↦ w) (gaussianReal 0 1) := by
        simp [integrableExpSet_fun_id_gaussianReal]
      exact h
    simp only [integrableExpSet, Set.mem_ofPred_eq, zero_mul, zero_add, mul_zero, zero_lt_one,
      iff_true]
    simpa only [mul_assoc] using hint
  · let m : ℝ := b / (2 * a)
    have hcomp (w : ℝ) : a * w ^ 2 + b * w = -(b ^ 2 / (4 * a)) + a * (w + m) ^ 2 := by
      dsimp only [m]
      field_simp
      ring
    have hkey : t ∈ integrableExpSet (fun w : ℝ ↦ a * w ^ 2 + b * w) (gaussianReal 0 1) ↔
        t * a ∈ integrableExpSet id (noncentralChiSquaredMeasure 1 (‖m‖₊ ^ 2)) := by
      simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, hcomp, mul_add, Real.exp_add]
      rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_ne_zero _)),
        ← map_sq_add_gaussianReal_zero_one m,
        integrable_map_measure (by fun_prop) (by fun_prop)]
      simp only [Function.comp_def, mul_assoc]
    rw [hkey, integrableExpSet_id_noncentralChiSquaredMeasure zero_le_one]
    simp only [one_ne_zero, false_and, ↓reduceIte, Set.mem_Iio]
    constructor <;> intro h <;> linarith

/-- Helper for `mgf_mul_sq_add_mul_gaussianReal` in the nonzero-quadratic, convergent regime. -/
private theorem mgf_mul_sq_add_mul_gaussianReal_of_ne_zero {a b t : ℝ} (ha : a ≠ 0)
    (ht : 2 * t * a < 1) :
    mgf (fun w : ℝ ↦ a * w ^ 2 + b * w) (gaussianReal 0 1) t =
      (1 - 2 * t * a) ^ (-1 / 2 : ℝ) * Real.exp (t ^ 2 * b ^ 2 / (2 * (1 - 2 * t * a))) := by
  let m : ℝ := b / (2 * a)
  have hcomp : (fun w : ℝ ↦ a * w ^ 2 + b * w) =
      fun w ↦ -(b ^ 2 / (4 * a)) + a * (w + m) ^ 2 := by
    funext w
    dsimp only [m]
    field_simp
    ring
  have hta : t * a < 2⁻¹ := by linarith
  have h1 : 1 - 2 * t * a ≠ 0 := by linarith
  rw [hcomp, mgf_const_add, mgf_const_mul, mul_comm a t,
    ← mgf_id_map (X := fun w : ℝ ↦ (w + m) ^ 2) (by fun_prop),
    map_sq_add_gaussianReal_zero_one m,
    mgf_id_noncentralChiSquaredMeasure zero_le_one (‖m‖₊ ^ 2) hta]
  have hpow : (-(1 / 2 : ℝ)) = (-1 / 2 : ℝ) := by norm_num
  rw [hpow, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, ← mul_assoc 2 t a]
  have hexp : t * -(b ^ 2 / (4 * a)) + ↑(‖m‖₊ ^ 2) * (t * a) / (1 - 2 * t * a) =
      t ^ 2 * b ^ 2 / (2 * (1 - 2 * t * a)) := by
    simp only [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs, m]
    have h4a : (4 : ℝ) * a ≠ 0 := mul_ne_zero (by norm_num) ha
    have hterm : (b / (2 * a)) ^ 2 * (t * a) = t * b ^ 2 / (4 * a) := by
      rw [div_pow]
      field_simp [ha]
      ring
    rw [hterm]
    apply mul_right_cancel₀ h1
    rw [add_mul, div_mul_cancel₀ _ h1, div_mul_eq_div_div (t ^ 2 * b ^ 2), div_mul_cancel₀ _ h1]
    apply mul_right_cancel₀ h4a
    rw [add_mul, mul_right_comm _ (1 - 2 * t * a), mul_neg, neg_mul, mul_assoc,
      div_mul_cancel₀ _ h4a, div_mul_cancel₀ _ h4a]
    ring
  rw [hexp]

/-- Under Lean's real-power conventions, `x ^ (-1 / 2 : ℝ) = 0` for every `x ≤ 0`. -/
private theorem rpow_neg_half_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    x ^ (-1 / 2 : ℝ) = 0 := by
  rcases hx.lt_or_eq with hlt | heq
  · have hphase : (-1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) := by ring
    rw [Real.rpow_def_of_neg hlt, hphase, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  · rw [heq, Real.zero_rpow (by norm_num)]

/-- The moment-generating function of `a * w ^ 2 + b * w` under the standard real Gaussian is
`(1 - 2 * t * a) ^ (-1 / 2) * exp (t ^ 2 * b ^ 2 / (2 * (1 - 2 * t * a)))`. For `1 ≤ 2 * t * a`,
the exponential is not integrable and both sides are `0` by convention. -/
theorem mgf_mul_sq_add_mul_gaussianReal (a b t : ℝ) :
    mgf (fun w : ℝ ↦ a * w ^ 2 + b * w) (gaussianReal 0 1) t =
      (1 - 2 * t * a) ^ (-1 / 2 : ℝ) * Real.exp (t ^ 2 * b ^ 2 / (2 * (1 - 2 * t * a))) := by
  by_cases ht : 2 * t * a < 1
  · by_cases ha : a = 0
    · subst ha
      have hfun : (fun w : ℝ ↦ (0 : ℝ) * w ^ 2 + b * w) = fun w ↦ b * w := by
        funext w
        ring
      rw [hfun, mgf_const_mul, mgf_fun_id_gaussianReal]
      simp only [mul_zero, sub_zero, Real.one_rpow, one_mul, zero_mul, zero_add, NNReal.coe_one,
        mul_one]
      congr 1
      ring
    · exact mgf_mul_sq_add_mul_gaussianReal_of_ne_zero ha ht
  · have hnot : ¬ Integrable (fun w : ℝ ↦ Real.exp (t * (a * w ^ 2 + b * w))) (gaussianReal 0 1) :=
      fun hint ↦ ht ((mem_integrableExpSet_mul_sq_add_mul_gaussianReal_iff a b t).mp hint)
    rw [mgf_undef hnot, rpow_neg_half_eq_zero_of_nonpos (by linarith), zero_mul]

end OneDim

/-! ### Quadratic-plus-linear forms of a standard Gaussian vector -/

section StdGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In an orthonormal eigenbasis of a real symmetric matrix `B`, the quadratic-plus-linear form
`⟪z, B z⟫ + ⟪b, z⟫` separates coordinatewise into `∑ j, (λ j * w j ^ 2 + ⟪e j, b⟫ * w j)`. -/
private theorem inner_toEuclideanLin_add_inner_sum_smul_eigenvectorBasis {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) (b : EuclideanSpace ℝ ι) (w : ι → ℝ) :
    ⟪∑ j, w j • hB.eigenvectorBasis j,
        B.toEuclideanLin (∑ j, w j • hB.eigenvectorBasis j)⟫ +
        ⟪b, ∑ j, w j • hB.eigenvectorBasis j⟫ =
      ∑ j, (hB.eigenvalues j * w j ^ 2 + ⟪hB.eigenvectorBasis j, b⟫ * w j) := by
  have hq : ⟪∑ j, w j • hB.eigenvectorBasis j,
        B.toEuclideanLin (∑ j, w j • hB.eigenvectorBasis j)⟫ =
      ∑ j, hB.eigenvalues j * w j ^ 2 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
      hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis w
  have hl : ⟪b, ∑ j, w j • hB.eigenvectorBasis j⟫ =
      ∑ j, ⟪hB.eigenvectorBasis j, b⟫ * w j := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm, mul_comm]
  rw [hq, hl, ← Finset.sum_add_distrib]

/-- The exponential moment of order `t` of `⟪z, B z⟫ + ⟪b, z⟫` under the standard Gaussian vector
is finite if and only if `1 - (2 * t) • B` is positive definite. -/
theorem mem_integrableExpSet_quadratic_linear_stdGaussian_iff {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) (b : EuclideanSpace ℝ ι) (t : ℝ) :
    t ∈ integrableExpSet (fun z ↦ ⟪z, B.toEuclideanLin z⟫ + ⟪b, z⟫)
        (stdGaussian (EuclideanSpace ℝ ι)) ↔
      (1 - (2 * t) • B).PosDef := by
  rw [hB.posDef_one_sub_smul_iff (2 * t)]
  have hpi : t ∈ integrableExpSet
        (fun w : ι → ℝ ↦ ∑ j, (hB.eigenvalues j * w j ^ 2 + ⟪hB.eigenvectorBasis j, b⟫ * w j))
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ↔
      ∀ j, 2 * t * hB.eigenvalues j < 1 := by
    rw [TauCeti.integrableExpSet_sum_pi fun j (u : ℝ) ↦
        hB.eigenvalues j * u ^ 2 + ⟪hB.eigenvectorBasis j, b⟫ * u,
      Set.mem_iInter]
    simp only [mem_integrableExpSet_mul_sq_add_mul_gaussianReal_iff]
  rw [← hpi]
  simp only [integrableExpSet, Set.mem_ofPred_eq]
  rw [stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
    integrable_map_measure (by fun_prop) (Measurable.aemeasurable (by fun_prop)),
    Function.comp_def]
  simp only [inner_toEuclideanLin_add_inner_sum_smul_eigenvectorBasis]

/-- The moment-generating function of a quadratic-plus-linear form `z ↦ ⟪z, B z⟫ + ⟪b, z⟫` under
the standard Gaussian vector is
`det (1 - (2 * t) • B) ^ (-1 / 2) * exp (t ^ 2 / 2 * ⟪b, (1 - (2 * t) • B)⁻¹ b⟫)` whenever
`1 - (2 * t) • B` is positive definite. -/
theorem mgf_quadratic_linear_stdGaussian {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (b : EuclideanSpace ℝ ι) {t : ℝ} (ht : (1 - (2 * t) • B).PosDef) :
    mgf (fun z ↦ ⟪z, B.toEuclideanLin z⟫ + ⟪b, z⟫) (stdGaussian (EuclideanSpace ℝ ι)) t =
      (1 - (2 * t) • B).det ^ (-1 / 2 : ℝ) *
        Real.exp (t ^ 2 / 2 * ⟪b, (1 - (2 * t) • B)⁻¹.toEuclideanLin b⟫) := by
  have ht' : ∀ j, 2 * t * hB.eigenvalues j < 1 := (hB.posDef_one_sub_smul_iff (2 * t)).mp ht
  have hdet : (1 - (2 * t) • B).det = ∏ j, (1 - 2 * t * hB.eigenvalues j) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.det_one_sub_smul (2 * t)
  rw [stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
    mgf_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), Function.comp_def]
  simp only [inner_toEuclideanLin_add_inner_sum_smul_eigenvectorBasis]
  rw [TauCeti.mgf_sum_pi fun j (u : ℝ) ↦
      hB.eigenvalues j * u ^ 2 + ⟪hB.eigenvectorBasis j, b⟫ * u]
  simp_rw [mgf_mul_sq_add_mul_gaussianReal]
  rw [Finset.prod_mul_distrib,
    Real.finsetProd_rpow _ _ (fun j _ ↦ by linarith [ht' j]) _, ← hdet, ← Real.exp_sum,
    hB.inner_toEuclideanLin_inv_one_sub_smul (fun j ↦ (ht' j).ne) b, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hne : 1 - 2 * t * hB.eigenvalues j ≠ 0 := by linarith [ht' j]
  field_simp [hne]

end StdGaussian

/-! ### Noncentral multivariate Gaussian quadratic forms -/

section MultivariateGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expanding the quadratic form `x ↦ ⟪x, A x⟫` of a symmetric matrix `A` at `x = μ + √C z`. -/
private theorem inner_toEuclideanLin_add_toEuclideanCLM_sqrt (C : Matrix ι ι ℝ)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (μ z : EuclideanSpace ℝ ι) :
    ⟪μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z,
        A.toEuclideanLin (μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z)⟫ =
      ⟪μ, A.toEuclideanLin μ⟫ +
        (⟪z, (CFC.sqrt C * A * CFC.sqrt C).toEuclideanLin z⟫ +
          ⟪(2 : ℝ) • (CFC.sqrt C * A).toEuclideanLin μ, z⟫) := by
  have hK : (CFC.sqrt C).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  have hsymA : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymK : (CFC.sqrt C).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hK
  have hcross1 : ⟪μ, A.toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z)⟫ =
      ⟪(CFC.sqrt C * A).toEuclideanLin μ, z⟫ := by
    rw [Matrix.toEuclideanCLM_apply, ← hsymA, ← hsymK,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hcross2 : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z, A.toEuclideanLin μ⟫ =
      ⟪(CFC.sqrt C * A).toEuclideanLin μ, z⟫ := by
    rw [Matrix.toEuclideanCLM_apply, hsymK, real_inner_comm,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin, hcross1, hcross2, real_inner_smul_left]
  ring

/-- The exponential moment of order `t` of `x ↦ ⟪x, A x⟫` for a symmetric matrix `A` under
`multivariateGaussian μ C` is finite if and only if `1 - (2 * t) • (√C * A * √C)` is positive
definite. No hypothesis on `C` is needed. -/
theorem mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_mean_iff
    (C : Matrix ι ι ℝ) {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (μ : EuclideanSpace ℝ ι) (t : ℝ) :
    t ∈ integrableExpSet (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (multivariateGaussian μ C) ↔
      (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C)).PosDef := by
  have hB := Matrix.isHermitian_sqrt_mul_mul_sqrt C hA
  rw [← mem_integrableExpSet_quadratic_linear_stdGaussian_iff hB
      ((2 : ℝ) • (CFC.sqrt C * A).toEuclideanLin μ) t]
  simp only [integrableExpSet, Set.mem_ofPred_eq, multivariateGaussian]
  rw [integrable_map_measure (by fun_prop) (Measurable.aemeasurable (by fun_prop)),
    Function.comp_def]
  simp only [inner_toEuclideanLin_add_toEuclideanCLM_sqrt C hA, mul_add, Real.exp_add]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_ne_zero _)) _

/-- Square-root form of the moment-generating function of `x ↦ ⟪x, A x⟫` under
`multivariateGaussian μ C`, valid for every `C` without assuming `C.PosSemidef`. -/
theorem mgf_inner_toEuclideanLin_multivariateGaussian_mean_sqrt (C : Matrix ι ι ℝ)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (μ : EuclideanSpace ℝ ι) {t : ℝ}
    (ht : (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C)).PosDef) :
    mgf (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (multivariateGaussian μ C) t =
      (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C)).det ^ (-1 / 2 : ℝ) *
        Real.exp (t * ⟪μ, A.toEuclideanLin μ⟫ +
          2 * t ^ 2 * ⟪μ, (A * CFC.sqrt C *
            (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C))⁻¹ *
              CFC.sqrt C * A).toEuclideanLin μ⟫) := by
  have hB := Matrix.isHermitian_sqrt_mul_mul_sqrt C hA
  have hK : (CFC.sqrt C).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  rw [multivariateGaussian, mgf_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop),
    Function.comp_def]
  simp only [inner_toEuclideanLin_add_toEuclideanCLM_sqrt C hA]
  rw [mgf_const_add, mgf_quadratic_linear_stdGaussian hB _ ht, ← mul_assoc,
    mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,
    Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_mul, hA.eq, hK.eq]
  simp only [Matrix.mul_assoc]
  ring

/-- **Moment-generating function of a noncentral Gaussian quadratic form.** Under the Gaussian law
with mean `μ` and positive-semidefinite covariance `C`, for a symmetric `A` and a real `t` with
`1 - (2 * t) • (√C * A * √C)` positive definite, the moment-generating function of the quadratic
form `x ↦ ⟪x, A x⟫` at `t` is
`det (1 - 2t A C) ^ (-1/2) * exp (t ⟪μ, A μ⟫ + 2 t² ⟪μ, A (1 - 2t C A)⁻¹ C A μ⟫)`. -/
theorem mgf_inner_toEuclideanLin_multivariateGaussian_mean {C A : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hA : A.IsHermitian) (μ : EuclideanSpace ℝ ι) {t : ℝ}
    (ht : (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C)).PosDef) :
    mgf (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (multivariateGaussian μ C) t =
      (1 - (2 * t) • (A * C)).det ^ (-1 / 2 : ℝ) *
        Real.exp (t * ⟪μ, A.toEuclideanLin μ⟫ +
          2 * t ^ 2 * ⟪μ, (A * (1 - (2 * t) • (C * A))⁻¹ * C * A).toEuclideanLin μ⟫) := by
  rw [mgf_inner_toEuclideanLin_multivariateGaussian_mean_sqrt C hA μ ht,
    hC.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul A (2 * t)]
  have hres : A * CFC.sqrt C * (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C))⁻¹ * CFC.sqrt C * A =
      A * (1 - (2 * t) • (C * A))⁻¹ * C * A := by
    calc A * CFC.sqrt C * (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C))⁻¹ * CFC.sqrt C * A
        = A * (CFC.sqrt C * (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C))⁻¹ * CFC.sqrt C) * A := by
          simp only [Matrix.mul_assoc]
      _ = A * ((1 - (2 * t) • (C * A))⁻¹ * C) * A := by
          rw [hC.sqrt_mul_inv_one_sub_smul_mul_sqrt ht.isUnit]
      _ = A * (1 - (2 * t) • (C * A))⁻¹ * C * A := by
          simp only [Matrix.mul_assoc]
  rw [hres]

/-- **Cumulant-generating function of a noncentral Gaussian quadratic form.** On its domain, the
cumulant-generating function of `x ↦ ⟪x, A x⟫` under `multivariateGaussian μ C` is
`-1 / 2 * log (det (1 - 2t A C)) + t ⟪μ, A μ⟫ + 2 t² ⟪μ, A (1 - 2t C A)⁻¹ C A μ⟫`. -/
theorem cgf_inner_toEuclideanLin_multivariateGaussian_mean {C A : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hA : A.IsHermitian) (μ : EuclideanSpace ℝ ι) {t : ℝ}
    (ht : (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C)).PosDef) :
    cgf (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (multivariateGaussian μ C) t =
      -1 / 2 * Real.log (1 - (2 * t) • (A * C)).det +
        t * ⟪μ, A.toEuclideanLin μ⟫ +
        2 * t ^ 2 * ⟪μ, (A * (1 - (2 * t) • (C * A))⁻¹ * C * A).toEuclideanLin μ⟫ := by
  have hdet_pos : 0 < (1 - (2 * t) • (A * C)).det := hC.det_one_sub_smul_mul_pos ht
  rw [cgf, mgf_inner_toEuclideanLin_multivariateGaussian_mean hC hA μ ht,
    Real.log_mul (Real.rpow_pos_of_pos hdet_pos _).ne' (Real.exp_ne_zero _),
    Real.log_rpow hdet_pos, Real.log_exp, add_assoc]

/-- Helper for the convergent regime `t < 1 / 2` of
`mgf_inner_toEuclideanLin_multivariateGaussian_fin_one`. -/
private theorem mgf_inner_toEuclideanLin_multivariateGaussian_fin_one_of_lt (a : ℝ) {t : ℝ}
    (ht : t < 1 / 2) :
    mgf (fun x : EuclideanSpace ℝ (Fin 1) ↦
          ⟪x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫)
        (multivariateGaussian (WithLp.toLp 2 ![a]) 1) t =
      (1 - 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (a ^ 2 * t / (1 - 2 * t)) := by
  have hb : 0 < 1 - 2 * t := by linarith
  have hmat : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 * t) • (1 * 1) = (1 - 2 * t) • 1 := by
    rw [Matrix.mul_one, sub_smul, one_smul]
  have hpen : (1 - (2 * t) • (CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1 *
      CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosDef := by
    rw [CFC.sqrt_one, Matrix.mul_one, hmat]
    exact (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul hb
  rw [mgf_inner_toEuclideanLin_multivariateGaussian_mean Matrix.PosSemidef.one
    Matrix.isHermitian_one (WithLp.toLp 2 ![a]) hpen]
  have hdet : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 * t) • (1 * 1)).det = 1 - 2 * t := by
    rw [hmat, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, pow_one, mul_one]
  have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 * t) • (1 * 1))⁻¹ = (1 - 2 * t)⁻¹ • 1 := by
    rw [hmat]
    exact Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul, Matrix.one_mul, mul_inv_cancel₀ hb.ne', one_smul])
  have hinner : ⟪WithLp.toLp 2 ![a],
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (WithLp.toLp 2 ![a])⟫ = a ^ 2 := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      EuclideanSpace.real_norm_sq_eq]
    simp
  have hinner2 : ⟪WithLp.toLp 2 ![a],
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) * ((1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 * t) • (1 * 1))⁻¹ *
        1 * 1).toEuclideanLin (WithLp.toLp 2 ![a])⟫ = (1 - 2 * t)⁻¹ * a ^ 2 := by
    rw [hinv, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, map_smul, LinearMap.smul_apply,
      real_inner_smul_right, hinner]
  rw [hdet, hinner, hinner2]
  congr 2
  apply mul_right_cancel₀ hb.ne'
  rw [add_mul, div_mul_cancel₀ _ hb.ne']
  have hcancel : 2 * t ^ 2 * ((1 - 2 * t)⁻¹ * a ^ 2) * (1 - 2 * t) = 2 * t ^ 2 * a ^ 2 := by
    calc 2 * t ^ 2 * ((1 - 2 * t)⁻¹ * a ^ 2) * (1 - 2 * t)
        = 2 * t ^ 2 * a ^ 2 * ((1 - 2 * t)⁻¹ * (1 - 2 * t)) := by ring
      _ = 2 * t ^ 2 * a ^ 2 := by rw [inv_mul_cancel₀ hb.ne', mul_one]
  rw [hcancel]
  ring

/-- One-dimensional specialization: for `C = 1`, `A = 1`, and mean `(a)` on `ℝ¹`, the noncentral
quadratic-form MGF simplifies to `(1 - 2 * t) ^ (-1 / 2) * exp (a ^ 2 * t / (1 - 2 * t))`, the
MGF of `χ²(1; a²)`. For `1 / 2 ≤ t` both sides are `0` by convention. -/
theorem mgf_inner_toEuclideanLin_multivariateGaussian_fin_one (a t : ℝ) :
    mgf (fun x : EuclideanSpace ℝ (Fin 1) ↦
          ⟪x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫)
        (multivariateGaussian (WithLp.toLp 2 ![a]) 1) t =
      (1 - 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (a ^ 2 * t / (1 - 2 * t)) := by
  by_cases ht : t < 1 / 2
  · exact mgf_inner_toEuclideanLin_multivariateGaussian_fin_one_of_lt a ht
  · have hnot_pos : ¬ (1 - (2 * t) • (CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1 *
        CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosDef := fun h ↦ by
      have h0 := h.diag_pos (i := 0)
      simp at h0
      linarith
    have hnot : ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (t * ⟪x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫))
        (multivariateGaussian (WithLp.toLp 2 ![a]) 1) := fun hint ↦
      hnot_pos ((mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_mean_iff
        1 Matrix.isHermitian_one (WithLp.toLp 2 ![a]) t).mp hint)
    rw [mgf_undef hnot, rpow_neg_half_eq_zero_of_nonpos (by linarith), zero_mul]

end MultivariateGaussian

/-! ### Checks and sharpness examples -/

section Checks

/-- Recovery of the centred formula (`μ = 0`): specializing
`mgf_inner_toEuclideanLin_multivariateGaussian_mean` at `μ = 0` matches
`mgf_inner_toEuclideanLin_multivariateGaussian`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {C A : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hA : A.IsHermitian) {t : ℝ}
    (ht : (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C)).PosDef) :
    (1 - (2 * t) • (A * C)).det ^ (-1 / 2 : ℝ) *
        Real.exp (t * ⟪(0 : EuclideanSpace ℝ ι), A.toEuclideanLin 0⟫ +
          2 * t ^ 2 * ⟪(0 : EuclideanSpace ℝ ι),
            (A * (1 - (2 * t) • (C * A))⁻¹ * C * A).toEuclideanLin 0⟫) =
      (1 - (2 * t) • (A * C)).det ^ (-1 / 2 : ℝ) := by
  rw [← mgf_inner_toEuclideanLin_multivariateGaussian_mean hC hA 0 ht,
    mgf_inner_toEuclideanLin_multivariateGaussian hC hA ht]

/-- In one dimension, `mgf_inner_toEuclideanLin_multivariateGaussian_fin_one` matches the MGF of
`noncentralChiSquaredMeasure 1 (‖a‖₊ ^ 2)`. -/
example (a : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    mgf (fun x : EuclideanSpace ℝ (Fin 1) ↦
          ⟪x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫)
        (multivariateGaussian (WithLp.toLp 2 ![a]) 1) t =
      mgf id (noncentralChiSquaredMeasure 1 (‖a‖₊ ^ 2)) t := by
  rw [mgf_inner_toEuclideanLin_multivariateGaussian_fin_one a t,
    mgf_id_noncentralChiSquaredMeasure zero_le_one (‖a‖₊ ^ 2) (by simpa only [one_div] using ht)]
  simp only [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]
  congr 1
  norm_num

/-- Singular 3D check: for `C = diag(1, 1, 0)`, `A = !![1, 0, 0; 0, 0, 1; 0, 1, 1]`, and
`μ = (0, 0, 1)`, the quadratic form is `w₁² + 2 w₂ + 1` and its MGF at `t < 1 / 2` is
`(1 - 2 * t) ^ (-1 / 2) * exp (t + 2 * t ^ 2)`. -/
example {t : ℝ} (ht : t < 1 / 2) :
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 1]
    let μ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    mgf (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (multivariateGaussian μ C) t =
      (1 - 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (t + 2 * t ^ 2) := by
  intro C A μ
  have hb : 0 < 1 - 2 * t := by linarith
  have hC : C.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hK : CFC.sqrt C = C := by
    rw [Matrix.sqrt_diagonal fun i ↦ by fin_cases i <;> norm_num]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hpen_eq : 1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C) =
      Matrix.diagonal ![1 - 2 * t, 1, 1] := by
    rw [hK]; ext i j; fin_cases i <;> fin_cases j <;> simp [C, A]
  have hpen : (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C)).PosDef := by
    rw [hpen_eq]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [hb]
  rw [mgf_inner_toEuclideanLin_multivariateGaussian_mean hC hA μ hpen]
  have hdet : (1 - (2 * t) • (A * C)).det = 1 - 2 * t := by
    rw [← hC.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul A (2 * t), hpen_eq,
      Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
  have hinv : (1 - (2 * t) • (C * A))⁻¹ = !![(1 - 2 * t)⁻¹, 0, 0; 0, 1, 2 * t; 0, 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, A, Matrix.mul_apply, Fin.sum_univ_three,
      mul_inv_cancel₀ hb.ne']
  have hq1 : ⟪μ, A.toEuclideanLin μ⟫ = 1 := by
    simp [μ, A, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_three]
  have hmat2 : A * (1 - (2 * t) • (C * A))⁻¹ * C * A =
      !![(1 - 2 * t)⁻¹, 0, 0; 0, 0, 0; 0, 0, 1] := by
    rw [hinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal]
  have hq2 : ⟪μ, (A * (1 - (2 * t) • (C * A))⁻¹ * C * A).toEuclideanLin μ⟫ = 1 := by
    rw [hmat2]
    simp [μ, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_three]
  rw [hdet, hq1, hq2]
  congr 2
  ring

/-- Sharpness of `hC : C.PosSemidef`: for `C = -1`, `A = 1`, `μ = 0`, `t = 1` on `Fin 1`, `A` is
symmetric and `1 - (2 * t) • (√C * A * √C) = 1` is positive definite, yet the formula fails. -/
example :
    let C : Matrix (Fin 1) (Fin 1) ℝ := -1
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let μ : EuclideanSpace ℝ (Fin 1) := 0
    let t : ℝ := 1
    A.IsHermitian ∧ (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C)).PosDef ∧
      mgf (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (multivariateGaussian μ C) t ≠
        (1 - (2 * t) • (A * C)).det ^ (-1 / 2 : ℝ) *
          Real.exp (t * ⟪μ, A.toEuclideanLin μ⟫ +
            2 * t ^ 2 * ⟪μ, (A * (1 - (2 * t) • (C * A))⁻¹ * C * A).toEuclideanLin μ⟫) := by
  intro C A μ t
  have hnot : ¬ C.PosSemidef := fun h ↦ by
    have h0 := h.diag_nonneg (i := 0)
    simp [C] at h0
    linarith
  have hK : CFC.sqrt C = 0 := CFC.sqrt_of_not_nonneg (by rwa [Matrix.nonneg_iff_posSemidef])
  refine ⟨Matrix.isHermitian_one, ?_, ?_⟩
  · simpa [hK] using Matrix.PosDef.one
  · rw [multivariateGaussian_of_not_posSemidef μ hnot, mgf, integral_dirac]
    simp only [μ, A, C, t, map_zero, inner_zero_right, mul_zero, add_zero, Real.exp_zero, mul_one,
      Matrix.one_mul, smul_neg, sub_neg_eq_add]
    have hdet : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (2 : ℝ) • 1).det = 3 := by
      have h3 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + (2 : ℝ) • 1 = (3 : ℝ) • 1 := by
        ext i j; fin_cases i; fin_cases j; norm_num
      rw [h3, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, pow_one, mul_one]
    rw [hdet]
    exact ne_of_gt
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3)
        (by norm_num : (-1 / 2 : ℝ) < 0))

/-- Helper for the non-symmetric sharpness check: for `C = diag(1, 0)`, `A = !![0, 1; 0, 0]`,
and `μ = (0, 1)`, the quadratic form reduces to the first standard Gaussian coordinate `w₀`. -/
private theorem mgf_nonsymm_fin_two_example :
    mgf (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ⟪x, (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x⟫)
        (multivariateGaussian (WithLp.toLp 2 ![0, 1]) (Matrix.diagonal ![1, 0])) 1 =
      Real.exp (1 / 2) := by
  have hK : CFC.sqrt (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![1, 0] := by
    rw [Matrix.sqrt_diagonal fun i ↦ by fin_cases i <;> norm_num]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [multivariateGaussian_eq_map_pi,
    mgf_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), Function.comp_def]
  have hfun : (fun y : Fin 2 → ℝ ↦
        ⟪WithLp.toLp 2 ![0, 1] + Matrix.toEuclideanCLM (𝕜 := ℝ)
            (CFC.sqrt (Matrix.diagonal ![1, 0])) ((EuclideanSpace.equiv (Fin 2) ℝ).symm y),
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
            (WithLp.toLp 2 ![0, 1] + Matrix.toEuclideanCLM (𝕜 := ℝ)
              (CFC.sqrt (Matrix.diagonal ![1, 0])) ((EuclideanSpace.equiv (Fin 2) ℝ).symm y))⟫) =
      fun y ↦ y 0 := by
    funext y
    have hCy : Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ))
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm y) = WithLp.toLp 2 ![y 0, 0] := by
      rw [hK]; ext i; fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hCy]; simp [Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_two]
  rw [hfun, ← mgf_id_map (X := fun y : Fin 2 → ℝ ↦ y 0) (measurable_pi_apply 0).aemeasurable,
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).map_eq, mgf_id_gaussianReal]
  norm_num

/-- Sharpness of `hA : A.IsHermitian`: for `C = diag(1, 0)`, non-symmetric `A = !![0, 1; 0, 0]`,
`μ = (0, 1)`, and `t = 1`, both `C.PosSemidef` and `(1 - 2 • (√C * A * √C)).PosDef` hold, yet
LHS = `exp (1 / 2) ≠ 1` = RHS. -/
example :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let t : ℝ := 1
    C.PosSemidef ∧ (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C)).PosDef ∧
      mgf (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (multivariateGaussian μ C) t ≠
        (1 - (2 * t) • (A * C)).det ^ (-1 / 2 : ℝ) *
          Real.exp (t * ⟪μ, A.toEuclideanLin μ⟫ +
            2 * t ^ 2 * ⟪μ, (A * (1 - (2 * t) • (C * A))⁻¹ * C * A).toEuclideanLin μ⟫) := by
  intro C A μ t
  have hC : C.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hK : CFC.sqrt C = C := by
    rw [Matrix.sqrt_diagonal fun i ↦ by fin_cases i <;> norm_num]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hKAK : CFC.sqrt C * A * CFC.sqrt C = 0 := by
    rw [hK]; ext i j; fin_cases i <;> fin_cases j <;> simp [C, A]
  refine ⟨hC, by simpa [hKAK] using Matrix.PosDef.one, ?_⟩
  have hAC : A * C = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [C, A]
  have hinv : (1 - (2 * t) • (C * A))⁻¹ = !![1, 2; 0, 1] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, A, t, Matrix.mul_apply, Fin.sum_univ_two]
  have hprod : A * (1 - (2 * t) • (C * A))⁻¹ * C * A = 0 := by
    rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]
  have hq1 : ⟪μ, A.toEuclideanLin μ⟫ = 0 := by
    simp [μ, A, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_two]
  rw [mgf_nonsymm_fin_two_example, hAC, hprod, hq1]
  simp only [smul_zero, sub_zero, Matrix.det_one, Real.one_rpow, one_mul, map_zero,
    LinearMap.zero_apply, inner_zero_right, mul_zero, add_zero, Real.exp_zero]
  exact ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num))

/-- Sharpness of `ht : (1 - (2 * t) • (√C * A * √C)).PosDef`: for `C = 1`, `A = 1`, `μ = 0`, and
`t = 1` on `Fin 2`, `C` is positive semidefinite and `A` is symmetric, yet LHS = `0 ≠ 1` = RHS
(the determinant `det (-1) = 1` is still positive even though the pencil is negative definite). -/
example :
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    let t : ℝ := 1
    C.PosSemidef ∧ A.IsHermitian ∧
      mgf (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (multivariateGaussian μ C) t ≠
        (1 - (2 * t) • (A * C)).det ^ (-1 / 2 : ℝ) *
          Real.exp (t * ⟪μ, A.toEuclideanLin μ⟫ +
            2 * t ^ 2 * ⟪μ, (A * (1 - (2 * t) • (C * A))⁻¹ * C * A).toEuclideanLin μ⟫) := by
  intro C A μ t
  refine ⟨Matrix.PosSemidef.one, Matrix.isHermitian_one, ?_⟩
  have hnot_pos : ¬ (1 - (2 * t) • (CFC.sqrt C * A * CFC.sqrt C)).PosDef := fun h ↦ by
    have h0 := h.diag_pos (i := 0)
    simp [C, A, t] at h0
  have hnot_int : ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (t * ⟪x, A.toEuclideanLin x⟫)) (multivariateGaussian μ C) := by
    intro hint
    have hmem : t ∈ integrableExpSet (fun x ↦ ⟪x, A.toEuclideanLin x⟫)
        (multivariateGaussian μ C) := hint
    exact hnot_pos ((mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_mean_iff
      C Matrix.isHermitian_one μ t).mp hmem)
  rw [mgf_undef hnot_int]
  have hdet : (1 - (2 * t) • (A * C)).det = 1 := by
    have hneg : 1 - (2 * t) • (A * C) = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, A, t] <;> norm_num
    rw [hneg, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  rw [hdet]
  simp [μ]

end Checks

end TauCeti.Probability
