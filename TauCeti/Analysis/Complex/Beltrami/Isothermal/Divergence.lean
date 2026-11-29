/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The scalar divergence equation for planar isothermal coordinates

In the positively oriented coordinates given by `1, I`, write a real-linear complex structure
as the matrix `[[a, b], [c, -a]]`, with `c > 0`. Its scalar divergence coefficient is the symmetric
matrix `[[-b, a], [a, c]]` of determinant one. A bound on the structure bounds this coefficient
and yields a uniform positive ellipticity constant. If a smooth scalar function solves the
associated divergence equation, the one-form obtained by composing its differential with the
complex structure is closed.
-/

public noncomputable section

open ContinuousAlternatingMap Set Filter
open scoped ComplexConjugate ContDiff Gradient InnerProductSpace

namespace TauCeti.Beltrami

open Complex

/-- The real-linear scalar divergence coefficient corresponding to the complex structure `J`. -/
@[expose]
def isothermalEllipticCoefficient (J : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  -(J.comp (I • ContinuousLinearMap.id ℝ ℂ))

@[simp]
theorem isothermalEllipticCoefficient_apply (J : ℂ →L[ℝ] ℂ) (z : ℂ) :
    isothermalEllipticCoefficient J z = -J (I * z) := by
  simp [isothermalEllipticCoefficient, ContinuousLinearMap.comp_apply]

/-- The two coordinate identities following from `J² = -id` and positive orientation. -/
private theorem isothermal_coordinates (J : ℂ →L[ℝ] ℂ) (hJ : ∀ w, J (J w) = -w)
    (hc : 0 < (J 1).im) :
    (J I).im = -(J 1).re ∧ (J 1).re ^ 2 + (J I).re * (J 1).im = -1 := by
  have h := hJ 1
  rw [J.apply_eq_re_smul_one_add_im_smul_I (J 1)] at h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [add_im, smul_im, neg_im, one_im, neg_zero] at hi
  simp only [add_re, smul_re, neg_re, one_re] at hr
  constructor
  · have hmul : (J 1).im * ((J 1).re + (J I).im) = 0 := by linear_combination hi
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hmul).resolve_left hc.ne')
  · linear_combination hr

/-- The real and imaginary coordinates of the divergence coefficient in the basis `1, I`. -/
theorem isothermalEllipticCoefficient_re_im (J : ℂ →L[ℝ] ℂ) (hJ : ∀ w, J (J w) = -w)
    (hc : 0 < (J 1).im) (z : ℂ) :
    (isothermalEllipticCoefficient J z).re = -(J I).re * z.re + (J 1).re * z.im ∧
    (isothermalEllipticCoefficient J z).im = (J 1).re * z.re + (J 1).im * z.im := by
  have htrace := (isothermal_coordinates J hJ hc).1
  rw [isothermalEllipticCoefficient_apply, J.apply_eq_re_smul_one_add_im_smul_I (I * z)]
  simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add, neg_re, neg_im,
    add_re, add_im, smul_re, smul_im, htrace]
  constructor <;> ring

/-- The coefficient is self-adjoint for the standard real inner product on the plane. -/
theorem isothermalEllipticCoefficient_symmetric (J : ℂ →L[ℝ] ℂ)
    (hJ : ∀ w, J (J w) = -w) (hc : 0 < (J 1).im) (z w : ℂ) :
    inner ℝ (isothermalEllipticCoefficient J z) w =
      inner ℝ z (isothermalEllipticCoefficient J w) := by
  obtain ⟨hzr, hzi⟩ := isothermalEllipticCoefficient_re_im J hJ hc z
  obtain ⟨hwr, hwi⟩ := isothermalEllipticCoefficient_re_im J hJ hc w
  rw [Complex.inner, Complex.inner]
  simp only [mul_re, conj_re, conj_im, hzr, hzi, hwr, hwi]
  ring

/-- The coefficient has determinant one in the real plane. -/
theorem det_isothermalEllipticCoefficient (J : ℂ →L[ℝ] ℂ)
    (hJ : ∀ w, J (J w) = -w) (hc : 0 < (J 1).im) :
    LinearMap.det (isothermalEllipticCoefficient J).toLinearMap = 1 := by
  have hdet := (isothermal_coordinates J hJ hc).2
  rw [LinearMap.det_complex]
  simp [(isothermal_coordinates J hJ hc).1]
  linear_combination -hdet

/-- A bound on the complex structure also bounds its scalar divergence coefficient. -/
theorem norm_isothermalEllipticCoefficient_le (J : ℂ →L[ℝ] ℂ) :
    ‖isothermalEllipticCoefficient J‖ ≤ ‖J‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  rw [isothermalEllipticCoefficient_apply, norm_neg]
  simpa only [norm_mul, norm_I, one_mul] using J.le_opNorm (I * z)

private theorem isothermal_quadratic_identity (J : ℂ →L[ℝ] ℂ)
    (hJ : ∀ w, J (J w) = -w) (hc : 0 < (J 1).im) (z : ℂ) :
    (-(J I).re + (J 1).im) * inner ℝ (isothermalEllipticCoefficient J z) z =
      ‖z‖ ^ 2 + ‖isothermalEllipticCoefficient J z‖ ^ 2 := by
  obtain ⟨hzr, hzi⟩ := isothermalEllipticCoefficient_re_im J hJ hc z
  rw [Complex.inner, Complex.sq_norm, Complex.sq_norm]
  simp only [mul_re, conj_re, conj_im, normSq_apply, hzr, hzi]
  linear_combination -(z.re ^ 2 + z.im ^ 2) * (isothermal_coordinates J hJ hc).2

/-- If the complex structure has operator norm at most `M`, then the associated symmetric
divergence coefficient has ellipticity bounds `(2 M)⁻¹` and `M`. -/
theorem isothermalEllipticCoefficient_elliptic (J : ℂ →L[ℝ] ℂ)
    (hJ : ∀ w, J (J w) = -w) (hc : 0 < (J 1).im) {M : ℝ} (hM : ‖J‖ ≤ M) (z : ℂ) :
    (2 * M)⁻¹ * ‖z‖ ^ 2 ≤ inner ℝ (isothermalEllipticCoefficient J z) z ∧
      inner ℝ (isothermalEllipticCoefficient J z) z ≤ M * ‖z‖ ^ 2 := by
  have hcM : (J 1).im ≤ M := calc
    (J 1).im ≤ |(J 1).im| := le_abs_self _
    _ ≤ ‖J 1‖ := Complex.abs_im_le_norm _
    _ ≤ ‖J‖ := by simpa using J.le_opNorm (1 : ℂ)
    _ ≤ M := hM
  have hbM : -(J I).re ≤ M := calc
    -(J I).re ≤ |(J I).re| := neg_le_abs _
    _ ≤ ‖J I‖ := Complex.abs_re_le_norm _
    _ ≤ ‖J‖ := by simpa using J.le_opNorm I
    _ ≤ M := hM
  have hb : 0 < -(J I).re := by
    have hdet := (isothermal_coordinates J hJ hc).2
    by_contra! h
    nlinarith [mul_nonneg (neg_nonpos.mp h) hc.le, sq_nonneg (J 1).re]
  let Q := inner ℝ (isothermalEllipticCoefficient J z) z
  have hprod : ‖z‖ ^ 2 ≤ (-(J I).re + (J 1).im) * Q := by
    rw [isothermal_quadratic_identity J hJ hc z]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hprod) (add_pos hb hc)
  refine ⟨(inv_mul_le_iff₀ (show 0 < 2 * M by linarith)).2 ?_, ?_⟩
  · exact hprod.trans (mul_le_mul_of_nonneg_right (by linarith) hQ)
  · calc
      Q ≤ ‖isothermalEllipticCoefficient J z‖ * ‖z‖ := real_inner_le_norm _ _
      _ ≤ (M * ‖z‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (((isothermalEllipticCoefficient J).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right ((norm_isothermalEllipticCoefficient_le J).trans hM)
            (norm_nonneg _))) (norm_nonneg _)
      _ = M * ‖z‖ ^ 2 := by ring

/-- The covector obtained by composing the differential of the real height function with `J`. -/
@[expose]
def isothermalConjugateCovector (J : ℂ → ℂ →L[ℝ] ℂ) (v : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (fderiv ℝ v z).comp (J z)

@[simp]
theorem isothermalConjugateCovector_apply (J : ℂ → ℂ →L[ℝ] ℂ) (v : ℂ → ℝ) (z w : ℂ) :
    isothermalConjugateCovector J v z w = fderiv ℝ v z (J z w) := by
  rw [isothermalConjugateCovector, ContinuousLinearMap.comp_apply]

private def covectorFlux : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  -(ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ I)) +
    (I • ofRealCLM).comp (ContinuousLinearMap.apply ℝ ℝ 1)

private theorem covectorFlux_re_im (L : ℂ →L[ℝ] ℝ) :
    (covectorFlux L).re = -L I ∧ (covectorFlux L).im = L 1 := by
  simp [covectorFlux, ContinuousLinearMap.comp_apply, Complex.mul_re, Complex.mul_im]

private theorem gradient_re_im (v : ℂ → ℝ) (z : ℂ) :
    (∇ v z).re = fderiv ℝ v z 1 ∧ (∇ v z).im = fderiv ℝ v z I := by
  have h : (InnerProductSpace.toDual ℝ ℂ) (∇ v z) = fderiv ℝ v z := toDual_gradient
  constructor
  · rw [← h, InnerProductSpace.toDual_apply_apply, real_inner_comm, real_inner_one_left]
  · rw [← h, InnerProductSpace.toDual_apply_apply, real_inner_I_right]

private theorem isothermal_flux_eq (J : ℂ → ℂ →L[ℝ] ℂ) (v : ℂ → ℝ) (z : ℂ)
    (hJ : ∀ w, J z (J z w) = -w) (hc : 0 < (J z 1).im) :
    isothermalEllipticCoefficient (J z) (∇ v z) =
      covectorFlux (isothermalConjugateCovector J v z) := by
  obtain ⟨ha, hb⟩ := isothermalEllipticCoefficient_re_im (J z) hJ hc (∇ v z)
  obtain ⟨hfr, hfi⟩ := covectorFlux_re_im (isothermalConjugateCovector J v z)
  obtain ⟨hvr, hvi⟩ := gradient_re_im v z
  have htrace := (isothermal_coordinates (J z) hJ hc).1
  apply Complex.ext
  · rw [ha, hfr, hvr, hvi, isothermalConjugateCovector_apply]
    rw [(fderiv ℝ v z).apply_eq_re_smul_one_add_im_smul_I (J z I), htrace]
    simp only [smul_eq_mul]
    ring
  · rw [hb, hfi, hvr, hvi, isothermalConjugateCovector_apply]
    rw [(fderiv ℝ v z).apply_eq_re_smul_one_add_im_smul_I (J z 1)]
    simp only [smul_eq_mul]

private theorem trace_complex_re_im (L : ℂ →L[ℝ] ℂ) :
    LinearMap.trace ℝ ℂ L.toLinearMap = (L 1).re + (L I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ basisOneI]
  simp [Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix_apply]

/-- In the real coordinates `1, I`, the exterior derivative of `dv ∘ J` is minus the
divergence of the isothermal coefficient times `∇v`. The derivative of the flux is taken
within a set of unique differentiability, so the formula also applies at a flat side. -/
theorem extDeriv_isothermalConjugateCovector_eq_neg_divergenceWithin
    {J : ℂ → ℂ →L[ℝ] ℂ} {v : ℂ → ℝ} {s : Set ℂ} {x : ℂ} (hx : x ∈ s)
    (hs : UniqueDiffWithinAt ℝ s x) (hJd : DifferentiableAt ℝ J x)
    (hvd : DifferentiableAt ℝ (fderiv ℝ v) x)
    (hJ : ∀ z ∈ s, (∀ w, J z (J z w) = -w) ∧ 0 < (J z 1).im) :
    extDeriv (fun z ↦ ofSubsingletonLIE (0 : Fin 1) (isothermalConjugateCovector J v z)) x
        ![(1 : ℂ), I] =
      -LinearMap.trace ℝ ℂ
        (fderivWithin ℝ (fun z ↦ isothermalEllipticCoefficient (J z) (∇ v z)) s x).toLinearMap := by
  let α := isothermalConjugateCovector J v
  have hα : DifferentiableAt ℝ α x := by
    change DifferentiableAt ℝ (fun z ↦ (fderiv ℝ v z).comp (J z)) x
    exact hvd.clm_comp hJd
  have hflux : EqOn (fun z ↦ isothermalEllipticCoefficient (J z) (∇ v z))
      (fun z ↦ covectorFlux (α z)) s :=
    fun z hz ↦ isothermal_flux_eq J v z (hJ z hz).1 (hJ z hz).2
  have hd := ((covectorFlux.hasFDerivAt).comp x hα.hasFDerivAt).hasFDerivWithinAt.congr' hflux hx
  rw [extDeriv_ofSubsingletonLIE_apply_pair hα, hd.fderivWithin hs, trace_complex_re_im]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    (covectorFlux_re_im _).1, (covectorFlux_re_im _).2]
  ring

end TauCeti.Beltrami
