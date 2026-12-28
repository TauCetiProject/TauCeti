/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Kernel
public import TauCeti.Probability.Determinantal.SineKernel
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Integral.MeanPrimitive

/-!
# The matrix sine kernel of the orthogonal ensembles

Let `S(t) = sin (π t) / (π t)`, `S(0) = 1`, so that `S(x - y)` is the sine kernel
(`TauCeti.sineKernel`). The local eigenvalue statistics of the Gaussian orthogonal ensemble in the
bulk are described by the `2 × 2` matrix kernel

`K(x, y) = !![-S'(t), S(t); -S(t), ∫₀ᵗ S(u) du - sign(t) / 2]`, `t = x - y`,

(`TauCeti.goeSineKernel`): the limiting correlation functions are the Pfaffians
`pf [K(xᵢ, xⱼ)]`, and the limiting gap probabilities the Fredholm Pfaffians of `K`. This file
defines the kernel and proves its elementary properties. The convergence of the kernels of the
Gaussian orthogonal ensembles to it is in
`TauCeti.Probability.RandomMatrices.GaussianEnsemble.OrthogonalBulkLimit`.

## Main definitions

* `TauCeti.goeSineKernel`: the matrix sine kernel of the orthogonal ensembles.

## Main results

* `TauCeti.goeSineKernel_transpose`: the kernel is skew, `K(y, x)ᵀ = -K(x, y)`.
* `TauCeti.goeSineKernel_add_right`: the kernel is translation invariant.
* `TauCeti.measurable_goeSineKernel`, `TauCeti.exists_forall_abs_goeSineKernel_le`: its entries are
  measurable, and bounded for bounded `x - y`.
* `TauCeti.kernelPfaffian_goeSineKernel_two`: the two-point correlation function
  `1 - S(t)² + S'(t) (∫₀ᵗ S - sign(t) / 2)`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Theorem 3.1.6 and §3.9.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  Chapter 7.
-/

public section

noncomputable section

open MeasureTheory Matrix Set

namespace TauCeti

/-- The **matrix sine kernel of the orthogonal ensembles**, the bulk scaling limit of the matrix
kernel of the Gaussian orthogonal ensemble:
`K(x, y) = !![-S'(t), S(t); -S(t), ∫₀ᵗ S(u) du - sign(t) / 2]` with `S(t) = sinc (π t)` and
`t = x - y`. -/
def goeSineKernel (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-deriv (fun t ↦ Real.sinc (Real.pi * t)) (x - y), sineKernel x y;
    -sineKernel x y,
      (∫ t in (0)..(x - y), Real.sinc (Real.pi * t)) - (SignType.sign (x - y) : ℝ) / 2]

/-- The defining formula of `TauCeti.goeSineKernel`. -/
theorem goeSineKernel_def (x y : ℝ) : goeSineKernel x y =
    !![-deriv (fun t ↦ Real.sinc (Real.pi * t)) (x - y), sineKernel x y;
      -sineKernel x y,
        (∫ t in (0)..(x - y), Real.sinc (Real.pi * t)) - (SignType.sign (x - y) : ℝ) / 2] :=
  (rfl)

/-- The upper left entry of the matrix sine kernel is `-S'(x - y)`. -/
theorem goeSineKernel_apply_zero_zero (x y : ℝ) :
    goeSineKernel x y 0 0 = -deriv (fun t ↦ Real.sinc (Real.pi * t)) (x - y) := (rfl)

/-- The upper right entry of the matrix sine kernel is the sine kernel. -/
theorem goeSineKernel_apply_zero_one (x y : ℝ) : goeSineKernel x y 0 1 = sineKernel x y := (rfl)

/-- The lower left entry of the matrix sine kernel is the negative of the sine kernel. -/
theorem goeSineKernel_apply_one_zero (x y : ℝ) : goeSineKernel x y 1 0 = -sineKernel x y := (rfl)

/-- The lower right entry of the matrix sine kernel is `∫₀ᵗ S(u) du - sign(t) / 2`, `t = x - y`. -/
theorem goeSineKernel_apply_one_one (x y : ℝ) : goeSineKernel x y 1 1 =
    (∫ t in (0)..(x - y), Real.sinc (Real.pi * t)) - (SignType.sign (x - y) : ℝ) / 2 := (rfl)

/-- The matrix sine kernel is translation invariant. -/
@[simp]
theorem goeSineKernel_add_right (x y a : ℝ) :
    goeSineKernel (x + a) (y + a) = goeSineKernel x y := by
  simp only [goeSineKernel_def, sineKernel_def, add_sub_add_right_eq_sub]

/-- The derivative of `t ↦ sinc (π t)` is odd. -/
private theorem deriv_sinc_pi_mul_neg (t : ℝ) : deriv (fun t ↦ Real.sinc (Real.pi * t)) (-t) =
    -deriv (fun t ↦ Real.sinc (Real.pi * t)) t := by
  have h := deriv_comp_neg (fun t ↦ Real.sinc (Real.pi * t)) t
  simp only [mul_neg, Real.sinc_neg] at h
  linarith

/-- The matrix sine kernel is skew: `K(y, x)ᵀ = -K(x, y)`. -/
theorem goeSineKernel_transpose (x y : ℝ) : (goeSineKernel y x)ᵀ = -goeSineKernel x y := by
  have hS : (∫ t in (0)..(y - x), Real.sinc (Real.pi * t)) =
      -∫ t in (0)..(x - y), Real.sinc (Real.pi * t) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := x - y)
      fun t ↦ Real.sinc (Real.pi * t)
    simp only [mul_neg, Real.sinc_neg, neg_zero, neg_sub] at h
    rw [intervalIntegral.integral_symm, h]
  ext σ τ
  fin_cases σ <;> fin_cases τ
  · simp [goeSineKernel_apply_zero_zero, ← deriv_sinc_pi_mul_neg]
  · simp [goeSineKernel_apply_zero_one, goeSineKernel_apply_one_zero, sineKernel_comm x y]
  · simp [goeSineKernel_apply_zero_one, goeSineKernel_apply_one_zero, sineKernel_comm x y]
  · simp only [Fin.mk_one, transpose_apply, Matrix.neg_apply, goeSineKernel_apply_one_one, hS,
      sign_sub_div_two_swap x y, neg_sub_neg, neg_sub]

/-- The derivative of `t ↦ sinc (π t)` is continuous. -/
private theorem continuous_deriv_sinc_pi_mul :
    Continuous (deriv fun t ↦ Real.sinc (Real.pi * t)) :=
  (by fun_prop : ContDiff ℝ 1 fun t ↦ Real.sinc (Real.pi * t)).continuous_deriv le_rfl

/-- The primitive `t ↦ ∫₀ᵗ sinc (π u) du` is continuous. -/
private theorem continuous_integral_sinc_pi_mul :
    Continuous fun t ↦ ∫ u in (0)..t, Real.sinc (Real.pi * u) :=
  intervalIntegral.continuous_primitive (fun a b ↦
    (Real.continuous_sinc.comp (continuous_const_mul Real.pi)).intervalIntegrable a b) 0

/-- The entries of the matrix sine kernel are measurable. -/
theorem measurable_goeSineKernel (σ τ : Fin 2) :
    Measurable fun p : ℝ × ℝ ↦ goeSineKernel p.1 p.2 σ τ := by
  have hd : Continuous fun p : ℝ × ℝ ↦ p.1 - p.2 := continuous_fst.sub continuous_snd
  fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one,
    goeSineKernel_apply_zero_zero, goeSineKernel_apply_zero_one, goeSineKernel_apply_one_zero,
    goeSineKernel_apply_one_one]
  · exact ((continuous_deriv_sinc_pi_mul.comp hd).neg).measurable
  · exact continuous_sineKernel.measurable
  · exact continuous_sineKernel.neg.measurable
  · exact (continuous_integral_sinc_pi_mul.comp hd).measurable.sub measurable_sign_sub_div_two

/-- The entries of the matrix sine kernel are bounded for bounded `x - y`. -/
theorem exists_forall_abs_goeSineKernel_le (R : ℝ) :
    ∃ C, ∀ x y, |x - y| ≤ R → ∀ σ τ, |goeSineKernel x y σ τ| ≤ C := by
  obtain ⟨C₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    continuous_deriv_sinc_pi_mul.continuousOn
  obtain ⟨C₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    continuous_integral_sinc_pi_mul.continuousOn
  refine ⟨max C₁ (max 1 (C₂ + 1 / 2)), fun x y hxy σ τ ↦ ?_⟩
  have hS := (abs_sineKernel_le_one x y).trans ((le_max_left 1 (C₂ + 1 / 2)).trans
    (le_max_right C₁ _))
  fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one,
    goeSineKernel_apply_zero_zero, goeSineKernel_apply_zero_one, goeSineKernel_apply_one_zero,
    goeSineKernel_apply_one_one]
  · exact (abs_neg _).trans_le ((h₁ _ (abs_le.1 hxy)).trans (le_max_left _ _))
  · exact hS
  · exact (abs_neg _).trans_le hS
  · exact (abs_sub _ _).trans ((add_le_add (h₂ _ (abs_le.1 hxy)) (abs_sign_div_two_le _)).trans
      ((le_max_right 1 _).trans (le_max_right C₁ _)))

/-- **The two-point correlation function of the matrix sine kernel**: with `t = x - y` and
`S(t) = sinc (π t)`, `pf [K(xᵢ, xⱼ)] = 1 - S(t)² + S'(t) (∫₀ᵗ S(u) du - sign(t) / 2)` at the two
points `x`, `y`. -/
theorem kernelPfaffian_goeSineKernel_two (x y : ℝ) : kernelPfaffian goeSineKernel ![x, y] =
    1 - sineKernel x y ^ 2 + deriv (fun t ↦ Real.sinc (Real.pi * t)) (x - y) *
      ((∫ t in (0)..(x - y), Real.sinc (Real.pi * t)) - (SignType.sign (x - y) : ℝ) / 2) := by
  rw [kernelPfaffian_fin_two]
  simp only [cons_val_zero, cons_val_one, goeSineKernel_apply_zero_zero,
    goeSineKernel_apply_zero_one, goeSineKernel_apply_one_zero, goeSineKernel_apply_one_one,
    sineKernel_self]
  ring

end TauCeti
