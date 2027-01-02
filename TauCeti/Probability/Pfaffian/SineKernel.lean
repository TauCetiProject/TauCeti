/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Kernel
public import TauCeti.Probability.Determinantal.SineKernel.Basic
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Integral.MeanPrimitive
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The matrix sine kernel of the orthogonal ensembles

Let `S(t) = sin (π t) / (π t)`, `S(0) = 1`, so that `S(x - y)` is the sine kernel
(`TauCeti.sineKernel`). The local eigenvalue statistics of the Gaussian orthogonal ensembles of even
size in the bulk are described by the `2 × 2` matrix kernel

`K(x, y) = !![-S'(t), S(t); -S(t), ∫₀ᵗ S(u) du - sign(t) / 2]`, `t = x - y`,

(`TauCeti.goeSineKernel`): along even sizes, the limiting correlation functions are the Pfaffians
`pf [K(xᵢ, xⱼ)]`, and the limiting gap probability of a bounded measurable set is the Fredholm
Pfaffian of `K` on this set. This file defines the kernel and proves its elementary properties. The
convergence of the kernels of the Gaussian orthogonal ensembles of even size to it is in
`TauCeti.Probability.RandomMatrices.GaussianEnsemble.Orthogonal.BulkLimit`.

## Main definitions

* `TauCeti.goeSineKernel`: the matrix sine kernel of the orthogonal ensembles.

## Main results

* `TauCeti.goeSineKernel_self`: the diagonal value `K(x, x) = !![0, 1; -1, 0]`.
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
kernels of the Gaussian orthogonal ensembles of even size:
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
@[simp]
theorem goeSineKernel_apply_zero_one (x y : ℝ) : goeSineKernel x y 0 1 = sineKernel x y := (rfl)

/-- The lower left entry of the matrix sine kernel is the negative of the sine kernel. -/
@[simp]
theorem goeSineKernel_apply_one_zero (x y : ℝ) : goeSineKernel x y 1 0 = -sineKernel x y := (rfl)

/-- The lower right entry of the matrix sine kernel is `∫₀ᵗ S(u) du - sign(t) / 2`, `t = x - y`. -/
theorem goeSineKernel_apply_one_one (x y : ℝ) : goeSineKernel x y 1 1 =
    (∫ t in (0)..(x - y), Real.sinc (Real.pi * t)) - (SignType.sign (x - y) : ℝ) / 2 := (rfl)

/-- On the diagonal the matrix sine kernel is the standard skew matrix; its upper right entry `1`
is the density of the points. -/
@[simp]
theorem goeSineKernel_self (x : ℝ) : goeSineKernel x x = !![0, 1; -1, 0] := by
  have h : Function.Even fun t ↦ Real.sinc (Real.pi * t) := fun t ↦ by
    simp only [mul_neg, Real.sinc_neg]
  simp [goeSineKernel_def, h.deriv_zero]

/-- The matrix sine kernel is translation invariant. -/
@[simp]
theorem goeSineKernel_add_right (x y a : ℝ) :
    goeSineKernel (x + a) (y + a) = goeSineKernel x y := by
  simp only [goeSineKernel_def, sineKernel_def, add_sub_add_right_eq_sub]

/-- The matrix sine kernel is skew: `K(y, x)ᵀ = -K(x, y)`. -/
theorem goeSineKernel_transpose (x y : ℝ) : (goeSineKernel y x)ᵀ = -goeSineKernel x y := by
  have he : Function.Even fun t ↦ Real.sinc (Real.pi * t) := fun t ↦ by
    simp only [mul_neg, Real.sinc_neg]
  have hS : (∫ t in (0)..(y - x), Real.sinc (Real.pi * t)) =
      -∫ t in (0)..(x - y), Real.sinc (Real.pi * t) := by
    simpa only [neg_sub] using intervalIntegral.integral_zero_neg_of_even
      (g := fun t ↦ Real.sinc (Real.pi * t)) (.of_forall he) (x - y)
  ext σ τ
  fin_cases σ <;> fin_cases τ
  · have h := deriv_neg_eq_neg_of_eventually_even (f := fun t ↦ Real.sinc (Real.pi * t))
      (x := x - y) (.of_forall he)
    simp [goeSineKernel_apply_zero_zero, ← h]
  · simp [sineKernel_comm x y]
  · simp [sineKernel_comm x y]
  · simp only [Fin.mk_one, transpose_apply, Matrix.neg_apply, goeSineKernel_apply_one_one, hS,
      sign_sub_div_two_swap x y, neg_sub_neg, neg_sub]

/-- The entries of the matrix sine kernel are measurable. -/
theorem measurable_goeSineKernel (σ τ : Fin 2) :
    Measurable fun p : ℝ × ℝ ↦ goeSineKernel p.1 p.2 σ τ := by
  have hd : Continuous fun p : ℝ × ℝ ↦ p.1 - p.2 := continuous_fst.sub continuous_snd
  fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one,
    goeSineKernel_apply_zero_zero, goeSineKernel_apply_zero_one, goeSineKernel_apply_one_zero,
    goeSineKernel_apply_one_one]
  · exact (((Real.continuous_deriv_sinc_const_mul Real.pi).comp hd).neg).measurable
  · exact continuous_sineKernel.measurable
  · exact continuous_sineKernel.neg.measurable
  · exact ((Real.continuous_integral_sinc_const_mul Real.pi 0).comp hd).measurable.sub
      measurable_sign_sub_div_two

/-- The entries of the matrix sine kernel are bounded for bounded `x - y`. -/
theorem exists_forall_abs_goeSineKernel_le (R : ℝ) :
    ∃ C, ∀ x y, |x - y| ≤ R → ∀ σ τ, |goeSineKernel x y σ τ| ≤ C := by
  obtain ⟨C₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    (Real.continuous_deriv_sinc_const_mul Real.pi).continuousOn
  obtain ⟨C₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    (Real.continuous_integral_sinc_const_mul Real.pi 0).continuousOn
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
