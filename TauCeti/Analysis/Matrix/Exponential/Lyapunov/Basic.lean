/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Analysis.Matrix.PositivelyStable
public import TauCeti.LinearAlgebra.Matrix.Lyapunov
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Exponential.Spectrum
import TauCeti.Analysis.Matrix.Exponential.Sylvester
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# The stable Lyapunov equation

A complex square matrix `A` is *stable* when every eigenvalue of `A` has negative real part. For
such `A` the Lyapunov operator `X ↦ A * X + X * Aᴴ` is bijective, each entry of
`t ↦ exp (t A) * C * exp (t Aᴴ)` is integrable on `(0, ∞)`, and the matrix
`Matrix.lyapunovIntegral A C` of the integrals of the entries is the unique solution of the
Lyapunov equation `A * X + X * Aᴴ + C = 0`. Since `exp (t Aᴴ)` is the conjugate transpose of
`exp (t A)`, the integrand is positive semidefinite (definite) when `C` is, and so is the
solution.

Without stability the statements fail: for `A = 0` the integrand is the constant `C`, which is
not integrable for `C ≠ 0`, and the equation `0 + C = 0` has no solution. The definition
`Matrix.lyapunovIntegral` makes no assumption on `A`; an entry whose integrand is not integrable
has the value `0`.

## Main definitions

* `Matrix.lyapunovIntegral A C`: the matrix of the integrals over `(0, ∞)` of the entries of
  `exp (t A) * C * exp (t Aᴴ)`.

## Main results

* `Matrix.bijective_sylvesterMap_neg_conjTranspose_of_re_neg`: the Lyapunov operator of a stable
  matrix is bijective.
* `Matrix.lyapunovIntegral_spec`: for stable `A` the entries of the integrand are integrable, and
  `lyapunovIntegral A C` is the unique solution of `A * X + X * Aᴴ + C = 0`.
* `Matrix.PosSemidef.lyapunovIntegral`, `Matrix.PosDef.lyapunovIntegral`:
  for stable `A`, a positive semidefinite (definite) `C`
  gives a positive semidefinite (definite) `lyapunovIntegral A C`.
* `TauCeti.Matrix.lyapunov_eq_neg_iff_eq_integral`: for a real Hurwitz matrix `A` and any real `Q`,
  the unique solution of `Aᵀ P + P A = -Q` is the entrywise integral of
  `exp (t Aᵀ) * Q * exp (t A)` over `t > 0`.
* `Matrix.IsHurwitz.posSemidef_of_lyapunov_eq_neg`: for a real Hurwitz matrix `A` and positive
  semidefinite `Q`, every solution of `Aᵀ P + P A = -Q` is positive semidefinite.
* `Matrix.IsHurwitz.posDef_of_lyapunov_eq_neg`: if moreover `Q` is positive definite, then so is
  every solution.

## References

* E. D. Sontag, *Mathematical Control Theory*, 2nd ed., Lemma 5.7.18, p. 230.
* P. Benner, S. Gugercin, K. Willcox, *A survey of projection-based model reduction methods for
  parametric dynamical systems*, SIAM Review 57 (2015), 483–531: (3.15), p. 501.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996: §15.2.1, p. 316.

The statements and the positivity argument are adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file
`NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean` (`lyapunov_integral_spec`,
`posDef_integral_Ioi`).
-/

public section

open MeasureTheory NormedSpace Set
open scoped Matrix ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Lyapunov operator `X ↦ A * X + X * Aᴴ` of a stable matrix `A`, one whose eigenvalues have
negative real part, is bijective. -/
theorem bijective_sylvesterMap_neg_conjTranspose_of_re_neg {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) : Function.Bijective (sylvesterMap A (-Aᴴ)) := by
  refine (bijective_sylvesterMap_neg_conjTranspose_iff A).mpr fun μ hμ ν hν h ↦ ?_
  have hre : (μ + star ν).re < 0 := by
    rw [Complex.add_re, Complex.star_def, Complex.conj_re]
    exact add_neg (hA μ hμ) (hA ν hν)
  rw [h, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- The **Lyapunov integral** `∫₀^∞ exp (t A) * C * exp (t Aᴴ) dt`, the matrix of the integrals of
the entries. An entry whose integrand is not integrable on `(0, ∞)` is `0`. -/
noncomputable def lyapunovIntegral (A C : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ ∫ t in Ioi (0 : ℝ), (exp ((t : ℂ) • A) * C * exp ((t : ℂ) • Aᴴ)) i j

/-- The Lyapunov integral is the matrix of the integrals over `(0, ∞)` of the entries of
`exp (t A) * C * exp (t Aᴴ)`. -/
theorem lyapunovIntegral_def (A C : Matrix n n ℂ) :
    lyapunovIntegral A C = Matrix.of fun i j ↦
      ∫ t in Ioi (0 : ℝ), (exp ((t : ℂ) • A) * C * exp ((t : ℂ) • Aᴴ)) i j :=
  (rfl)

/-- The entries of the Lyapunov integral. -/
theorem lyapunovIntegral_apply (A C : Matrix n n ℂ) (i j : n) :
    lyapunovIntegral A C i j =
      ∫ t in Ioi (0 : ℝ), (exp ((t : ℂ) • A) * C * exp ((t : ℂ) • Aᴴ)) i j := by
  rw [lyapunovIntegral_def, of_apply]

/-- The entries of the Lyapunov integral with right side `0` vanish. -/
@[simp]
theorem lyapunovIntegral_zero_right (A : Matrix n n ℂ) : lyapunovIntegral A 0 = 0 := by
  ext i j
  simp only [lyapunovIntegral_apply, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply,
    integral_zero]

/-- For real `t`, the integrand `exp (t A) * C * exp (t Aᴴ)` of the Lyapunov integral is the
congruence `exp (t A) * C * (exp (t A))ᴴ` of `C`. -/
theorem exp_smul_mul_mul_exp_smul_conjTranspose (A C : Matrix n n ℂ) (t : ℝ) :
    exp ((t : ℂ) • A) * C * exp ((t : ℂ) • Aᴴ) =
      exp ((t : ℂ) • A) * C * (exp ((t : ℂ) • A))ᴴ := by
  rw [← exp_conjTranspose, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

/-- **The stable Lyapunov equation.** If every eigenvalue of `A` has negative real part, then
each entry of `exp (t A) * C * exp (t Aᴴ)` is integrable on `(0, ∞)`, and the Lyapunov integral is
the unique solution `X` of `A * X + X * Aᴴ + C = 0`. -/
theorem lyapunovIntegral_spec {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0)
    (C : Matrix n n ℂ) :
    (∀ i j, IntegrableOn (fun t : ℝ ↦
      (exp ((t : ℂ) • A) * C * exp ((t : ℂ) • Aᴴ)) i j) (Ioi 0)) ∧
    A * lyapunovIntegral A C + lyapunovIntegral A C * Aᴴ + C = 0 ∧
    ∀ Y, A * Y + Y * Aᴴ + C = 0 → Y = lyapunovIntegral A C := by
  have hnegA : ∀ μ ∈ spectrum ℂ (-A), 0 < μ.re := by
    intro μ hμ
    rw [← spectrum.neg_eq, Set.mem_neg] at hμ
    simpa only [Complex.neg_re, neg_neg_iff_pos] using hA _ hμ
  have hAH : ∀ μ ∈ spectrum ℂ Aᴴ, μ.re < 0 := by
    intro μ hμ
    simp only [← star_eq_conjTranspose, spectrum.map_star, Set.mem_star] at hμ
    simpa only [Complex.star_def, Complex.conj_re] using hA _ hμ
  obtain ⟨hint, hsyl⟩ := sylvesterMap_integral (-A) Aᴴ C hnegA hAH
  simp only [neg_smul_neg] at hint hsyl
  rw [← lyapunovIntegral_def, sylvesterMap_apply, neg_mul] at hsyl
  have hX : A * lyapunovIntegral A C + lyapunovIntegral A C * Aᴴ + C = 0 := by
    calc
      _ = -(-(A * lyapunovIntegral A C) - lyapunovIntegral A C * Aᴴ - C) := by abel
      _ = 0 := by rw [sub_eq_zero.mpr hsyl, neg_zero]
  refine ⟨hint, hX, fun Y hY ↦ ?_⟩
  apply (bijective_sylvesterMap_neg_conjTranspose_of_re_neg hA).injective
  rw [sylvesterMap_neg_conjTranspose_apply, sylvesterMap_neg_conjTranspose_apply]
  exact add_right_cancel (hY.trans hX.symm)

/-- For stable `A`, the Lyapunov integral is additive in its right-hand matrix. -/
theorem lyapunovIntegral_add_right {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (C D : Matrix n n ℂ) :
    lyapunovIntegral A (C + D) = lyapunovIntegral A C + lyapunovIntegral A D := by
  ext i j
  simp only [lyapunovIntegral_apply, mul_add, add_mul]
  exact integral_add ((lyapunovIntegral_spec hA C).1 i j)
    ((lyapunovIntegral_spec hA D).1 i j)

/-- The Lyapunov integral commutes with complex scaling of its right-hand matrix, even
without stability. -/
@[simp]
theorem lyapunovIntegral_smul_right (A C : Matrix n n ℂ) (c : ℂ) :
    lyapunovIntegral A (c • C) = c • lyapunovIntegral A C := by
  ext i j
  simp only [Matrix.smul_apply, lyapunovIntegral_apply, Matrix.mul_smul, Matrix.smul_mul,
    integral_smul]

/-- For stable `A` and positive semidefinite `C`, the Lyapunov integral is positive
semidefinite. -/
theorem PosSemidef.lyapunovIntegral {A C : Matrix n n ℂ} (hC : C.PosSemidef)
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) : (lyapunovIntegral A C).PosSemidef := by
  rw [lyapunovIntegral_def]
  refine TauCeti.posSemidef_integral (ae_of_all _ fun t ↦ ?_) (lyapunovIntegral_spec hA C).1
  rw [exp_smul_mul_mul_exp_smul_conjTranspose]
  exact hC.mul_mul_conjTranspose_same _

/-- For stable `A` and positive definite `C`, the Lyapunov integral is positive definite. -/
theorem PosDef.lyapunovIntegral {A C : Matrix n n ℂ} (hC : C.PosDef)
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) : (lyapunovIntegral A C).PosDef := by
  have hpos (t : ℝ) : (exp ((t : ℂ) • A) * C * exp ((t : ℂ) • Aᴴ)).PosDef := by
    rw [exp_smul_mul_mul_exp_smul_conjTranspose]
    exact hC.mul_mul_conjTranspose_same
      (vecMul_injective_iff_isUnit.mpr (isUnit_exp ((t : ℂ) • A)))
  have hset : {t : ℝ | (exp ((t : ℂ) • A) * C * exp ((t : ℂ) • Aᴴ)).PosDef} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hpos
  have hne : (volume.restrict (Ioi (0 : ℝ)))
      {t : ℝ | (exp ((t : ℂ) • A) * C * exp ((t : ℂ) • Aᴴ)).PosDef} ≠ 0 := by
    rw [hset, Measure.restrict_apply_univ, Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  rw [lyapunovIntegral_def]
  exact TauCeti.posDef_integral (ae_of_all _ fun t ↦ (hpos t).posSemidef)
    (lyapunovIntegral_spec hA C).1 hne

/-- Complexifying the entrywise real Lyapunov integral gives the complex Lyapunov
integral for the transpose. This identity does not require stability. -/
theorem lyapunovIntegral_map_ofReal_transpose (A Q : Matrix n n ℝ) :
    lyapunovIntegral (Aᵀ.map ((↑) : ℝ → ℂ)) (Q.map ((↑) : ℝ → ℂ)) =
      (Matrix.of fun i j =>
        ∫ t in Ioi (0 : ℝ), (exp (t • Aᵀ) * Q * exp (t • A)) i j).map ((↑) : ℝ → ℂ) := by
  have he (M : Matrix n n ℝ) (t : ℝ) :
      exp ((t : ℂ) • M.map ((↑) : ℝ → ℂ)) = (exp (t • M)).map ((↑) : ℝ → ℂ) := by
    rw [← Matrix.map_smul' ((↑) : ℝ → ℂ) t M Complex.ofReal_mul, Matrix.exp_map_ofReal]
  ext i j : 1
  rw [lyapunovIntegral_apply, map_apply, of_apply, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  simp only [conjTranspose_map_ofReal_transpose, he, ← map_ofReal_mul, map_apply]

/-- For a stable real matrix the Lyapunov equation has a unique solution, given by
integration. The forcing matrix `Q` need not be symmetric. -/
theorem _root_.TauCeti.Matrix.lyapunov_eq_neg_iff_eq_integral {A : Matrix n n ℝ} (hA : A.IsHurwitz)
    (P Q : Matrix n n ℝ) :
    Aᵀ * P + P * A = -Q ↔
      P = Matrix.of fun i j =>
        ∫ t in Ioi (0 : ℝ), (exp (t • Aᵀ) * Q * exp (t • A)) i j := by
  have h := (lyapunovIntegral_spec hA.re_neg_transpose_map_ofReal (Q.map ((↑) : ℝ → ℂ))).2
  simp only [conjTranspose_map_ofReal_transpose] at h
  rw [← TauCeti.Matrix.map_ofReal_lyapunov_iff, conjTranspose_map_ofReal, ← transpose_map]
  constructor
  · intro he
    apply map_injective Complex.ofReal_injective
    exact (h.2 _ he).trans (lyapunovIntegral_map_ofReal_transpose A Q)
  · rintro rfl
    rw [← lyapunovIntegral_map_ofReal_transpose]
    exact h.1

/-- For a stable real matrix `A` and a positive semidefinite forcing `Q`, every solution `P` of
the Lyapunov equation `Aᵀ P + P A = -Q` is positive semidefinite; in particular it is
symmetric, although that is not assumed. -/
theorem IsHurwitz.posSemidef_of_lyapunov_eq_neg {A P Q : Matrix n n ℝ} (hA : A.IsHurwitz)
    (hQ : Q.PosSemidef) (h : Aᵀ * P + P * A = -Q) : P.PosSemidef := by
  have hc : (P.map ((↑) : ℝ → ℂ)).PosSemidef := by
    rw [(TauCeti.Matrix.lyapunov_eq_neg_iff_eq_integral hA P Q).mp h,
      ← lyapunovIntegral_map_ofReal_transpose]
    exact hQ.map_ofReal.lyapunovIntegral hA.re_neg_transpose_map_ofReal
  simpa [Matrix.map_map, Function.comp_def] using hc.map_re

/-- For a stable real matrix `A` and a positive definite forcing `Q`, every solution `P` of the
Lyapunov equation `Aᵀ P + P A = -Q` is positive definite; in particular it is symmetric, although
that is not assumed. -/
theorem IsHurwitz.posDef_of_lyapunov_eq_neg {A P Q : Matrix n n ℝ} (hA : A.IsHurwitz)
    (hQ : Q.PosDef) (h : Aᵀ * P + P * A = -Q) : P.PosDef := by
  rw [← TauCeti.Matrix.posDef_map_ofReal_iff,
    (TauCeti.Matrix.lyapunov_eq_neg_iff_eq_integral hA P Q).mp h,
    ← lyapunovIntegral_map_ofReal_transpose]
  exact hQ.map_ofReal.lyapunovIntegral hA.re_neg_transpose_map_ofReal

end Matrix
