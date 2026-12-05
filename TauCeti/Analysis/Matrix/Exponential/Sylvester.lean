/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Matrix.Exponential.EuclideanCLM
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# The half-line solution of the Sylvester equation

If every eigenvalue of the complex square matrix `A` has positive real part and every eigenvalue
of `B` has negative real part, the matrix function `t ↦ exp (-t A) * C * exp (t B)` decays
exponentially on `[0, ∞)`, and its entrywise integral over `(0, ∞)` solves the Sylvester equation
`A X - X B = C`.

## Main results

* `Matrix.exists_norm_exp_smul_le_of_re_neg`: if every eigenvalue of `A` has negative real part,
  then `‖exp (t A)‖ ≤ K * exp (-α t)` for `t ≥ 0`, with `K, α > 0`, in the `ℓ²` operator norm.
* `Matrix.sylvesterMap_integral`: the entries of `exp (-t A) * C * exp (t B)` are integrable on
  `(0, ∞)`, and the matrix of their integrals solves `A X - X B = C`.

## References

* N. J. Higham, *Functions of Matrices*, SIAM, 2008: Lemma 15.1 and Remark 15.2 (c), p. 370,
  for `A X + X B = C` (here with `B` replaced by `-B`).

The decay bound and the route of the integral formula are adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file
`NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean`
(`exists_norm_exp_smul_le_of_spectrum_re_neg`, `integrableOn_exp_mul_exp_and_tendsto_zero`,
`sylvester_integral_spec`).
-/

public section

open MeasureTheory NormedSpace Filter Set Topology
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Exponential decay of a stable matrix exponential.** If every eigenvalue of the complex
square matrix `A` has negative real part, then `‖exp (t A)‖ ≤ K * exp (-α t)` for all `t ≥ 0`,
with constants `K, α > 0`, for the `ℓ²` operator norm. -/
theorem exists_norm_exp_smul_le_of_re_neg (A : Matrix n n ℂ)
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • A)‖ ≤ K * Real.exp (-α * t) := by
  -- Transfer Cayley–Hamilton to the Euclidean operator of `A`.
  have hzero := Polynomial.aeval_algHom_apply
    (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.toAlgHom A A.charpoly
  rw [aeval_self_charpoly, map_zero] at hzero
  obtain ⟨K, α, hK, hα, h⟩ := ContinuousLinearMap.exists_norm_exp_smul_le_of_aeval_eq_zero' _
    hzero fun z hz ↦ hA z (mem_spectrum_of_isRoot_charpoly hz)
  refine ⟨K, α, hK, hα, fun t ht ↦ ?_⟩
  rw [← l2_opNorm_toEuclideanCLM, toEuclideanCLM_exp, map_smul]
  exact h t ht

/-- The entries of `t ↦ exp (-t A) * C * exp (t B)` are differentiable, with derivative the
entries of `E t * B - A * E t` for `E t = exp (-t A) * C * exp (t B)`. -/
private theorem hasDerivAt_exp_mul_mul_exp_apply (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (C : Matrix m n ℂ) (t : ℝ) (i : m) (j : n) :
    HasDerivAt (fun s : ℝ ↦ (exp (-(s : ℂ) • A) * C * exp ((s : ℂ) • B)) i j)
      ((exp (-(t : ℂ) • A) * C * exp ((t : ℂ) • B) * B -
        A * (exp (-(t : ℂ) • A) * C * exp ((t : ℂ) • B))) i j) t := by
  -- The two exponentials, with `(s : ℂ) • M = s • M` for real `s`.
  have hP : HasDerivAt (fun s : ℝ ↦ exp (-(s : ℂ) • A)) (-A * exp (-(t : ℂ) • A)) t := by
    convert hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) t using 1
    · funext s; rw [neg_smul, Complex.coe_smul, smul_neg]
    · rw [neg_smul, Complex.coe_smul, smul_neg]
  have hQ : HasDerivAt (fun s : ℝ ↦ exp ((s : ℂ) • B)) (exp ((t : ℂ) • B) * B) t := by
    convert hasDerivAt_exp_smul_const (𝕂 := ℝ) B t using 1
  -- Entries of matrices are continuous linear functionals.
  have hPe (k : m) : HasDerivAt (fun s : ℝ ↦ exp (-(s : ℂ) • A) i k)
      ((-A * exp (-(t : ℂ) • A)) i k) t :=
    (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℂ i k)).hasFDerivAt.comp_hasDerivAt t hP
  have hQe (l : n) : HasDerivAt (fun s : ℝ ↦ exp ((s : ℂ) • B) l j)
      ((exp ((t : ℂ) • B) * B) l j) t :=
    (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℂ l j)).hasFDerivAt.comp_hasDerivAt t hQ
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
    (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hPe k).mul_const (C k l)).mul (hQe l)
  convert h using 1
  · funext s
    simp only [Pi.mul_apply]
    exact Matrix.mul_apply.trans (Finset.sum_congr rfl fun l _ ↦ congrArg (· * _) Matrix.mul_apply)
  · set P := exp (-(t : ℂ) • A)
    set Q := exp ((t : ℂ) • B)
    have : P * C * Q * B - A * (P * C * Q) = -A * P * C * Q + P * C * (Q * B) := by
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
      abel
    set P' := -A * P
    set Q' := Q * B
    rw [this]
    simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]

/-- The entries of `exp (-t A) * C * exp (t B)` decay exponentially on `[0, ∞)` when the
eigenvalues of `A` have positive and those of `B` negative real part. -/
private theorem exists_norm_exp_mul_mul_exp_apply_le {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (C : Matrix m n ℂ) (hA : ∀ μ ∈ spectrum ℂ A, 0 < μ.re) (hB : ∀ μ ∈ spectrum ℂ B, μ.re < 0) :
    ∃ D γ : ℝ, 0 < γ ∧ ∀ (i : m) (j : n) {t : ℝ}, 0 ≤ t →
      ‖(exp (-(t : ℂ) • A) * C * exp ((t : ℂ) • B)) i j‖ ≤ D * Real.exp (-γ * t) := by
  obtain ⟨K, α, hK, hα, hKA⟩ := exists_norm_exp_smul_le_of_re_neg (-A) fun μ hμ ↦ by
    rw [← spectrum.neg_eq, Set.mem_neg] at hμ
    simpa using hA _ hμ
  obtain ⟨L, β, -, hβ, hLB⟩ := exists_norm_exp_smul_le_of_re_neg B hB
  refine ⟨K * ‖C‖ * L, α + β, by linarith, fun i j t ht ↦ ?_⟩
  refine (norm_apply_le_l2_opNorm _ i j).trans ?_
  refine (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
    (norm_nonneg _)).trans ?_)
  have h1 := hKA t ht
  rw [smul_neg, ← neg_smul] at h1
  calc _ ≤ K * Real.exp (-α * t) * ‖C‖ * (L * Real.exp (-β * t)) := by
        gcongr; exact hLB t ht
    _ = _ := by rw [neg_add, add_mul, Real.exp_add]; ring

/-- **The half-line solution of the Sylvester equation.** If every eigenvalue of `A` has positive
real part and every eigenvalue of `B` has negative real part, then each entry of
`exp (-t A) * C * exp (t B)` is integrable on `(0, ∞)`, and the matrix `X` of the integrals of the
entries solves the Sylvester equation `A X - X B = C`. -/
theorem sylvesterMap_integral (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix m n ℂ)
    (hA : ∀ μ ∈ spectrum ℂ A, 0 < μ.re) (hB : ∀ μ ∈ spectrum ℂ B, μ.re < 0) :
    (∀ i j, IntegrableOn (fun t : ℝ ↦
      (exp (-(t : ℂ) • A) * C * exp ((t : ℂ) • B)) i j) (Ioi 0)) ∧
    sylvesterMap A B (Matrix.of fun i j ↦ ∫ t in Ioi (0 : ℝ),
      (exp (-(t : ℂ) • A) * C * exp ((t : ℂ) • B)) i j) = C := by
  set E : ℝ → Matrix m n ℂ := fun t ↦ exp (-(t : ℂ) • A) * C * exp ((t : ℂ) • B) with hE
  obtain ⟨D, γ, hγ, hbound⟩ := exists_norm_exp_mul_mul_exp_apply_le C hA hB
  have hderiv (i : m) (j : n) (t : ℝ) := hasDerivAt_exp_mul_mul_exp_apply A B C t i j
  have hint (i : m) (j : n) : IntegrableOn (fun t ↦ E t i j) (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 hγ).const_mul D).mono'
      (continuous_iff_continuousAt.2 fun t ↦ (hderiv i j t).continuousAt).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hbound i j (le_of_lt ht))
  refine ⟨hint, ?_⟩
  -- The entries of `A * E t` and `E t * B` are integrable, with the expected integrals.
  have hAf (i : m) (j : n) : (fun t ↦ (A * E t) i j) = fun t ↦ ∑ k, A i k * E t k j :=
    funext fun t ↦ Matrix.mul_apply
  have hBf (i : m) (j : n) : (fun t ↦ (E t * B) i j) = fun t ↦ ∑ l, E t i l * B l j :=
    funext fun t ↦ Matrix.mul_apply
  have hAi (i : m) (j : n) : IntegrableOn (fun t ↦ (A * E t) i j) (Ioi 0) := by
    rw [hAf]; exact integrable_finsetSum _ fun k _ ↦ (hint k j).const_mul _
  have hBi (i : m) (j : n) : IntegrableOn (fun t ↦ (E t * B) i j) (Ioi 0) := by
    rw [hBf]; exact integrable_finsetSum _ fun l _ ↦ (hint i l).mul_const _
  have hlim (i : m) (j : n) : Tendsto (fun t ↦ E t i j) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht ↦ hbound i j ht) ?_
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.2 hγ))).const_mul D)
  ext i j
  -- The fundamental theorem of calculus for the entry `(i, j)`.
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv i j t)
    ((hBi i j).sub (hAi i j)) (hlim i j)
  simp only [Matrix.sub_apply] at hftc
  rw [integral_sub (hBi i j) (hAi i j), hBf, hAf, integral_finsetSum _ fun l _ ↦
    (hint i l).mul_const _, integral_finsetSum _ fun k _ ↦ (hint k j).const_mul _] at hftc
  simp only [integral_mul_const, integral_const_mul] at hftc
  rw [sylvesterMap_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [of_apply]
  simp only [hE] at hftc
  have h0 : (exp (-((0 : ℝ) : ℂ) • A) * C * exp (((0 : ℝ) : ℂ) • B)) i j = C i j := by simp
  linear_combination -hftc + h0

end Matrix
