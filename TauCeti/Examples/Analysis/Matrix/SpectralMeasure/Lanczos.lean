/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.ConjugateGradient
public import TauCeti.Analysis.Matrix.SpectralMeasure.Lanczos.Ritz
public import TauCeti.Examples.Analysis.Matrix.SpectralMeasure.JFraction
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.SpectralMeasure.Lanczos.Quadrature
import TauCeti.Analysis.Matrix.SpectralMeasure.Vector.Diagonal

/-!
# Checks for the Lanczos matrices and Ritz values

For `A = diag(1, 2, 4)` and `b = (1, 1, 1)` the scalar spectral measure `μ` of `A` at `b` is
`δ₁ + δ₂ + δ₄`, with moments `3, 7, 21, 73, 273, …`, and the Krylov spaces of `b` grow for three
steps. After two steps the Gauss rule of Lanczos is not yet exact, and after three steps it is `μ`:

* The Lanczos matrix `T₃` is tridiagonal with diagonal `7/3, 59/21, 13/7` and off-diagonal entries
  `√(14/9)`, `√(27/49)`; `T₂` is its leading block.
* The monic orthogonal polynomials are `X² - (36/7) X + 5` and `(X - 1)(X - 2)(X - 4)`. The Ritz
  values after two steps are `(18 ± √79)/7`; after three steps they are the eigenvalues `1, 2, 4`
  of `A`.
* The two-point Gauss rule has the weights `3/2 ± 5/(2 √79)`. It is exact for the moments of degree
  at most `3`, and gives `1893/7` instead of `273` in degree `4`, both from the nodes and weights
  and from the entry `3 (T₂⁴)₀₀`.
* The unit Ritz vectors after two steps have the squared residuals `27/98 ± 45 √79/7742`, and the
  Kato–Temple bound on `(5/2, 5)` encloses the eigenvalue `4`.
* Conjugate gradients for `A x = b` from `x₀ = 0` reach the solution at the third step.

The characteristic polynomial of a Lanczos matrix is the monic orthogonal polynomial only up to the
grade of `b`: for `A = (3)` and `b = (2)`, of grade `1`, that of `T₂ = diag(3, 0)` is `X² - 3 X`,
while the monic orthogonal polynomial of degree `2` is `X² - 9`.
-/

public section

open Matrix MeasureTheory Polynomial TauCeti.OrthogonalPolynomials

namespace TauCeti.Examples.SpectralGaussQuadrature

/-! ### The matrix `diag(1, 2, 4)` and the vector `(1, 1, 1)` -/

private theorem le_ncard {k : ℕ} (hk : k ≤ 3) :
    k ≤ ((isHermitian_diagonal ![(1 : ℝ), 2, 4]).vectorSpectralMeasure
      ![1, 1, 1]).support.ncard := by
  rwa [← specMeasure_def, ncard_support_specMeasure]

private theorem le_encard {k : ℕ} (hk : k ≤ 3) : (k : ℕ∞) ≤ specMeasure.support.encard :=
  (Nat.cast_le.2 (hk.trans_eq ncard_support_specMeasure.symm)).trans (Set.ncard_le_encard _)

/-- The Lanczos matrix of size `2`. -/
theorem lanczosMatrix_two : lanczosMatrix (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 2 =
    !![7 / 3, √(14 / 9); √(14 / 9), 59 / 21] := by
  rw [(isHermitian_diagonal _).lanczosMatrix_eq_map_orthonormalJacobiMatrix, ← specMeasure_def,
    orthonormalJacobiMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiMatrix_apply, alpha_zero, alpha_one, beta_one, -beta_succ]

/-- The Lanczos matrix of size `3`. -/
theorem lanczosMatrix_three : lanczosMatrix (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 3 =
    !![7 / 3, √(14 / 9), 0; √(14 / 9), 59 / 21, √(27 / 49); 0, √(27 / 49), 13 / 7] := by
  rw [(isHermitian_diagonal _).lanczosMatrix_eq_map_orthonormalJacobiMatrix, ← specMeasure_def,
    orthonormalJacobiMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiMatrix_apply, alpha_zero, alpha_one, alpha_two, beta_one, beta_two,
      -beta_succ]

/-- The monic orthogonal polynomial of degree `2` is `X² - (36/7) X + 5`. -/
theorem monic_two_eq_quadratic : monic specMeasure 2 = X ^ 2 - C (36 / 7) * X + C 5 := by
  rw [monic_two_eq]
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- The monic orthogonal polynomial of degree `3` vanishes at the eigenvalues `1, 2, 4`. -/
theorem monic_three_eq : monic specMeasure 3 = (X - C 1) * (X - C 2) * (X - C 4) := by
  rw [monic_eq_monicThreeTerm_of_le_encard integrable_pow (le_encard le_rfl)]
  refine Polynomial.funext fun x ↦ ?_
  simp only [monicThreeTerm_add_two, monicThreeTerm_one, monicThreeTerm_zero, zero_add,
    Nat.reduceAdd, alpha_zero, alpha_one, alpha_two, beta_one, beta_two, eval_sub, eval_mul,
    eval_X, eval_C, eval_one]
  ring

/-- The characteristic polynomial of the Lanczos matrix of size `2`. -/
theorem charpoly_lanczosMatrix_two :
    (lanczosMatrix (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 2).charpoly =
      X ^ 2 - C (36 / 7) * X + C 5 := by
  rw [(isHermitian_diagonal _).charpoly_lanczosMatrix _ (le_ncard (by norm_num)),
    ← specMeasure_def, monic_two_eq_quadratic, Algebra.algebraMap_self, Polynomial.map_id]

/-- The characteristic polynomial of the Lanczos matrix of size `3` is that of `diag(1, 2, 4)`. -/
theorem charpoly_lanczosMatrix_three :
    (lanczosMatrix (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 3).charpoly =
      (X - C 1) * (X - C 2) * (X - C 4) := by
  rw [(isHermitian_diagonal _).charpoly_lanczosMatrix _ (le_ncard le_rfl),
    ← specMeasure_def, monic_three_eq, Algebra.algebraMap_self, Polynomial.map_id]

private theorem sq_sqrt : √(79 : ℝ) ^ 2 = 79 := Real.sq_sqrt (by norm_num)

/-- The Ritz values after two steps are `(18 ± √79)/7`. -/
theorem zeros_two_eq : zeros specMeasure 2 = ![(18 - √79) / 7, (18 + √79) / 7] := by
  have hz (i : Fin 2) : (zeros specMeasure 2 i - (18 - √79) / 7) *
      (zeros specMeasure 2 i - (18 + √79) / 7) = 0 := by
    have h := eval_monic_zeros_of_le_encard integrable_pow (le_encard (by norm_num)) i
    simp only [monic_two_eq_quadratic, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h
    linear_combination h - sq_sqrt / 49
  have hlt : zeros specMeasure 2 0 < zeros specMeasure 2 1 :=
    zeros_strictMono_of_le_encard integrable_pow (le_encard (by norm_num)) Fin.zero_lt_one
  have hs : 0 < √(79 : ℝ) := by positivity
  have h0 := mul_eq_zero.1 (hz 0)
  have h1 := mul_eq_zero.1 (hz 1)
  have h : zeros specMeasure 2 0 = (18 - √79) / 7 ∧ zeros specMeasure 2 1 = (18 + √79) / 7 := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> constructor <;> linarith
  ext i
  fin_cases i
  exacts [h.1, h.2]

/-- The Ritz values after three steps are the eigenvalues `1, 2, 4`. -/
theorem zeros_three_eq : zeros specMeasure 3 = ![1, 2, 4] := by
  have hz (i : Fin 3) : zeros specMeasure 3 i = 1 ∨ zeros specMeasure 3 i = 2 ∨
      zeros specMeasure 3 i = 4 := by
    have h := eval_monic_zeros_of_le_encard integrable_pow (le_encard le_rfl) i
    simpa only [monic_three_eq, eval_sub, eval_mul, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
      or_assoc] using h
  have hmono := zeros_strictMono_of_le_encard integrable_pow (le_encard le_rfl)
  have h01 : zeros specMeasure 3 0 < zeros specMeasure 3 1 := hmono (by decide)
  have h12 : zeros specMeasure 3 1 < zeros specMeasure 3 2 := hmono (by decide)
  have h : zeros specMeasure 3 0 = 1 ∧ zeros specMeasure 3 1 = 2 ∧ zeros specMeasure 3 2 = 4 := by
    rcases hz 0 with h0 | h0 | h0 <;> rcases hz 1 with h1 | h1 | h1 <;>
      rcases hz 2 with h2 | h2 | h2 <;> first | exact ⟨h0, h1, h2⟩ | exfalso; linarith
  ext i
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

/-! ### The Gauss rules -/

/-- The Gauss rule with `k ≤ 3` nodes gives the moments of degree less than `2k`. -/
theorem sum_christoffelNumber_mul_pow {k : ℕ} (hk : k ≤ 3) {j : ℕ} (hj : j < 2 * k) :
    ∑ i, christoffelNumber specMeasure k i * zeros specMeasure k i ^ j = 1 + 2 ^ j + 4 ^ j := by
  have h := integral_eq_sum_christoffelNumber_of_le_encard integrable_pow (le_encard hk)
    (q := X ^ j) (by simpa using hj)
  simp only [eval_pow, eval_X] at h
  rw [← h, integral_pow]

/-- The weights of the two-point Gauss rule are `3/2 ± 5/(2 √79)`. -/
theorem christoffelNumber_two_eq : christoffelNumber specMeasure 2 =
    ![3 / 2 + 5 / (2 * √79), 3 / 2 - 5 / (2 * √79)] := by
  have h0 := sum_christoffelNumber_mul_pow (k := 2) (by norm_num) (j := 0) (by norm_num)
  have h1 := sum_christoffelNumber_mul_pow (k := 2) (by norm_num) (j := 1) (by norm_num)
  simp only [zeros_two_eq, Fin.sum_univ_two, cons_val_zero, cons_val_one, pow_zero,
    pow_one] at h0 h1
  have hs : √(79 : ℝ) ≠ 0 := by positivity
  have hw0 : christoffelNumber specMeasure 2 0 = 3 / 2 + 5 / (2 * √79) := by
    field_simp
    linear_combination (18 + √79) * h0 - 7 * h1
  have hw1 : christoffelNumber specMeasure 2 1 = 3 / 2 - 5 / (2 * √79) := by
    field_simp
    linear_combination (√79 - 18) * h0 + 7 * h1
  ext i
  fin_cases i
  exacts [hw0, hw1]

/-- The two-point rule is not exact in degree `4`: it gives `1893/7` instead of `273`. -/
theorem two_point_rule_pow_four :
    ∑ i, christoffelNumber specMeasure 2 i * zeros specMeasure 2 i ^ 4 = 1893 / 7 ∧
      ∫ x, x ^ 4 ∂specMeasure = 273 := by
  refine ⟨?_, by rw [integral_pow]; norm_num⟩
  -- the nodes satisfy `θ⁴ = (36/7) θ³ - 5 θ²`, and the rule is exact in the degrees `2` and `3`
  have h2 := sum_christoffelNumber_mul_pow (k := 2) (by norm_num) (j := 2) (by norm_num)
  have h3 := sum_christoffelNumber_mul_pow (k := 2) (by norm_num) (j := 3) (by norm_num)
  have hz (i : Fin 2) :
      zeros specMeasure 2 i ^ 2 - 36 / 7 * zeros specMeasure 2 i + 5 = 0 := by
    simpa [monic_two_eq_quadratic] using
      eval_monic_zeros_of_le_encard integrable_pow (le_encard (by norm_num)) i
  rw [Fin.sum_univ_two] at h2 h3 ⊢
  linear_combination christoffelNumber specMeasure 2 0 * zeros specMeasure 2 0 ^ 2 * hz 0 +
    christoffelNumber specMeasure 2 1 * zeros specMeasure 2 1 ^ 2 * hz 1 + 36 / 7 * h3 - 5 * h2

/-- The entry `3 (T₂⁴)₀₀` of the Lanczos matrix is the value `1893/7` of the two-point rule. -/
theorem three_mul_lanczosMatrix_two_pow_four :
    3 * (lanczosMatrix (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 2 ^ 4) 0 0 = 1893 / 7 := by
  have h : √(14 / 9 : ℝ) * √(14 / 9) = 14 / 9 := Real.mul_self_sqrt (by norm_num)
  rw [lanczosMatrix_two, show 4 = 2 + 2 by rfl, pow_add, pow_two]
  simp only [mul_fin_two, h, of_apply, cons_val', cons_val_zero, cons_val_fin_one]
  linear_combination (3 * (36 / 7) ^ 2) * h

/-- The weights of the three-point Gauss rule are the masses `1, 1, 1` of the spectral measure. -/
theorem christoffelNumber_three_eq : christoffelNumber specMeasure 3 = ![1, 1, 1] := by
  have h0 := sum_christoffelNumber_mul_pow (k := 3) le_rfl (j := 0) (by norm_num)
  have h1 := sum_christoffelNumber_mul_pow (k := 3) le_rfl (j := 1) (by norm_num)
  have h2 := sum_christoffelNumber_mul_pow (k := 3) le_rfl (j := 2) (by norm_num)
  simp only [zeros_three_eq, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

/-- Three steps of Lanczos reproduce the moments of every degree. -/
theorem three_mul_lanczosMatrix_three_pow (j : ℕ) :
    3 * (lanczosMatrix (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 3 ^ j) 0 0 = 1 + 2 ^ j + 4 ^ j := by
  have hg : krylov (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] (3 + 1) =
      krylov (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 3 := by
    rw [krylov_succ_eq_iff_finrank_le, (isHermitian_diagonal _).finrank_krylov_card,
      ← specMeasure_def, ncard_support_specMeasure]
  have h := star_dotProduct_aeval_mulVec_eq_lanczosMatrix_of_krylov_succ_eq (by norm_num) hg
    (X ^ j : ℝ[X])
  simp [diagonal_pow, mulVec_diagonal, dotProduct, Fin.sum_univ_three] at h
  norm_num at h
  linarith

/-! ### Residuals of the Ritz vectors -/

/-- A unit eigenvector `s` of `T₂` for the Ritz value `θ = (18 + ε √79)/7` gives a Ritz vector
`y = Q₂ s` with the squared residual `‖A y - θ y‖² = 27/98 + ε 45 √79/7742`. Here `ε = ±1`, as `θ`
is an eigenvalue of `T₂`. -/
theorem energyNorm_sq_ritz_residual_two {ε : ℝ} {s : Fin 2 → ℝ}
    (hs : star s ⬝ᵥ s = 1)
    (hθ : lanczosMatrix (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 2 *ᵥ s =
      ((18 + ε * √79) / 7) • s) :
    let y := arnoldiBasis (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 2 *ᵥ s
    energyNorm 1 (diagonal ![(1 : ℝ), 2, 4] *ᵥ y - ((18 + ε * √79) / 7) • y) ^ 2 =
      27 / 98 + ε * (45 * √79 / 7742) := by
  dsimp only
  rw [(isHermitian_diagonal _).energyNorm_sq_ritz_residual hθ, ← specMeasure_def, beta_two,
    Real.norm_eq_abs, sq_abs]
  simp only [Fin.reduceLast]
  have h0 := congrFun hθ 0
  have h1 := congrFun hθ 1
  simp only [lanczosMatrix_two, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h0 h1
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial] at hs
  have hr : √(14 / 9 : ℝ) ^ 2 = 14 / 9 := Real.sq_sqrt (by norm_num)
  set u := ε * √79
  have hu : u ^ 2 = 79 := by
    linear_combination 49 * hr -
      49 * (s 0 * (√(14 / 9) * h1 + (3 * u - 5) / 21 * h0) +
        s 1 * (√(14 / 9) * h0 + (3 * u + 5) / 21 * h1)) +
      49 * (√(14 / 9) ^ 2 - (3 * u - 5) / 21 * ((3 * u + 5) / 21)) * hs
  have h2 : (1422 + 30 * u) * s 1 ^ 2 = 736 + 30 * u := by
    linear_combination 441 * (√(14 / 9) * s 1 + (5 + 3 * u) / 21 * s 0) * h0 -
      441 * s 1 ^ 2 * hr + (25 + 30 * u + 9 * u ^ 2) * hs + 9 * (1 - s 1 ^ 2) * hu
  have h3 : s 1 ^ 2 = 1 / 2 + 245 / 23226 * u := by
    linear_combination (1422 - 30 * u) / 1950984 * h2 + 900 / 1950984 * (s 1 ^ 2 - 1) * hu
  linear_combination 27 / 49 * h3

/-- The Ritz value `(18 + √79)/7` has a unit eigenvector. -/
private theorem exists_unit_ritz_vector : ∃ s : Fin 2 → ℝ, star s ⬝ᵥ s = 1 ∧
    lanczosMatrix (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 2 *ᵥ s = ((18 + √79) / 7) • s := by
  have hr : √(14 / 9 : ℝ) ^ 2 = 14 / 9 := Real.sq_sqrt (by norm_num)
  set v : Fin 2 → ℝ := ![√(14 / 9), (5 + 3 * √79) / 21]
  have hv : lanczosMatrix (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 2 *ᵥ v =
      ((18 + √79) / 7) • v := by
    ext i
    fin_cases i <;> simp only [v, lanczosMatrix_two, mulVec, dotProduct, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Pi.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one]
    · ring
    · linear_combination hr - sq_sqrt / 49
  have hpos : 0 < star v ⬝ᵥ v := by
    rw [dotProduct_star_self_pos_iff]
    intro h
    have := congrFun h 1
    simp only [v, cons_val_one, cons_val_fin_one, Pi.zero_apply] at this
    have : 0 < √(79 : ℝ) := by positivity
    linarith
  refine ⟨(√(star v ⬝ᵥ v))⁻¹ • v, ?_, by rw [mulVec_smul, hv, smul_comm]⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, star_trivial, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- The Kato–Temple bound on `(5/2, 5)`, an interval that contains only the eigenvalue `4`, for
the largest Ritz value `(18 + √79)/7` after two steps. -/
theorem kato_temple_ritz_two : (18 + √79) / 7 - 4 ∈
    Set.Icc (-1 / 35 - 67 * √79 / 2765) (6 / 35 + 69 * √79 / 5530) := by
  obtain ⟨s, hs, hθ⟩ := exists_unit_ritz_vector
  have hsq := sq_sqrt
  have h0 : 0 < √(79 : ℝ) := by positivity
  have hle : √(79 : ℝ) < 9 := by nlinarith
  have hr := energyNorm_sq_ritz_residual_two (ε := 1) hs (by rwa [one_mul])
  dsimp only at hr
  rw [one_mul, one_mul, (isHermitian_diagonal _).energyNorm_sq_ritz_residual hθ] at hr
  have h := (isHermitian_diagonal ![(1 : ℝ), 2, 4]).kato_temple_ritz (b := ![1, 1, 1]) (k := 1)
    (θ := (18 + √79) / 7) (a := 5 / 2) (c := 5) (lam := 4) (le_ncard (by norm_num)) hs hθ
    (by linarith) (by linarith) (by norm_num) fun i hi ↦ ?_
  · dsimp only at h
    rw [hr] at h
    refine ⟨h.1.trans' (le_of_eq ?_), h.2.trans (le_of_eq ?_)⟩
    · rw [eq_div_iff (by linarith)]
      linear_combination (-67 / 19355 : ℝ) * hsq
    · rw [div_eq_iff (by linarith)]
      linear_combination (69 / 38710 : ℝ) * hsq
  · have h := (isHermitian_diagonal ![(1 : ℝ), 2, 4]).eigenvalues_mem_spectrum_real i
    rw [spectrum_diagonal] at h
    obtain ⟨j, hj⟩ := h
    rw [← hj] at hi ⊢
    fin_cases j <;> norm_num at hi
    simp

/-! ### Three steps -/

/-- The Krylov space `K_k` of `(1, 1, 1)` has dimension `min k 3`. -/
theorem finrank_krylov_eq (k : ℕ) :
    Module.finrank ℝ (krylov (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] k) = min k 3 := by
  rw [(isHermitian_diagonal _).finrank_krylov, ← specMeasure_def, ncard_support_specMeasure]

/-- Conjugate gradients for `diag(1, 2, 4) x = (1, 1, 1)` from `x₀ = 0` reach the solution at the
third step, and not before. -/
theorem isCGIterate_eq_inv_mulVec_iff {k : ℕ} {x : Fin 3 → ℝ}
    (hx : IsCGIterate (diagonal ![(1 : ℝ), 2, 4]) ![1, 1, 1] 0 k x) :
    x = (diagonal ![(1 : ℝ), 2, 4])⁻¹ *ᵥ ![1, 1, 1] ↔ 3 ≤ k := by
  have hA : (diagonal ![(1 : ℝ), 2, 4]).PosDef :=
    posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num
  rw [hx.eq_inv_mulVec_iff hA, mulVec_zero, sub_zero, ← specMeasure_def, ncard_support_specMeasure]

/-! ### Past the grade -/

/-- The spectral measure of `(3)` at `(2)` is `4 δ₃`. -/
private theorem vectorSpectralMeasure_three :
    (isHermitian_diagonal ![(3 : ℝ)]).vectorSpectralMeasure ![2] =
      ENNReal.ofReal 4 • Measure.dirac 3 := by
  rw [IsHermitian.vectorSpectralMeasure_diagonal_real, Fin.sum_univ_one]
  norm_num

private theorem integral_three (f : ℝ → ℝ) :
    ∫ x, f x ∂(isHermitian_diagonal ![(3 : ℝ)]).vectorSpectralMeasure ![2] = 4 * f 3 := by
  rw [vectorSpectralMeasure_three, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]

/-- For `A = (3)` and `b = (2)`, of grade `1`, the Lanczos matrix of size `2` is `diag(3, 0)`. -/
theorem lanczosMatrix_past_grade :
    lanczosMatrix (diagonal ![(3 : ℝ)]) ![2] 2 = diagonal ![3, 0] := by
  rw [(isHermitian_diagonal _).lanczosMatrix_eq_map_orthonormalJacobiMatrix,
    orthonormalJacobiMatrix_def]
  have hI := integral_three
  set μ := (isHermitian_diagonal ![(3 : ℝ)]).vectorSpectralMeasure ![2]
  have hα₀ : alpha μ 0 = 3 := by
    rw [alpha_def, normSqX_def, normSq_def, pairing_def, hI, hI]
    norm_num
  have h1 : normSq μ (monic μ) 1 = 0 := by
    rw [normSq_def, pairing_def, hI, monic_one_eq_X_sub_C_alpha, hα₀]
    simp
  have hα₁ : alpha μ 1 = 0 := by rw [alpha_def, h1, div_zero]
  have hβ : beta μ 1 = 0 := by rw [beta_succ, h1, zero_div]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobiMatrix_apply, hα₀, hα₁, hβ, -beta_succ]

/-- The bound by the grade in `Matrix.IsHermitian.charpoly_lanczosMatrix` is needed: for `A = (3)`
and `b = (2)`, of grade `1`, the characteristic polynomial of the Lanczos matrix of size `2` is
`X² - 3 X`, and the monic orthogonal polynomial of degree `2` is `X² - 9`. -/
theorem charpoly_lanczosMatrix_past_grade :
    (lanczosMatrix (diagonal ![(3 : ℝ)]) ![2] 2).charpoly = X ^ 2 - C 3 * X ∧
      monic ((isHermitian_diagonal ![(3 : ℝ)]).vectorSpectralMeasure ![2]) 2 = X ^ 2 - C 9 := by
  constructor
  · rw [lanczosMatrix_past_grade, charpoly_diagonal, Fin.prod_univ_two]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one, C_0, sub_zero]
    ring
  · have hI := integral_three
    set μ := (isHermitian_diagonal ![(3 : ℝ)]).vectorSpectralMeasure ![2]
    have h1 : pairing μ (monic μ 1) (monic μ 1) = 0 := by
      rw [pairing_def, hI, monic_one_eq_X_sub_C_alpha, alpha_def, normSqX_def, normSq_def,
        pairing_def, hI, hI]
      norm_num
    rw [monic_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, h1, div_zero, zero_smul, add_zero,
      pairing_def, pairing_def, hI, hI, monic_zero, smul_eq_C_mul]
    norm_num

end TauCeti.Examples.SpectralGaussQuadrature
