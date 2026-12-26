/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.Blaschke
public import TauCeti.Analysis.Complex.Pick.CaratheodoryFejer.Basic

/-!
# The singular case of the Carathéodory–Fejér problem

Let `f` be a Schur function and `T` the lower triangular Toeplitz matrix of its Taylor coefficients
`c₀, …, cₙ` at the origin, so that `1 - Tᴴ * T` is positive semidefinite. This file shows that
`1 - Tᴴ * T` is singular exactly when `f` is a finite Blaschke product of degree at most `n`, and
that the degree is then the rank of `1 - Tᴴ * T`. So in the singular case the one solution of the
Carathéodory–Fejér problem for `c₀, …, cₙ` is a finite Blaschke product, and the matrix gives its
number of zeros in the open unit disc, counted with multiplicity.

Both statements follow the Schur algorithm. When `‖f 0‖ = 1`, the function is a constant of modulus
one on the disc, a finite Blaschke product of degree `0`, and `1 - Tᴴ * T = 0`. When `‖f 0‖ < 1`
and `n = 0`, the matrix is positive definite, of rank one. When `‖f 0‖ < 1` and `n ≥ 1`, the rank
is one more than the rank for the Schur step `g` of `f` and its coefficients up to order `n - 1`, by
the Möbius congruence and the block form of the matrix of `z g`; and if `g` is a finite Blaschke
product, then so is `f`, of degree one more.

## Main results

* `TauCeti.IsFiniteBlaschkeProduct.rank_one_sub_coeffToeplitzRingHom`: for a finite Blaschke
  product of degree `r`, the matrix `1 - Tᴴ * T` of order `n + 1` has rank `min (n + 1) r`.
* `TauCeti.IsSchurFunction.not_posDef_one_sub_coeffToeplitzRingHom_iff`: for a Schur function `f`,
  the matrix `1 - Tᴴ * T` of order `n + 1` is not positive definite if and only if `f` is a finite
  Blaschke product of degree at most `n`.
* `TauCeti.isFiniteBlaschkeProduct_rank_coeffToeplitz`: if `1 - Tᴴ * T` is not positive definite
  for `T = coeffToeplitz c n`, every Schur function with Taylor coefficients `c 0, …, c n` is a
  finite Blaschke product of degree the rank of `1 - Tᴴ * T`.

## References

* D. Sarason, *Generalized interpolation in H∞*, Trans. Amer. Math. Soc. 127 (1967), 179–203,
  §5, Corollary, p. 189: in the singular case the solution is a rational function of constant
  modulus on the unit circle with at most `n` zeros. The proof here is by the Schur algorithm. That
  the number of zeros is the rank of `1 - Tᴴ * T`, and the converse, are added here.
* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), the Schur algorithm (3.1), p. 7.
-/

public section

open Matrix Metric PowerSeries
open scoped ComplexOrder Nat

namespace TauCeti

variable {f : ℂ → ℂ}

/-- For a finite Blaschke product of degree `r` and the lower triangular Toeplitz matrix `T` of its
Taylor coefficients at `0` of order at most `n`, the rank of `1 - Tᴴ * T` is `min (n + 1) r`. -/
theorem IsFiniteBlaschkeProduct.rank_one_sub_coeffToeplitzRingHom {r : ℕ}
    (hf : IsFiniteBlaschkeProduct f r) (n : ℕ) :
    (1 - (coeffToeplitzRingHom ℂ n (taylorSeries f 0))ᴴ *
      coeffToeplitzRingHom ℂ n (taylorSeries f 0)).rank = min (n + 1) r := by
  induction r generalizing f n with
  | zero =>
    obtain ⟨c, hc, hfc⟩ := isFiniteBlaschkeProduct_zero_iff.mp hf
    have hc' : star c * c = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hc, Complex.ofReal_one, one_pow]
    rw [taylorSeries_congr (Filter.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) hfc),
      taylorSeries_const, one_sub_conjTranspose_mul_self_coeffToeplitzRingHom_C_eq_zero hc',
      rank_zero, Nat.min_zero]
  | succ r ih =>
    have h₀ : ‖f 0‖ < 1 := hf.norm_apply_lt_one r.succ_ne_zero (mem_ball_self one_pos)
    rw [rank_one_sub_conjTranspose_mul_self_eq_of_mul_eq h₀
      (coeffToeplitzRingHom_mul_one_add_smul_of_mul_eq n
        (hf.isSchurFunction.taylorSeries_mul_eq_of_norm_apply_zero_lt_one h₀))]
    cases n with
    | zero => simp
    | succ n =>
      rw [rank_one_sub_coeffToeplitzRingHom_X_mul, ih hf.schurStep]
      omega

/-- For a Schur function `f` and the lower triangular Toeplitz matrix `T` of its Taylor
coefficients at `0` of order at most `n`, the matrix `1 - Tᴴ * T` is not positive definite if and
only if `f` is a finite Blaschke product of degree at most `n`. -/
theorem IsSchurFunction.not_posDef_one_sub_coeffToeplitzRingHom_iff (hf : IsSchurFunction f)
    (n : ℕ) :
    ¬(1 - (coeffToeplitzRingHom ℂ n (taylorSeries f 0))ᴴ *
        coeffToeplitzRingHom ℂ n (taylorSeries f 0)).PosDef ↔
      ∃ r ≤ n, IsFiniteBlaschkeProduct f r := by
  refine ⟨fun hP ↦ ?_, fun ⟨r, hr, hB⟩ hP ↦ ?_⟩
  swap
  · -- A positive definite matrix of order `n + 1` has rank `n + 1`, more than the degree `r`.
    have h := rank_of_isUnit _ hP.isUnit
    rw [hB.rank_one_sub_coeffToeplitzRingHom, Fintype.card_fin] at h
    omega
  induction n generalizing f with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    rcases (hf.norm_apply_le_one (mem_ball_self one_pos)).lt_or_eq with h₀ | h₀
    swap
    · exact ⟨0, Nat.zero_le _, isFiniteBlaschkeProduct_zero_iff.mpr
        ⟨f 0, h₀, hf.eqOn_const_of_norm_apply_zero_eq_one h₀⟩⟩
    rw [posDef_one_sub_coeffToeplitzRingHom_iff_of_mul_eq h₀
      (hf.taylorSeries_mul_eq_of_norm_apply_zero_lt_one h₀)] at hP
  · exact absurd (by simpa using PosDef.one) hP
  · rw [posDef_one_sub_coeffToeplitzRingHom_X_mul_iff] at hP
    obtain ⟨r, hr, hs⟩ := ih hf.schurStep hP
    exact ⟨r + 1, Nat.succ_le_succ hr,
      (hs.schurUnstep h₀).congr (eqOn_schurUnstep_schurStep hf.mapsTo h₀)⟩

/-- **The singular case of the Carathéodory–Fejér problem.** If `1 - Tᴴ * T` is not positive
definite for the lower triangular Toeplitz matrix `T = coeffToeplitz c n`, then every Schur function
with Taylor coefficients `iteratedDeriv k f 0 / k! = c k` at `0` for `k ≤ n` is a finite Blaschke
product on the open unit disc, of degree the rank of `1 - Tᴴ * T`. If `1 - Tᴴ * T` is not even
positive semidefinite there is no such function, by `exists_isSchurFunction_taylorCoeff_iff`. -/
theorem isFiniteBlaschkeProduct_rank_coeffToeplitz {c : ℕ → ℂ} {n : ℕ}
    (hP : ¬(1 - (coeffToeplitz c n)ᴴ * coeffToeplitz c n).PosDef) (hf : IsSchurFunction f)
    (hfc : ∀ k ≤ n, iteratedDeriv k f 0 / k ! = c k) :
    IsFiniteBlaschkeProduct f (1 - (coeffToeplitz c n)ᴴ * coeffToeplitz c n).rank := by
  have hT : coeffToeplitz c n = coeffToeplitzRingHom ℂ n (taylorSeries f 0) := by
    rw [coeffToeplitzRingHom_apply, coeffToeplitz_eq_iff]
    intro k hk
    rw [(hf.analyticAt (mem_ball_self one_pos)).coeff_taylorSeries_eq_iteratedDeriv_div, hfc k hk]
  rw [hT] at hP ⊢
  obtain ⟨r, hr, hB⟩ := (hf.not_posDef_one_sub_coeffToeplitzRingHom_iff n).mp hP
  rwa [hB.rank_one_sub_coeffToeplitzRingHom, min_eq_right (Nat.le_succ_of_le hr)]

/-! ### Examples -/

/-- The data `c₀ = 1`, `c₁ = 0`, those of the constant `1`: here `1 - Tᴴ * T` has rank `0`, the
degree of the solution `1`. -/
example : (1 - (coeffToeplitzRingHom ℂ 1 1)ᴴ * coeffToeplitzRingHom ℂ 1 1).rank = 0 := by
  simp

/-- The data `c₀ = 0`, `c₁ = 1`: here `1 - Tᴴ * T` has rank `1`, so every Schur function with these
Taylor coefficients, such as `z`, is a finite Blaschke product of degree `1`. -/
example (hf : IsSchurFunction f) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 1) :
    IsFiniteBlaschkeProduct f 1 := by
  have hr : (1 - (coeffToeplitz (coeff · X) 1)ᴴ * coeffToeplitz (coeff · (X : ℂ⟦X⟧)) 1).rank =
      1 := by
    rw [← coeffToeplitzRingHom_apply, ← mul_one X, rank_one_sub_coeffToeplitzRingHom_X_mul]
    simp
  rw [← hr]
  refine isFiniteBlaschkeProduct_rank_coeffToeplitz (fun hP ↦ ?_) hf fun k hk ↦ ?_
  · simpa [hr] using rank_of_isUnit _ hP.isUnit
  · interval_cases k <;> simp [h₀, h₁, coeff_X]

/-- The function `(z + 3 / 5) / (1 + 3 z / 5)`, whose Taylor series begins `3 / 5 + 16 z / 25`, is a
finite Blaschke product of degree `1`, so here `1 - Tᴴ * T` has rank `1`. -/
example : (1 - (coeffToeplitzRingHom ℂ 1 (taylorSeries (schurUnstep (3 / 5) fun _ ↦ 1) 0))ᴴ *
    coeffToeplitzRingHom ℂ 1 (taylorSeries (schurUnstep (3 / 5) fun _ ↦ 1) 0)).rank = 1 := by
  have h : IsFiniteBlaschkeProduct (fun _ ↦ 1) 0 :=
    isFiniteBlaschkeProduct_zero_iff.mpr ⟨1, norm_one, Set.eqOn_refl _ _⟩
  simpa using (h.schurUnstep (γ := 3 / 5) (by norm_num)).rank_one_sub_coeffToeplitzRingHom 1

end TauCeti
