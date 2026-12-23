/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
public import TauCeti.Analysis.SpecialFunctions.Zonal.Polynomial
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Orthogonality of the zonal polynomials

For `n ≥ 2` the normalized zonal polynomials `ω_{n,l}` of `SO(n)` (`TauCeti.zonalPolynomial`) are
orthogonal on `(-1, 1)` for the weight `(1 - t²)^{(n-3)/2}`, the density of the coordinate
`t = ⟪η, x⟫` of a point `x` of the unit sphere of `ℝⁿ`, and

`c_n ∫_{-1}^{1} ω_{n,l}(t) ω_{n,l'}(t) (1 - t²)^{(n-3)/2} dt = δ_{l,l'} / dim H_l`,

with `c_n = Γ(n/2) / (√π Γ((n - 1)/2))` the constant that gives the weight total mass `1`, and
`H_l` the space of harmonic homogeneous polynomials of degree `l` in `n` variables.

The zonal polynomial is the Jacobi polynomial with both parameters `(n - 3)/2`, divided by its
value at `1`: the two sides have proportional derivatives, for the dimensions `n` and `n + 2`, and
agree at `1`. The relation therefore follows from the orthogonality of the Jacobi polynomials,
and the constant from Legendre's duplication formula and the factorial formula for `dim H_l`. The
case `n = 2` (Chebyshev polynomials, parameters `-1/2`) is included. No measure on the sphere is
used.

## Main result

* `TauCeti.integral_zonalPolynomial_mul_zonalPolynomial`: the orthogonality relation.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.3.8 (1)–(3), pp. 62–63.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984,
  (9.4.10)–(9.4.11), p. 335.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Chapter 3, §1.10 (29), p. 192.

The orthogonality relation is adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/Spheres/Addition.lean`
(`integral_zonalPolynomial_mul_zonalPolynomial`), where it is deduced from the orthogonality of the
Gegenbauer and Chebyshev polynomials and the total mass of the sphere; the proof here is different.
-/

public section

noncomputable section

open MeasureTheory Polynomial Real Set
open scoped Nat

namespace TauCeti

/-- The norm of the zonal polynomial, from that of the Jacobi polynomial. -/
private theorem mul_sq_mul_jacobiNormSq {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    Gamma ((n : ℝ) / 2) / (√π * Gamma (((n : ℝ) - 1) / 2)) *
        ((l ! / (ascPochhammer ℝ l).eval (((n : ℝ) - 1) / 2)) ^ 2 *
          jacobiNormSq (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) l) =
      1 / (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ l) : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- Legendre's duplication formula at `(n - 1)/2`
  have hdup : (2 : ℝ) ^ ((n : ℝ) - 2) * (Gamma (((n : ℝ) - 1) / 2) * Gamma ((n : ℝ) / 2)) =
      Gamma ((n : ℝ) - 1) * √π := by
    rw [show (n : ℝ) / 2 = (n - 1) / 2 + 1 / 2 by ring, Real.Gamma_mul_Gamma_add_half,
      show 1 - 2 * (((n : ℝ) - 1) / 2) = -(n - 2) by ring, mul_div_cancel₀ _ two_ne_zero,
      rpow_neg zero_le_two]
    field_simp
  have hα : ((n : ℝ) - 3) / 2 + ((n : ℝ) - 3) / 2 + 1 = n - 2 := by ring
  have : Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hG₁ : Gamma ((n : ℝ) - 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hπ : √π ≠ 0 := by positivity
  rcases eq_or_ne l 0 with rfl | hl
  · rw [jacobiNormSq_zero, ProbabilityTheory.beta, hα,
      MvPolynomial.finrank_harmonicSubmodule_of_le_one zero_le_one,
      show ((n : ℝ) - 3) / 2 + 1 = (n - 1) / 2 by ring,
      show ((n : ℝ) - 1) / 2 + (n - 1) / 2 = n - 1 by ring]
    simp only [Nat.factorial_zero, Nat.cast_one, ascPochhammer_zero, eval_one, div_one, one_pow,
      one_mul, Nat.multichoose_zero_right]
    field_simp
    linear_combination hdup
  · have hl₁ : 1 ≤ l := Nat.one_le_iff_ne_zero.2 hl
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl₁
    have hdim := MvPolynomial.finrank_harmonicSubmodule_mul_of_ne_zero
      (σ := Fin n) (K := ℝ) (by simpa) hl
    rw [Fintype.card_fin] at hdim
    have hd := congrArg (Nat.cast (R := ℝ)) hdim
    have hd₀ : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ l) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (MvPolynomial.finrank_harmonicSubmodule_pos (by simpa) l).ne'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← Real.Gamma_nat_eq_factorial (n - 2),
      ← Real.Gamma_nat_eq_factorial (l + n - 3)] at hd
    push_cast [Nat.cast_sub (by omega : 3 ≤ l + n), Nat.cast_sub hn,
      Nat.cast_sub (by omega : 2 ≤ 2 * l + n)] at hd
    rw [show (n : ℝ) - 2 + 1 = n - 1 by ring,
      show (l : ℝ) + n - 3 + 1 = l + (n - 2) by ring] at hd
    have hsum : 2 * (l : ℝ) + ((n : ℝ) - 3) / 2 + ((n : ℝ) - 3) / 2 + 1 = 2 * l + n - 2 := by ring
    have hG₂ : Gamma ((l : ℝ) + (n - 2)) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have hG₃ : Gamma (((n : ℝ) - 1) / 2 + l) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    rw [jacobiNormSq_of_ne_zero _ _ hl, hsum, hα,
      show (l : ℝ) + ((n : ℝ) - 3) / 2 + 1 = (n - 1) / 2 + l by ring,
      show (l : ℝ) + ((n : ℝ) - 3) / 2 + ((n : ℝ) - 3) / 2 + 1 = l + (n - 2) by ring,
      ← Real.Gamma_add_nat_div_Gamma_eq _ fun k ↦ by linarith [k.cast_nonneg (α := ℝ)]]
    generalize Gamma (((n : ℝ) - 1) / 2 + l) = g at hG₃ ⊢
    have : 2 * (l : ℝ) + n - 2 ≠ 0 := by linarith
    have : (l ! : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ l) : ℝ) * l ! * hdup + √π * hd

/-- **Orthogonality of the zonal polynomials** (Vilenkin–Klimyk, Vol. 2, §9.3.8 (1), p. 63;
Wawrzyńczyk (9.4.10), p. 335). For `n ≥ 2`,
`c_n ∫_{-1}^{1} ω_{n,l} ω_{n,l'} (1 - t²)^{(n-3)/2} dt = δ_{l,l'} / dim H_l`, with
`c_n = Γ(n/2) / (√π Γ((n - 1)/2))` and `H_l` the harmonic homogeneous polynomials of degree `l` in
`n` variables. -/
theorem integral_zonalPolynomial_mul_zonalPolynomial {n : ℕ} (hn : 2 ≤ n) (l l' : ℕ) :
    Gamma ((n : ℝ) / 2) / (√π * Gamma (((n : ℝ) - 1) / 2)) * ∫ t in Ioo (-1 : ℝ) 1,
        (zonalPolynomial n l).eval t * (zonalPolynomial n l').eval t *
          (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) =
      if l = l' then 1 / (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ l) : ℝ)
      else 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : -1 < ((n : ℝ) - 3) / 2 := by linarith
  set α := ((n : ℝ) - 3) / 2 with hαdef
  let v (k : ℕ) : ℝ := k ! / (ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2)
  have hint : ∫ t in Ioo (-1 : ℝ) 1, (zonalPolynomial n l).eval t * (zonalPolynomial n l').eval t *
      (1 - t ^ 2) ^ α =
      v l * v l' * ∫ t, (jacobi α α l).eval t * (jacobi α α l').eval t ∂jacobiMeasure α α := by
    rw [integral_jacobiMeasure, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [zonalPolynomial_eq_C_mul_jacobi (by omega : n ≠ 1), ← hαdef, eval_mul, eval_C,
      smul_eq_mul, v, ← mul_rpow (sub_nonneg.2 ht.2.le) (neg_le_iff_add_nonneg'.1 ht.1.le)]
    rw [show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]
    ring
  rw [hint, integral_jacobi_mul_jacobi_jacobiMeasure hα hα]
  split_ifs with h
  · subst h
    rw [← sq]
    exact mul_sq_mul_jacobiNormSq hn l
  · simp

end TauCeti
