/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChebyshevLegendre
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussPolynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# The zonal polynomials of `SO(n)`

The normalized zonal polynomial `ω_{n,l}(t) = ₂F₁(-l, l + n - 2; (n - 1)/2; (1 - t)/2)` is, for
`n ≥ 3`, the zonal spherical function of the pair `(SO(n), SO(n - 1))`, as a function of
`t = ⟪η, g η⟫` (Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
§9.3.2 (2)–(4), p. 47; Wawrzyńczyk, *Group Representations and Special Functions*, (9.2.11),
p. 330). For `n = 2` the spherical functions of `(SO(2), SO(1))` are the characters
`exp (i l θ)` and `exp (-i l θ)` of the abelian group `SO(2)`, and `ω_{2,l}(cos θ) = cos (l θ)` is
their average rather than a spherical function.

The zonal polynomial is defined here by its terminating hypergeometric sum
`∑_{k ≤ l} (-l)ₖ (l + n - 2)ₖ / (((n - 1)/2)ₖ k!) ((1 - t)/2)ᵏ`, so that it is a real polynomial
for every `n`. For `n ≤ 1` the lower parameter `(n - 1)/2` is not positive, a denominator may
vanish, and the value is junk.

For `n ≥ 2` the zonal polynomial has degree `l` and the parity of `l`. In dimensions `2`, `3`
and `4` it is the Chebyshev polynomial `T_l`, the Legendre polynomial `P_l = P_l^{(0,0)}` and
`U_l/(l + 1)`, with `U_l` the Chebyshev polynomial of the second kind.

## Main definitions and results

* `TauCeti.zonalPolynomial n l`: the zonal polynomial `ω_{n,l}`.
* `TauCeti.zonalPolynomial_eval_one`: `ω_{n,l}(1) = 1`, for every `n`.
* `TauCeti.eval_map_zonalPolynomial`: `ω_{n,l}(t) = ₂F₁(-l, l + n - 2; (n - 1)/2; (1 - t)/2)`,
  over `ℝ` or `ℂ`.
* `TauCeti.zonalPolynomial_comp_neg`: the parity `ω_{n,l}(-t) = (-1)ˡ ω_{n,l}(t)` for `n ≥ 2`.
* `TauCeti.zonalPolynomial_eval_neg_one`: `ω_{n,l}(-1) = (-1)ˡ` for `n ≥ 2`.
* `TauCeti.natDegree_zonalPolynomial`: `ω_{n,l}` has degree `l` for `n ≥ 2`.
* `TauCeti.zonalPolynomial_two`, `TauCeti.zonalPolynomial_three`,
  `TauCeti.zonalPolynomial_four`: `ω_{2,l} = T_l`, `ω_{3,l} = P_l^{(0,0)}` and
  `(l + 1) ω_{4,l} = U_l`.

## Implementation notes

In the variable `s = (1 - t)/2` the zonal polynomial is the terminating Gauss series, which solves
Gauss's hypergeometric equation with `a + b + 1 = 2c`. This equation is invariant under
`s ↦ 1 - s`, which is `t ↦ -t`, and its polynomial solutions are determined by their value at
`s = 0` (`TauCeti.coeff_eq_coeff_zero_mul_of_gaussEquation`). So `ω_{n,l}(-t)` is a multiple of
`ω_{n,l}(t)`, and comparing leading coefficients gives the factor `(-1)ˡ`. The three special cases
compare the hypergeometric form with the terminating series of the Chebyshev and Legendre
polynomials (`TauCeti.chebyshevT_eq_ordinaryHypergeometric`,
`TauCeti.chebyshevU_eq_ordinaryHypergeometric`,
`TauCeti.shiftedLegendre_eval_eq_ordinaryHypergeometric`).

The definition and the value at one are adapted from lean-SFVK (`SFVK/Spheres/Basic/Zonal.lean`,
`SFVK.Spheres.zonalPolynomial`, `SFVK.Spheres.zonalPolynomial_eval_one`); its proofs of the
other results go through lean-DLMF's Gegenbauer polynomials and are not used here.
-/

public section

open Polynomial

open scoped Nat

namespace TauCeti

/-- The normalized zonal polynomial `ω_{n,l}(t) = ₂F₁(-l, l + n - 2; (n - 1)/2; (1 - t)/2)` of
`SO(n)`, as the terminating sum
`∑_{k ≤ l} (-l)ₖ (l + n - 2)ₖ / (((n - 1)/2)ₖ k!) ((1 - t)/2)ᵏ`. For `n ≥ 3` it is
`C_l^{(n-2)/2}(t) / C_l^{(n-2)/2}(1)`; for `n = 2` it is the Chebyshev polynomial `T_l`, and for
`n = 3` the Legendre polynomial `P_l`. For `n ≤ 1` the lower parameter is not positive and the
value is junk. -/
noncomputable def zonalPolynomial (n l : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (l + 1),
    C ((ascPochhammer ℝ k).eval (-(l : ℝ)) * (ascPochhammer ℝ k).eval ((l : ℝ) + n - 2) /
      ((ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2) * k !)) * (C (1 / 2) * (1 - X)) ^ k

/-- The zonal polynomial is the terminating sum
`∑_{k ≤ l} (-l)ₖ (l + n - 2)ₖ / (((n - 1)/2)ₖ k!) ((1 - t)/2)ᵏ`. -/
theorem zonalPolynomial_def (n l : ℕ) :
    zonalPolynomial n l = ∑ k ∈ Finset.range (l + 1),
      C ((ascPochhammer ℝ k).eval (-(l : ℝ)) * (ascPochhammer ℝ k).eval ((l : ℝ) + n - 2) /
        ((ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2) * k !)) * (C (1 / 2) * (1 - X)) ^ k := by
  rw [zonalPolynomial]

/-- `ω_{n,0} = 1`, for every `n`. -/
@[simp]
theorem zonalPolynomial_zero_right (n : ℕ) : zonalPolynomial n 0 = 1 := by
  simp [zonalPolynomial_def]

/-- `ω_{n,l}(1) = 1`, for every `n`. -/
@[simp]
theorem zonalPolynomial_eval_one (n l : ℕ) : (zonalPolynomial n l).eval 1 = 1 := by
  rw [zonalPolynomial_def, eval_finsetSum, Finset.sum_range_succ']
  simp

/-- `ω_{n,1} = X` for `n ≥ 2`. -/
theorem zonalPolynomial_one_right {n : ℕ} (hn : 2 ≤ n) : zonalPolynomial n 1 = X := by
  have hn' : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [zonalPolynomial_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one, map_one]
  have h2 : (-(1 : ℝ)) * (1 + n - 2) / ((n - 1) / 2) = -2 := by
    field_simp
    ring
  rw [h2, ← mul_assoc, ← C_mul]
  norm_num

/-! ### The zonal polynomial as a terminating Gauss series -/

/-- The Gauss series `∑_{k ≤ l} (-l)ₖ (l + n - 2)ₖ / (((n - 1)/2)ₖ k!) sᵏ`, of which the zonal
polynomial is the composition with `s = (1 - t)/2`. -/
private noncomputable def zonalSeries (n l : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (l + 1), C (ordinaryHypergeometricCoefficient (-l : ℝ) ((l : ℝ) + n - 2)
    (((n : ℝ) - 1) / 2) k) * X ^ k

/-- The zonal polynomial is the Gauss series composed with `s = (1 - t)/2`. -/
private theorem zonalPolynomial_eq_comp (n l : ℕ) :
    zonalPolynomial n l = (zonalSeries n l).comp (C (1 / 2) * (1 - X)) := by
  simp only [zonalPolynomial_def, zonalSeries, sum_comp, mul_comp, C_comp, X_pow_comp,
    ordinaryHypergeometricCoefficient_eq_div]

/-- The coefficients of the Gauss series are the hypergeometric coefficients. -/
private theorem coeff_zonalSeries (n l k : ℕ) :
    (zonalSeries n l).coeff k = ordinaryHypergeometricCoefficient (-l : ℝ) ((l : ℝ) + n - 2)
      (((n : ℝ) - 1) / 2) k :=
  coeff_sum_ordinaryHypergeometricCoefficient l _ _ k

/-- For `n ≥ 2` the lower parameter `(n - 1)/2` is positive, so it is not a nonpositive
integer. -/
private theorem natCast_ne_neg_lowerParameter {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (k : ℝ) ≠ -(((n : ℝ) - 1) / 2) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  intro h
  linarith

/-- For `n ≥ 2` the Gauss series solves Gauss's hypergeometric equation. -/
private theorem gaussEquation_zonalSeries {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    X * (1 - X) * derivative (derivative (zonalSeries n l)) +
        (C (((n : ℝ) - 1) / 2) - C (-l + ((l : ℝ) + n - 2) + 1) * X) *
          derivative (zonalSeries n l) -
      C (-l * ((l : ℝ) + n - 2)) * zonalSeries n l = 0 :=
  gaussEquation_of_coeff_eq (natCast_ne_neg_lowerParameter hn) (coeff_zonalSeries n l)

/-- The top coefficient of the Gauss series, `(-l)ₗ (l + n - 2)ₗ / (((n - 1)/2)ₗ l!)`, is nonzero
for `n ≥ 2`. -/
private theorem coeff_zonalSeries_self_ne_zero {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalSeries n l).coeff l ≠ 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [coeff_zonalSeries]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (inv_ne_zero ?_)
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr l.factorial_ne_zero)
  · intro h
    obtain ⟨j, hj, he⟩ := (ascPochhammer_eval_eq_zero_iff ..).mp h
    rw [neg_neg, Nat.cast_inj] at he
    omega
  · intro h
    obtain ⟨j, hj, he⟩ := (ascPochhammer_eval_eq_zero_iff ..).mp h
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    have : ((l : ℝ) + j) = 0 := by linarith
    norm_cast at this
    omega
  · intro h
    obtain ⟨j, -, he⟩ := (ascPochhammer_eval_eq_zero_iff ..).mp h
    exact natCast_ne_neg_lowerParameter hn j (by linarith)

/-- For `n ≥ 2` the Gauss series has degree `l`. -/
private theorem natDegree_zonalSeries {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalSeries n l).natDegree = l := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (coeff_zonalSeries_self_ne_zero hn l)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_zonalSeries, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_neg_natCast_of_lt (by exact_mod_cast hk)]
  simp

/-- The reflection `s ↦ 1 - s` multiplies the Gauss series by `(-1)ˡ`. -/
private theorem zonalSeries_comp_one_sub_X {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalSeries n l).comp (1 - X) = (-1) ^ l * zonalSeries n l := by
  set q := zonalSeries n l
  have hpar : (-l : ℝ) + ((l : ℝ) + n - 2) + 1 = 2 * (((n : ℝ) - 1) / 2) := by ring
  have hr := gaussEquation_comp_one_sub_X hpar q
  rw [gaussEquation_zonalSeries hn, zero_comp] at hr
  have hcoeff (k : ℕ) : (q.comp (1 - X)).coeff k = (q.comp (1 - X)).coeff 0 * q.coeff k := by
    rw [coeff_eq_coeff_zero_mul_of_gaussEquation (natCast_ne_neg_lowerParameter hn) hr,
      coeff_zonalSeries]
  -- compare the coefficients of `sˡ`: the reflection multiplies the leading one by `(-1)ˡ`
  have hlead : (q.comp (1 - X)).coeff l = q.coeff l * (-1) ^ l := by
    have h1 : (1 - X : ℝ[X]) = C (-1) * X + C 1 := by
      rw [map_neg, map_one]
      ring
    have h := coeff_comp_degree_mul_degree (p := q) (q := 1 - X)
      (by rw [h1, natDegree_linear (by norm_num)]; norm_num)
    rwa [h1, natDegree_linear (by norm_num), leadingCoeff_linear (by norm_num), mul_one,
      natDegree_zonalSeries hn, ← h1, leadingCoeff, natDegree_zonalSeries hn] at h
  have h0 : (q.comp (1 - X)).coeff 0 = (-1) ^ l := by
    have := hcoeff l
    rw [hlead, mul_comm] at this
    exact (mul_right_cancel₀ (coeff_zonalSeries_self_ne_zero hn l) this).symm
  ext k
  rw [show ((-1 : ℝ[X]) ^ l) = C ((-1) ^ l) by simp, coeff_C_mul, hcoeff, h0]

/-! ### Parity and degree -/

/-- The substitution `s = (1 - t)/2` as a linear polynomial. -/
private theorem half_mul_one_sub_X :
    (C (1 / 2) * (1 - X) : ℝ[X]) = C (-(1 / 2)) * X + C (1 / 2) := by
  rw [map_neg]
  ring

/-- **Parity.** `ω_{n,l}(-t) = (-1)ˡ ω_{n,l}(t)` for `n ≥ 2`. -/
theorem zonalPolynomial_comp_neg {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalPolynomial n l).comp (-X) = (-1) ^ l * zonalPolynomial n l := by
  -- `t ↦ -t` is `s ↦ 1 - s` in the variable `s = (1 - t)/2`
  have hs : (C (1 / 2) * (1 - X) : ℝ[X]).comp (-X) =
      (1 - X : ℝ[X]).comp (C (1 / 2) * (1 - X)) := by
    have h : (C (1 / 2) : ℝ[X]) * 2 = 1 := by
      rw [← map_ofNat C 2, ← C_mul]
      norm_num
    simp only [mul_comp, C_comp, sub_comp, one_comp, X_comp]
    linear_combination h
  rw [zonalPolynomial_eq_comp, comp_assoc, hs, ← comp_assoc, zonalSeries_comp_one_sub_X hn,
    mul_comp, ← zonalPolynomial_eq_comp]
  simp

/-- `ω_{n,l}(-1) = (-1)ˡ` for `n ≥ 2`. -/
theorem zonalPolynomial_eval_neg_one {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalPolynomial n l).eval (-1) = (-1) ^ l := by
  simpa using congrArg (eval 1) (zonalPolynomial_comp_neg hn l)

/-- **Degree.** `ω_{n,l}` has degree `l` for `n ≥ 2`. -/
theorem natDegree_zonalPolynomial {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalPolynomial n l).natDegree = l := by
  rw [zonalPolynomial_eq_comp, natDegree_comp, natDegree_zonalSeries hn, half_mul_one_sub_X,
    natDegree_linear (by norm_num), mul_one]

/-! ### The hypergeometric form and the special dimensions -/

/-- **Hypergeometric form.** Over `ℝ` or `ℂ`,
`ω_{n,l}(t) = ₂F₁(-l, l + n - 2; (n - 1)/2; (1 - t)/2)` for every `t` and every `n`. -/
theorem eval_map_zonalPolynomial {𝕂 : Type*} [RCLike 𝕂] (n l : ℕ) (t : 𝕂) :
    ((zonalPolynomial n l).map (algebraMap ℝ 𝕂)).eval t =
      ₂F₁ (-l : 𝕂) ((l : 𝕂) + n - 2) (((n : 𝕂) - 1) / 2) ((1 - t) / 2) := by
  -- the rising factorials commute with the embedding of `ℝ` in `𝕂`
  have hpoch (k : ℕ) (r : ℝ) :
      algebraMap ℝ 𝕂 ((ascPochhammer ℝ k).eval r) =
        (ascPochhammer 𝕂 k).eval (algebraMap ℝ 𝕂 r) := by
    rw [← eval₂_at_apply, ← eval_map, ascPochhammer_map]
  rw [ordinaryHypergeometric_neg_nat_eq_sum, zonalPolynomial_eq_comp, zonalSeries, map_comp,
    eval_comp, Polynomial.map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, eval_mul, eval_C, eval_pow,
    eval_X, Polynomial.map_sub, Polynomial.map_one, eval_sub, eval_one, smul_eq_mul,
    ordinaryHypergeometricCoefficient, map_mul, map_inv₀, map_natCast,
    hpoch, map_neg, map_add, map_sub, map_div₀, map_ofNat, map_one]
  ring

/-- **`n = 2`: Chebyshev.** `ω_{2,l} = T_l`. -/
theorem zonalPolynomial_two (l : ℕ) : zonalPolynomial 2 l = Chebyshev.T ℝ l := by
  refine map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (Polynomial.funext fun t ↦ ?_)
  rw [eval_map_zonalPolynomial, Chebyshev.map_T, chebyshevT_eq_ordinaryHypergeometric]
  congr 2 <;> push_cast <;> ring

/-- **`n = 3`: Legendre.** `ω_{3,l} = P_l = P_l^{(0,0)}`. -/
theorem zonalPolynomial_three (l : ℕ) : zonalPolynomial 3 l = jacobi (0 : ℝ) 0 l := by
  rw [jacobi_zero_zero_eq_shiftedLegendre_comp]
  refine map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (Polynomial.funext fun t ↦ ?_)
  rw [eval_map_zonalPolynomial, map_comp, map_map, eval_comp,
    show (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from RingHom.ext_int _ _,
    shiftedLegendre_eval_eq_ordinaryHypergeometric]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_sub, Polynomial.map_one, map_X, eval_mul,
    eval_C, eval_sub, eval_one, eval_X, map_div₀, map_one, map_ofNat]
  congr 1 <;> push_cast <;> ring

/-- **`n = 4`: Chebyshev of the second kind.** `(l + 1) ω_{4,l} = U_l`. -/
theorem zonalPolynomial_four (l : ℕ) :
    C ((l : ℝ) + 1) * zonalPolynomial 4 l = Chebyshev.U ℝ l := by
  refine map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (Polynomial.funext fun t ↦ ?_)
  rw [Polynomial.map_mul, eval_mul, eval_map_zonalPolynomial, Chebyshev.map_U,
    chebyshevU_eq_ordinaryHypergeometric, Polynomial.map_C, eval_C]
  congr 1
  · simp
  · congr 2 <;> push_cast <;> ring

end TauCeti
