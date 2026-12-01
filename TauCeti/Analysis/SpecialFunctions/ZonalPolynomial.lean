/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussPolynomial
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChebyshevLegendre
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
* `TauCeti.zonalPolynomial_eq_comp`: `ω_{n,l}` is the terminating Gauss series
  `TauCeti.ordinaryHypergeometricPolynomial l (l + n - 2) ((n - 1)/2)` composed with
  `s = (1 - t)/2`.
* `TauCeti.zonalPolynomial_eval_eq_ordinaryHypergeometric`:
  `ω_{n,l}(t) = ₂F₁(-l, l + n - 2; (n - 1)/2; (1 - t)/2)`, over `ℝ` or `ℂ`.
* `TauCeti.zonalPolynomial_comp_neg`: the parity `ω_{n,l}(-t) = (-1)ˡ ω_{n,l}(t)` for `n ≥ 2`.
* `TauCeti.zonalPolynomial_eval_neg_one`: `ω_{n,l}(-1) = (-1)ˡ` for `n ≥ 2`.
* `TauCeti.natDegree_zonalPolynomial`: `ω_{n,l}` has degree `l` for `n ≥ 2`.
* `TauCeti.zonalPolynomial_two`, `TauCeti.zonalPolynomial_three`,
  `TauCeti.zonalPolynomial_four`: `ω_{2,l} = T_l`, `ω_{3,l} = P_l^{(0,0)}` and
  `(l + 1) ω_{4,l} = U_l`.

## Implementation notes

In the variable `s = (1 - t)/2` the zonal polynomial is the terminating Gauss series, which solves
Gauss's hypergeometric equation with `a + b + 1 = 2c`. This equation is invariant under
`s ↦ 1 - s`, which is `t ↦ -t`, so the reflection of the series multiplies it by `(-1)ˡ`
(`TauCeti.ordinaryHypergeometricPolynomial_comp_one_sub_X`). The three special cases
compare the hypergeometric form with the terminating series of the Chebyshev and Legendre
polynomials (`TauCeti.chebyshevT_eq_ordinaryHypergeometric`,
`TauCeti.chebyshevU_eq_ordinaryHypergeometric`,
`TauCeti.shiftedLegendre_eval_eq_ordinaryHypergeometric`).

The definition, `TauCeti.zonalPolynomial_def`, `TauCeti.zonalPolynomial_zero_right`,
`TauCeti.zonalPolynomial_eval_one` and `TauCeti.zonalPolynomial_one_right` are adapted from
lean-SFVK (<https://github.com/bjbraams/lean-SFVK>), file `SFVK/Spheres/Basic/Zonal.lean`
(`SFVK.Spheres.zonalPolynomial` and its lemmas); its proofs of the other results go through
lean-DLMF's Gegenbauer polynomials and are not used here.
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

/-- The zonal polynomial is the terminating Gauss series `₂F₁(-l, l + n - 2; (n - 1)/2; s)`
(`TauCeti.ordinaryHypergeometricPolynomial`) composed with `s = (1 - t)/2`. -/
theorem zonalPolynomial_eq_comp (n l : ℕ) :
    zonalPolynomial n l = (ordinaryHypergeometricPolynomial l ((l : ℝ) + n - 2)
      (((n : ℝ) - 1) / 2)).comp (C (1 / 2) * (1 - X)) := by
  simp only [zonalPolynomial_def, ordinaryHypergeometricPolynomial_def, sum_comp, mul_comp,
    C_comp, X_pow_comp, ordinaryHypergeometricCoefficient_eq_div]

/-- For `n ≥ 2` the lower parameter `(n - 1)/2` is positive, so it is not a nonpositive
integer. -/
private theorem natCast_ne_neg_lowerParameter {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (k : ℝ) ≠ -(((n : ℝ) - 1) / 2) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  intro h
  linarith

/-- For `n ≥ 2` the upper parameter `l + n - 2` is not one of `0, -1, …, -(l - 1)`. -/
private theorem natCast_ne_neg_upperParameter {n l : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj : j < l) :
    (j : ℝ) ≠ -((l : ℝ) + n - 2) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (j : ℝ) + 1 ≤ l := by exact_mod_cast hj
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  intro h
  linarith

/-! ### Parity and degree -/

/-- **Parity.** `ω_{n,l}(-t) = (-1)ˡ ω_{n,l}(t)` for `n ≥ 2`. -/
theorem zonalPolynomial_comp_neg {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalPolynomial n l).comp (-X) = (-1) ^ l * zonalPolynomial n l := by
  -- `t ↦ -t` is `s ↦ 1 - s` in the variable `s = (1 - t)/2`
  have hs : (C (1 / 2) * (1 - X) : ℝ[X]).comp (-X) =
      (1 - X : ℝ[X]).comp (C (1 / 2) * (1 - X)) := by
    have h : (C (1 / 2) : ℝ[X]) * 2 = 1 := by
      rw [← C_ofNat, ← C_mul]
      norm_num
    simp only [mul_comp, C_comp, sub_comp, one_comp, X_comp]
    linear_combination h
  have hpar : (-l : ℝ) + ((l : ℝ) + n - 2) + 1 = 2 * (((n : ℝ) - 1) / 2) := by ring
  rw [zonalPolynomial_eq_comp, comp_assoc, hs, ← comp_assoc,
    ordinaryHypergeometricPolynomial_comp_one_sub_X hpar (natCast_ne_neg_upperParameter hn)
      (natCast_ne_neg_lowerParameter hn), mul_comp, ← zonalPolynomial_eq_comp]
  simp

/-- `ω_{n,l}(-1) = (-1)ˡ` for `n ≥ 2`. -/
theorem zonalPolynomial_eval_neg_one {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalPolynomial n l).eval (-1) = (-1) ^ l := by
  simpa using congrArg (eval 1) (zonalPolynomial_comp_neg hn l)

/-- **Degree.** `ω_{n,l}` has degree `l` for `n ≥ 2`. -/
theorem natDegree_zonalPolynomial {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalPolynomial n l).natDegree = l := by
  rw [zonalPolynomial_eq_comp, natDegree_comp,
    natDegree_ordinaryHypergeometricPolynomial (natCast_ne_neg_upperParameter hn)
      fun j _ ↦ natCast_ne_neg_lowerParameter hn j,
    natDegree_C_mul (by norm_num), natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X,
    mul_one]

/-! ### The hypergeometric form and the special dimensions -/

/-- **Hypergeometric form.** Over `ℝ` or `ℂ`,
`ω_{n,l}(t) = ₂F₁(-l, l + n - 2; (n - 1)/2; (1 - t)/2)` for every `t` and every `n`. -/
theorem zonalPolynomial_eval_eq_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] (n l : ℕ) (t : 𝕂) :
    ((zonalPolynomial n l).map (algebraMap ℝ 𝕂)).eval t =
      ₂F₁ (-l : 𝕂) ((l : 𝕂) + n - 2) (((n : 𝕂) - 1) / 2) ((1 - t) / 2) := by
  -- the rising factorials commute with the embedding of `ℝ` in `𝕂`
  have hpoch (k : ℕ) (r : ℝ) :
      algebraMap ℝ 𝕂 ((ascPochhammer ℝ k).eval r) =
        (ascPochhammer 𝕂 k).eval (algebraMap ℝ 𝕂 r) := by
    rw [← eval₂_at_apply, ← eval_map, ascPochhammer_map]
  rw [ordinaryHypergeometric_neg_nat_eq_sum, zonalPolynomial_eq_comp,
    ordinaryHypergeometricPolynomial_def, map_comp,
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
  rw [zonalPolynomial_eval_eq_ordinaryHypergeometric, Chebyshev.map_T,
    chebyshevT_eq_ordinaryHypergeometric]
  congr 2 <;> push_cast <;> ring

/-- **`n = 3`: Legendre.** `ω_{3,l} = P_l = P_l^{(0,0)}`. -/
theorem zonalPolynomial_three (l : ℕ) : zonalPolynomial 3 l = jacobi (0 : ℝ) 0 l := by
  rw [jacobi_zero_zero_eq_shiftedLegendre_comp]
  refine map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (Polynomial.funext fun t ↦ ?_)
  rw [zonalPolynomial_eval_eq_ordinaryHypergeometric, map_comp, map_map, eval_comp,
    show (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from RingHom.ext_int _ _,
    shiftedLegendre_eval_eq_ordinaryHypergeometric]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_sub, Polynomial.map_one, map_X, eval_mul,
    eval_C, eval_sub, eval_one, eval_X, map_div₀, map_one, map_ofNat]
  congr 1 <;> push_cast <;> ring

/-- **`n = 4`: Chebyshev of the second kind.** `(l + 1) ω_{4,l} = U_l`. -/
theorem zonalPolynomial_four (l : ℕ) :
    C ((l : ℝ) + 1) * zonalPolynomial 4 l = Chebyshev.U ℝ l := by
  refine map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (Polynomial.funext fun t ↦ ?_)
  rw [Polynomial.map_mul, eval_mul, zonalPolynomial_eval_eq_ordinaryHypergeometric, Chebyshev.map_U,
    chebyshevU_eq_ordinaryHypergeometric, Polynomial.map_C, eval_C]
  congr 1
  · simp
  · congr 2 <;> push_cast <;> ring

end TauCeti
