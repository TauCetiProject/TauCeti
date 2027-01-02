/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Uniform
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.PowerSeries.Geometric.Subst

/-!
# The uniform matroid Kazhdan–Lusztig generating function

Fix a corank `m`. For positive `d` the coefficient of `uᵈ` in `Φₘ(t,u)` is the Kazhdan–Lusztig
polynomial of the uniform matroid of rank `d` on `m + d` elements, evaluated at `t`. Starting
at rank one excludes the looped rank-zero matroids. The recursion over flats becomes

`Φₘ(t⁻¹, tu) = (t - 1)u / ((1 - (t - 1)u)(1 + u)ᵐ) + (1 - (t - 1)u)⁻ᵐ⁻¹ Φₘ(t, u / (1 - (t - 1)u))`.

Here `u` is the power series variable `PowerSeries.X`. We write `1 / (1 - a u)` as the
geometric series `PowerSeries.mk (a ^ ·)`, valid over any commutative ring by
`TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one`. In particular one can take
`t = LaurentPolynomial.T 1` over the integer Laurent polynomials.

## Main results

* `TauCeti.coeff_uniformKazhdanLusztigSeries` gives every coefficient, including degree zero.
* `TauCeti.rescale_uniformKazhdanLusztigSeries_invOf` is the formal functional equation.

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:1412.7408v2, Proposition 2.21, pp. 12–13.
-/

public section

namespace TauCeti

open Finset PowerSeries

variable {R : Type*}

section Series

variable [Ring R]

/-- The generating function `Φₘ(t,u)` of the uniform Kazhdan–Lusztig polynomials at fixed
corank `m`, indexed by positive ranks. -/
noncomputable def uniformKazhdanLusztigSeries (m : ℕ) (t : R) : R⟦X⟧ :=
  mk fun d ↦ if d = 0 then 0 else Polynomial.aeval t (uniformKazhdanLusztigPolynomial m d)

/-- The coefficient of rank `d` is `P_{m,d}(t)` for positive `d` and zero for `d = 0`. -/
@[simp] theorem coeff_uniformKazhdanLusztigSeries (m d : ℕ) (t : R) :
    coeff d (uniformKazhdanLusztigSeries m t) =
      if d = 0 then 0 else Polynomial.aeval t (uniformKazhdanLusztigPolynomial m d) := by
  rw [uniformKazhdanLusztigSeries, coeff_mk]

/-- The generating function has no constant term. -/
@[simp] theorem constantCoeff_uniformKazhdanLusztigSeries (m : ℕ) (t : R) :
    constantCoeff (uniformKazhdanLusztigSeries m t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_uniformKazhdanLusztigSeries, ite_eq_left rfl]

end Series

variable [CommRing R]

/-- The proper flats contribute a shifted binomial transform. The missing endpoint
`i = d` is exactly the zero constant coefficient of `Φₘ`. -/
private theorem coeff_uniformProperFlatTerm (m d : ℕ) (t : R) :
    coeff d (mk ((t - 1) ^ ·) ^ (m + 1) *
      (uniformKazhdanLusztigSeries m t).subst (X * mk ((t - 1) ^ ·) : R⟦X⟧)) =
      Polynomial.aeval t (∑ i ∈ range d, Polynomial.C ((m + d).choose i : ℤ) *
        ((Polynomial.X - 1) ^ i * uniformKazhdanLusztigPolynomial m (d - i))) := by
  rw [coeff_mk_pow_pow_succ_mul_subst_X_mul_mk_pow, sum_range_succ, map_sum]
  simp only [Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_uniformKazhdanLusztigSeries, zero_smul, add_zero]
  refine sum_congr rfl fun i hi ↦ ?_
  have hdi := Nat.sub_ne_zero_of_lt (mem_range.mp hi)
  simp only [coeff_uniformKazhdanLusztigSeries, ite_eq_right hdi, smul_eq_mul, map_mul, map_pow,
    map_sub, map_one, Polynomial.aeval_X, map_natCast]
  ring

/-- **The uniform Kazhdan–Lusztig functional equation** (Elias–Proudfoot–Wakefield,
Proposition 2.21). For invertible `t`, rescaling `Φₘ(t⁻¹,u)` by `t` gives the rational
characteristic term plus the weighted substitution of `u / (1 - (t - 1)u)` into `Φₘ(t,u)`. -/
theorem rescale_uniformKazhdanLusztigSeries_invOf (m : ℕ) (t : R) [Invertible t] :
    rescale t (uniformKazhdanLusztigSeries m (⅟t)) =
      mk ((-1 : R) ^ ·) ^ m * (C (t - 1) * X * mk ((t - 1) ^ ·)) +
        mk ((t - 1) ^ ·) ^ (m + 1) *
          (uniformKazhdanLusztigSeries m t).subst (X * mk ((t - 1) ^ ·) : R⟦X⟧) := by
  ext d
  rw [coeff_rescale, coeff_uniformKazhdanLusztigSeries, map_add,
    coeff_mk_pow_pow_mul_C_mul_X_mul_mk_pow, coeff_uniformProperFlatTerm]
  by_cases hd : d = 0
  · simp [hd]
  -- Reflection of the rank-d polynomial gives the rescaled coefficient.
  have hdeg : (uniformKazhdanLusztigPolynomial m d).natDegree ≤ d :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦
      coeff_uniformKazhdanLusztigPolynomial_eq_zero hd (by omega)
  have h := Polynomial.eval₂_reflect_mul_pow (algebraMap ℤ R) t d
    ((uniformKazhdanLusztigPolynomial m d).reflect d)
    (Polynomial.natDegree_reflect_le_of_natDegree_le hdeg)
  simp only [Polynomial.reflect_reflect, ← Polynomial.aeval_def] at h
  rw [ite_eq_right hd, mul_comm, h, reflect_uniformKazhdanLusztigPolynomial hd, map_add]
  -- Match the remaining geometric tail with the characteristic polynomial.
  refine congrArg (· + _) ?_
  rw [map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, map_neg, map_natCast,
    neg_neg, one_pow]
  ring

end TauCeti
