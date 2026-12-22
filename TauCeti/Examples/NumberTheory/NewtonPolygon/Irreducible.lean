/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.Eisenstein
public import TauCeti.NumberTheory.Padics.LogGauge
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# What Newton polygons do not decide about irreducibility

Two worked checks on the limits of the Newton polygon irreducibility criteria.

* **The degree bound in Eisenstein's criterion.** Over a local ring `R`, the constant polynomial
  `1` satisfies Mathlib's `Polynomial.IsEisensteinAt` at the maximal ideal: its leading
  coefficient `1` is not in the maximal ideal, there is no coefficient below its degree `0`, and
  `1` does not lie in the square of the maximal ideal. Yet `1` is a unit, so it is not
  irreducible, and its Newton polygon is the single point `(0, 0)`. So the positive-degree
  hypothesis of `Polynomial.IsEisensteinAt.irreducible_map` cannot be dropped.
* **Equal polygons, different factorisations.** Over `ℚ_[3]`, with the valuation
  `TauCeti.padicRealValuation 3` normalised by `v(3) = 1`, the polynomials `X ^ 2 - 9` and
  `X ^ 2 - 18` have the same coefficient heights `2, ⊤, 0`, hence the same Newton polygon: the
  segment of slope `-1` from `(0, 2)` to `(2, 0)`. The slope `-1` has multiplicity `2` and
  denominator `1`, so the criterion bounds the number of irreducible factors by `2` and decides
  nothing. Indeed `X ^ 2 - 9 = (X - 3) (X + 3)` is reducible, while `X ^ 2 - 18` is irreducible:
  a root `x` would give the `3`-adic integer `x / 3` with square `2`, but `2` is not a square
  modulo `3`.

## References

* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter II, §6.
* K. S. Kedlaya, [*Newton polygons*](https://kskedlaya.org/18.787/newton-poly.pdf),
  MIT 18.787, fall 2007, §5.
-/

public section

open Polynomial TauCeti IsLocalRing

namespace TauCeti.NewtonPolygonIrreducibleExample

/-! ### The constant `1` is Eisenstein -/

section One

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- **The constant `1` is Eisenstein.** Over a local ring, the polynomial `1` satisfies
`Polynomial.IsEisensteinAt` at the maximal ideal, although it is a unit and so not irreducible.
The positive-degree hypothesis of `Polynomial.IsEisensteinAt.irreducible_map` is therefore
needed. -/
theorem isEisensteinAt_one : (1 : R[X]).IsEisensteinAt (maximalIdeal R) :=
  monic_one.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal R).ne_top
    (fun hn => by simp at hn) fun h => (maximalIdeal.isMaximal R).ne_top <|
      (Ideal.eq_top_iff_one _).mpr (Ideal.pow_le_self two_ne_zero (by simpa using h))

end One

/-! ### `X ^ 2 - 9` and `X ^ 2 - 18` over `ℚ_[3]` -/

section Triadic

/-- `3` has valuation `1` in `ℚ_[3]`. -/
private theorem padicRealValuation_three : padicRealValuation 3 (3 : ℚ_[3]) = 1 := by
  simpa using padicRealValuation_p (p := 3)

/-- `2` is a unit of valuation `0` in `ℚ_[3]`: it is `3 - 1`, a sum of terms of valuations `1`
and `0`. -/
private theorem padicRealValuation_two : padicRealValuation 3 (2 : ℚ_[3]) = 0 := by
  rw [show (2 : ℚ_[3]) = 3 + -1 by norm_num,
    AddValuation.map_add_of_distinct_val _ (by simp [padicRealValuation_three]),
    padicRealValuation_three]
  simp

/-- `9` has valuation `2` in `ℚ_[3]`. -/
private theorem padicRealValuation_nine : padicRealValuation 3 (9 : ℚ_[3]) = 2 := by
  rw [show (9 : ℚ_[3]) = 3 * 3 by norm_num, AddValuation.map_mul, padicRealValuation_three]
  norm_num

/-- `18` has valuation `2` in `ℚ_[3]`. -/
private theorem padicRealValuation_eighteen : padicRealValuation 3 (18 : ℚ_[3]) = 2 := by
  rw [show (18 : ℚ_[3]) = 2 * 9 by norm_num, AddValuation.map_mul, padicRealValuation_two,
    padicRealValuation_nine, zero_add]

/-- Over `ℚ_[3]`, `X ^ 2 - 9` has the single slope `-1`, with multiplicity `2`. -/
theorem newtonSlopes_X_sq_sub_nine :
    (X ^ 2 - C 9 : ℚ_[3][X]).newtonSlopes (padicRealValuation 3) = Multiset.replicate 2 (-1) := by
  rw [newtonSlopes_X_pow_sub_C _ 2 (by simp [padicRealValuation_nine]), padicRealValuation_nine]
  norm_num

/-- **Equal polygons.** Over `ℚ_[3]`, `X ^ 2 - 18` and `X ^ 2 - 9` have the same Newton polygon,
because their coefficients have the same valuations. -/
theorem newtonPolygon_X_sq_sub_eighteen_eq_newtonPolygon_X_sq_sub_nine :
    (X ^ 2 - C 18 : ℚ_[3][X]).newtonPolygon (padicRealValuation 3) =
      (X ^ 2 - C 9 : ℚ_[3][X]).newtonPolygon (padicRealValuation 3) := by
  rw [newtonPolygon_def, newtonPolygon_def]
  congr 1
  funext n
  rcases n with _ | _ | _ | n <;>
    simp [coeff_X_pow, coeff_C, padicRealValuation_nine, padicRealValuation_eighteen]

/-- Over `ℚ_[3]`, `X ^ 2 - 18` has the single slope `-1`, with multiplicity `2`, like
`X ^ 2 - 9`. -/
theorem newtonSlopes_X_sq_sub_eighteen :
    (X ^ 2 - C 18 : ℚ_[3][X]).newtonSlopes (padicRealValuation 3) =
      Multiset.replicate 2 (-1) := by
  rw [newtonSlopes_X_pow_sub_C _ 2 (by simp [padicRealValuation_eighteen]),
    padicRealValuation_eighteen]
  norm_num

/-- **`X ^ 2 - 9` is reducible over `ℚ_[3]`**: it has the root `3`. -/
theorem not_irreducible_X_sq_sub_nine : ¬Irreducible (X ^ 2 - C 9 : ℚ_[3][X]) := fun h => by
  have h1 := degree_eq_one_of_irreducible_of_root h (x := 3) (by norm_num)
  rw [degree_X_pow_sub_C (by norm_num)] at h1
  norm_num at h1

/-- **`X ^ 2 - 18` is irreducible over `ℚ_[3]`.** A root `x` has `‖x‖ ≤ 1 / 3`, so `x / 3` is a
`3`-adic integer whose square is `2`; reducing modulo `3` contradicts that `2` is not a square
in `ZMod 3`. -/
theorem irreducible_X_sq_sub_eighteen : Irreducible (X ^ 2 - C 18 : ℚ_[3][X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp) fun x hx => ?_
  replace hx : x ^ 2 = 18 := by simpa [sub_eq_zero] using hx
  have h3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by simpa using Padic.norm_p (p := 3)
  have hnorm : ‖x / 3‖ ≤ 1 := by
    have h18 : ‖(18 : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ ^ 2 := by
      rw [show (18 : ℚ_[3]) = 2 * 3 ^ 2 by norm_num, norm_mul, norm_pow, h3]
      exact mul_le_of_le_one_left (by positivity) (by simpa using Padic.norm_int_le_one 2)
    rw [← hx, norm_pow] at h18
    rw [norm_div, h3, div_le_one (by norm_num)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp h18
  -- `ℤ_[3]` is by definition the subring `PadicInt.subring 3`, so the coercion of `⟨a, h⟩`
  -- is `a` by `rfl`.
  obtain ⟨y, hy3⟩ : ∃ y : ℤ_[3], (y : ℚ_[3]) = x / 3 :=
    ⟨⟨x / 3, (PadicInt.mem_subring_iff 3).mpr hnorm⟩, rfl⟩
  have hy : y ^ 2 = ((2 : ℕ) : ℤ_[3]) := PadicInt.ext <| by
    rw [PadicInt.coe_pow, PadicInt.coe_natCast, hy3, div_pow, hx]
    norm_num
  have hz := congrArg PadicInt.toZMod hy
  rw [map_pow, map_natCast] at hz
  revert hz
  generalize PadicInt.toZMod y = z
  revert z
  decide

end Triadic

end TauCeti.NewtonPolygonIrreducibleExample
