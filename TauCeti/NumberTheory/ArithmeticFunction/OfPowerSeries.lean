/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.LFunction

/-!
# Supports of the arithmetic functions of power series in `q^(-s)`

Mathlib's `ArithmeticFunction.ofPowerSeries q f` is the arithmetic function of the Dirichlet series
`f(q^(-s))` of a power series `f = ∑ cᵢ Xⁱ`: for `q > 1` it has the value `cᵢ` at `q^i` and `0`
off the powers of `q`. For `q ≤ 1` the powers of `q` are not distinct, and Mathlib sets it to the
function with value `c₀` at `1` and `0` elsewhere. In both cases `ofPowerSeries q f` is supported
on the powers of `q`, and for `q > 1` the map `ofPowerSeries q` is injective, since `cᵢ` is the
value at `q^i`.

## Main results

* `ArithmeticFunction.ofPowerSeries_of_le_one`: for `q ≤ 1`, `ofPowerSeries q f` is the function
  `algebraMap R _ c₀` with value `c₀` at `1` and `0` elsewhere.
* `ArithmeticFunction.support_ofPowerSeries_subset`: `ofPowerSeries q f` is supported on the
  powers of `q`.
* `ArithmeticFunction.ofPowerSeries_injective`: `ofPowerSeries q` is injective for `q > 1`.

## References

* T. M. Apostol, *Introduction to analytic number theory*, Chapter 11, for Dirichlet series and
  Euler products.
-/

public section

namespace ArithmeticFunction

variable {R : Type*} [CommSemiring R]

/-- For `q ≤ 1`, where the powers of `q` are not distinct, `ofPowerSeries q f` is `algebraMap R _`
of the constant coefficient `c₀` of `f`: the arithmetic function with value `c₀` at `1` and `0`
elsewhere. -/
theorem ofPowerSeries_of_le_one {q : ℕ} (hq : q ≤ 1) (f : PowerSeries R) :
    ofPowerSeries q f = algebraMap R (ArithmeticFunction R) f.constantCoeff := by
  simp [ofPowerSeries, not_lt.mpr hq]

/-- `ofPowerSeries q f` is supported on the powers of `q`: for `q > 1` it vanishes off them, and
for `q ≤ 1` it is supported at `1 = q^0`. -/
theorem support_ofPowerSeries_subset (q : ℕ) (f : PowerSeries R) :
    Function.support (ofPowerSeries q f) ⊆ Set.range (q ^ ·) := fun n hn ↦ by
  rcases lt_or_ge 1 q with hq | hq
  · by_contra h
    exact hn (by rw [ofPowerSeries_apply hq, Function.extend_apply' _ _ _ h, Pi.zero_apply])
  · refine ⟨0, by_contra fun h ↦ hn ?_⟩
    simp [ofPowerSeries_of_le_one hq, Algebra.algebraMap_eq_smul_one, one_apply_ne (Ne.symm h)]

/-- For `q > 1`, `ofPowerSeries q` is injective: the coefficient of `Xⁱ` is the value at `q^i`. -/
theorem ofPowerSeries_injective {q : ℕ} (hq : 1 < q) :
    Function.Injective (ofPowerSeries q : PowerSeries R →ₐ[R] ArithmeticFunction R) :=
  fun f g h ↦ PowerSeries.ext fun i ↦ by
    rw [← ofPowerSeries_apply_pow hq f i, ← ofPowerSeries_apply_pow hq g i, h]

end ArithmeticFunction
