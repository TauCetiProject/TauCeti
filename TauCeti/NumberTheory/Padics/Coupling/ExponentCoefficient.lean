/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.RingTheory.PowerSeries.CongruencePart

/-!
# The unit coefficient in the normalized theta exponent

For the negative logarithm `g` of a theta series at an inert prime, the exponent
uses the part of `-g` in degrees congruent to `p + 1` modulo `p² - 1`. Dividing by
`a^(p+1)/p` cancels the rescaling by `a` at degree `p + 1` and compensates for
the factor of `p` in the second derivative. The remaining factor `p + 1` is a
p-adic unit. Thus when `g''` is a constant plus the translated Weierstrass
coordinate, the unit-coefficient test is exactly the one for that coordinate at
degree `p - 1`.

This calculation corresponds to `New.CMLattice.norm_coeff_exponentSeries_eq_one`
in `New/Derivatives/FormalGroup/Exponent.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

namespace PowerSeries

/-- The coefficient of degree `p + 1` in the normalized rescaling of the indicated
congruence part of `-g` has the same p-adic norm as the coefficient of degree `p - 1`
in the second derivative of `g`. The modulus is arbitrary because the projection
retains degree `p + 1`. No assumption on the norm of the nonzero rescaling factor is
needed. -/
theorem norm_coeff_smul_rescale_neg_congruencePart {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] (g : K⟦X⟧) (m : ℕ) {a : K} (ha : a ≠ 0) :
    ‖coeff (p + 1) (((p : K) / a ^ (p + 1)) • rescale a (congruencePart m (p + 1) (-g)))‖ =
      ‖coeff (p - 1) (derivative (derivative g))‖ := by
  have hp : (p - 1) + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
  have hunit : ‖(↑(p + 1) : K)‖ = 1 := by
    rw [TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_one_iff]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)
  have hcancel : (p : K) / a ^ (p + 1) * a ^ (p + 1) = p :=
    div_mul_cancel₀ _ (pow_ne_zero _ ha)
  rw [coeff_smul, smul_eq_mul, coeff_rescale,
    coeff_congruencePart_of_modEq (Nat.ModEq.refl _), map_neg, ← mul_assoc, hcancel]
  have hpCast : (↑(p - 1) : K) + 1 = p := by rw [← Nat.cast_succ, Nat.succ_eq_add_one, hp]
  rw [coeff_derivative, hp, hpCast, coeff_derivative, ← Nat.cast_succ]
  simpa only [norm_mul, norm_neg, hunit, mul_one] using
    mul_comm ‖(p : K)‖ ‖coeff (p + 1) g‖

end PowerSeries
