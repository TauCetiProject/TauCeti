/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Circle
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Finite products on the unit circle

The coercion `Circle → ℂ` is the monoid homomorphism `Circle.coeHom`, so it commutes with finite
products (`Circle.coe_prod`), next to Mathlib's `Circle.coe_mul`. Consequently, complex conjugation
inverts finite products of coercions of points on the unit circle (`Circle.starRingEnd_prod_coe`).
The exponential `Circle.exp` turns finite sums into finite products (`Circle.exp_sum`), and a
product of iterated integral powers of a single point on the circle collapses to one power
(`Circle.prod_zpow_zpow_coe`).
-/

public section

open ComplexConjugate

namespace Circle

/-- The coercion to `ℂ` of a finite product of points of the circle is the product of their
coercions. -/
@[simp, norm_cast]
theorem coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) :=
  map_prod coeHom f s

/-- Complex conjugation inverts a finite product of coercions of points on the unit circle. -/
theorem starRingEnd_prod_coe {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    conj (∏ i ∈ s, (f i : ℂ)) = (∏ i ∈ s, (f i : ℂ))⁻¹ := by
  rw [← coe_prod, ← coe_inv_eq_conj, coe_inv]

/-- `Circle.exp` turns a finite sum into the product of the exponentials. -/
theorem exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    exp (∑ i ∈ s, f i) = ∏ i ∈ s, exp (f i) :=
  map_sum Real.probChar.toAddMonoidHom f s

/-- A product of iterated integral powers of a point on the unit circle collapses to a single
power with exponent the sum of products of exponents. -/
theorem prod_zpow_zpow_coe {ι : Type*} (u : Finset ι) (s : Circle) (o v : ι → ℤ) :
    ∏ i ∈ u, ((s : ℂ) ^ o i) ^ v i = (s : ℂ) ^ ∑ i ∈ u, o i * v i := by
  simp only [← zpow_mul]
  exact Finset.prod_zpow_eq_zpow_sum_of_isUnit u (Circle.coe_ne_zero s).isUnit _

end Circle
