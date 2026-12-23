/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
public import TauCeti.FieldTheory.RatFunc.Basic
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# Residue norms at zero and infinity for split divisors

For centres `t i ≠ 0` with integer multiplicities `x i`, let `d = ∑ i, x i`.
The divisor of the product of `(X - t i) ^ x i` is computed in
`TauCeti.Divisor.principal_prod_polyUnit_X_sub_C_zpow`.

## Main result

* `TauCeti.Divisor.normResidueOrOne_div_normResidueOrOne_of_principal_eq` computes
  the ratio of the residue norm of `f / X ^ d` at infinity to that of `f` at zero
  for any function with this divisor. It equals the product of `(-1/t i) ^ x i`.

This supplies the rational-function calculation for the toric period formula.
Identifying a geometric restriction with these two expressions is a separate step.
-/

public noncomputable section

open Polynomial

namespace TauCeti

open AlgebraicGeometry

variable {k ι : Type*} [Field k]

namespace Divisor

local notation "O" => Place.adicOfIrreducible (irreducible_X (R := k))
local notation "I∞" => Place.infty k
local notation "z" => RatFunc.polyUnit (X : k[X]) X_ne_zero

variable (s : Finset ι) (t : ι → kˣ) (x : ι → ℤ)

local notation "L" => fun a : kˣ ↦ RatFunc.polyUnit (X - C a.val) (X_sub_C_ne_zero _)

private theorem ord_factor (a : kˣ) : (O).ord ((L) a) = 0 := by
  rw [RatFunc.coe_polyUnit]
  apply Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd
  simp [X_dvd_iff]

private theorem norm_factor (a : kˣ) : (O).normResidueOrOne ((L) a) = -a := by
  apply Units.ext
  have h : ¬ X ∣ X - C a.val := by simp [X_dvd_iff]
  rw [Place.coe_normResidueOrOne_adicOfIrreducible_X_polyUnit h]
  simp

/-- For the indicated principal divisor, the residue norm of `f / X ^ (∑ i ∈ s, x i)`
at infinity divided by that of `f` at zero is `∏ i ∈ s, (-(t i)⁻¹) ^ x i`. -/
theorem normResidueOrOne_div_normResidueOrOne_of_principal_eq {f : (RatFunc k)ˣ}
    (hf : principal (IsFunctionField.ratFunc k) f =
      (∑ i ∈ s, x i • WeilDivisor.ofPoint
        (Place.adicOfIrreducible (irreducible_X_sub_C (t i).val))) -
      (∑ i ∈ s, x i) • WeilDivisor.ofPoint (I∞)) :
    (I∞).normResidueOrOne (f / (z) ^ (∑ i ∈ s, x i)) /
      (O).normResidueOrOne f = ∏ i ∈ s, (-(t i)⁻¹) ^ x i := by
  obtain ⟨c, hc⟩ := exists_units_algebraMap_mul_of_principal_eq (IsFunctionField.ratFunc k)
    ((I∞).isIntegrallyClosedIn_of_degree_eq_one (Place.degree_infty k))
    (hf.trans (principal_prod_polyUnit_X_sub_C_zpow s (fun i ↦ (t i).val) x).symm)
  have he : f = Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c *
      ∏ i ∈ s, (L) (t i) ^ x i := Units.ext hc
  rw [he, mul_div_assoc, ← Finset.prod_zpow_eq_zpow_sum, ← Finset.prod_div_distrib]
  simp_rw [← div_zpow]
  have hi (a : kˣ) := Place.ord_infty_polyUnit_div_polyUnit_eq_zero_and_normResidueOrOne_eq_one
    (monic_X_sub_C a.val) monic_X (by simp)
  rw [Place.normResidueOrOne_map_algebraMap_mul_prod_zpow (I∞) s
      (fun i ↦ (L) (t i) / (z)) x (fun i _ ↦ (hi (t i)).1) c,
    Place.normResidueOrOne_map_algebraMap_mul_prod_zpow (O) s
      (fun i ↦ (L) (t i)) x (fun i _ ↦ ord_factor _) c,
    Place.degree_infty, Place.degree_adicOfIrreducible, natDegree_X, mul_div_mul_left_eq_div]
  simp [fun a ↦ (hi a).2, norm_factor, ← Finset.prod_inv_distrib, ← inv_zpow]

end Divisor
end TauCeti
