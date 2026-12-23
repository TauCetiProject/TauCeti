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
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Residue norms at zero and infinity for split divisors

For centres `t i ≠ 0` with integer multiplicities `x i`, let `d = ∑ i, x i`.
The divisor of the product of `(X - t i) ^ x i` is computed in
`TauCeti.Divisor.principal_prod_polyUnit_X_sub_C_zpow`.

## Main results

* `prod_normResidueOrOne_div_normResidueOrOne_of_principal_eq` pairs the values
  at infinity and zero along a permutation of components.
* `TauCeti.Divisor.normResidueOrOne_div_normResidueOrOne_of_principal_eq` computes
  the ratio of the residue norm of `f / X ^ d` at infinity to that of `f` at zero
  for any function with this divisor. It equals the product of `(-1/t i) ^ x i`.

This supplies the rational-function calculation for the toric period formula.
Identifying a geometric restriction with these two expressions is a separate step.

## References

* M. Gross, P. Hacking and S. Keel, *Birational geometry of cluster algebras*,
  arXiv:1309.2573, proof of Theorem 5.5. We use `f` at zero and `f / X ^ d` at infinity
  for the signed gluing calculation, where `d` is the total multiplicity on the component.
-/

public noncomputable section

open Polynomial

namespace TauCeti

open AlgebraicGeometry

variable {k ι : Type*} [Field k]

namespace Divisor

variable (s : Finset ι) (t : ι → kˣ) (x : ι → ℤ)

private theorem ord_factor (a : kˣ) :
    (Place.adicOfIrreducible (irreducible_X (R := k))).ord
      (RatFunc.polyUnit (X - C a.val) (X_sub_C_ne_zero _)) = 0 := by
  rw [RatFunc.coe_polyUnit]
  apply Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd
  simp [X_dvd_iff]

private theorem norm_factor (a : kˣ) :
    (Place.adicOfIrreducible (irreducible_X (R := k))).normResidueOrOne
      (RatFunc.polyUnit (X - C a.val) (X_sub_C_ne_zero _)) = -a := by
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
      (∑ i ∈ s, x i) • WeilDivisor.ofPoint (Place.infty k)) :
    (Place.infty k).normResidueOrOne
        (f / RatFunc.polyUnit X X_ne_zero ^ (∑ i ∈ s, x i)) /
      (Place.adicOfIrreducible irreducible_X).normResidueOrOne f = ∏ i ∈ s, (-(t i)⁻¹) ^ x i := by
  obtain ⟨c, hc⟩ := exists_units_algebraMap_mul_of_principal_eq (IsFunctionField.ratFunc k)
    isIntegrallyClosedIn_ratFunc
    (hf.trans (principal_prod_polyUnit_X_sub_C_zpow s (fun i ↦ (t i).val) x).symm)
  have he : f = Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c *
      ∏ i ∈ s, RatFunc.polyUnit (X - C (t i).val) (X_sub_C_ne_zero _) ^ x i := Units.ext hc
  rw [he, mul_div_assoc, ← Finset.prod_zpow_eq_zpow_sum, ← Finset.prod_div_distrib]
  simp_rw [← div_zpow]
  have hi (a : kˣ) := Place.normResidueOrOne_infty_polyUnit_div_polyUnit_of_monic
    (monic_X_sub_C a.val) monic_X (by simp)
  rw [Place.normResidueOrOne_map_algebraMap_mul_prod_zpow (Place.infty k) s
      (fun i ↦ RatFunc.polyUnit (X - C (t i).val) (X_sub_C_ne_zero _) /
        RatFunc.polyUnit X X_ne_zero) x
      (fun i _ ↦ Place.ord_infty_polyUnit_div_polyUnit_eq_zero _ _ (by simp)) c,
    Place.normResidueOrOne_map_algebraMap_mul_prod_zpow (Place.adicOfIrreducible irreducible_X) s
      (fun i ↦ RatFunc.polyUnit (X - C (t i).val) (X_sub_C_ne_zero _)) x (fun i _ ↦ ord_factor _) c,
    Place.degree_infty, Place.degree_adicOfIrreducible, natDegree_X, mul_div_mul_left_eq_div]
  simp [hi, norm_factor, ← Finset.prod_inv_distrib, ← inv_zpow]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Let `j` assign each centre to a component. On component `a`, the divisor of `f a` is
the sum of the centres with their signed multiplicities minus the total multiplicity
times infinity. Divide by the corresponding power of `X` before evaluating at infinity.
The product of ratios of normalized residue norms is `∏ i ∈ s, (-(t i)⁻¹) ^ x i`.
For a boundary cycle the permutation sends a component to its successor. -/
theorem prod_normResidueOrOne_div_normResidueOrOne_of_principal_eq
    (s : Finset ι) (t : ι → kˣ) (x : ι → ℤ)
    (j : ι → α) (σ : Equiv.Perm α) (f : α → (RatFunc k)ˣ)
    (hf : ∀ a, principal (IsFunctionField.ratFunc k) (f a) =
      (∑ i ∈ s with j i = a, x i • WeilDivisor.ofPoint
        (Place.adicOfIrreducible (irreducible_X_sub_C (t i).val))) -
      (∑ i ∈ s with j i = a, x i) • WeilDivisor.ofPoint (Place.infty k)) :
    ∏ a, (Place.infty k).normResidueOrOne
        (f (σ a) / RatFunc.polyUnit X X_ne_zero ^ (∑ i ∈ s with j i = σ a, x i)) /
      (Place.adicOfIrreducible irreducible_X).normResidueOrOne (f a) =
        ∏ i ∈ s, (-(t i)⁻¹) ^ x i := by
  let g (a : α) := (Place.infty k).normResidueOrOne
    (f a / RatFunc.polyUnit X X_ne_zero ^ (∑ i ∈ s with j i = a, x i))
  rw [Finset.prod_div_distrib, Equiv.prod_comp σ g, ← Finset.prod_div_distrib,
    ← Finset.prod_fiberwise s j]
  exact Finset.prod_congr rfl fun a _ ↦
    normResidueOrOne_div_normResidueOrOne_of_principal_eq _ t x (hf a)

end Divisor
end TauCeti
