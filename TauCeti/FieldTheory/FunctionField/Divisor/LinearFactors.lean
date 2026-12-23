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
import TauCeti.FieldTheory.RatFunc.LeadingCoeff
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# Boundary values of products of linear factors

On a rational component with coordinate `X`, take the outgoing point at zero and the
incoming point at infinity. A degree `s` transition changes the frame at infinity by
`X ^ (-s)`. A collection of nonzero centres with signed multiplicities contributes
the product of the corresponding powers of `-1/t` to the ratio of the two values.
-/

public noncomputable section

open Polynomial

namespace TauCeti

open AlgebraicGeometry

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

namespace Divisor

open Additive

local notation "O" => Place.adicOfIrreducible (irreducible_X (R := k))
local notation "I∞" => Place.infty k
local notation "z" => Units.mk0 (_root_.RatFunc.X : RatFunc k) _root_.RatFunc.X_ne_zero

variable (s : Finset ι) (t : ι → kˣ) (x : ι → ℤ)

/-- The nonzero function `X - a` on the rational line. -/
def linearFactorUnit (a : kˣ) : (RatFunc k)ˣ :=
  RatFunc.polyUnit (X - C a.val) (irreducible_X_sub_C _).ne_zero

/-- Divisor of a product of linear factors with arbitrary signed multiplicities. -/
theorem principal_prod_linear :
    principal (IsFunctionField.ratFunc k) (∏ i ∈ s, linearFactorUnit (t i) ^ x i) =
      (∑ i ∈ s, x i • WeilDivisor.ofPoint
        (Place.adicOfIrreducible (irreducible_X_sub_C (t i).val))) -
      (∑ i ∈ s, x i) • WeilDivisor.ofPoint (I∞) := by
  rw [← principalHom_ofMul, ofMul_prod, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [principalHom_ofMul, principal_zpow, ← smul_sub]
  congr 1
  have he : linearFactorUnit (t i) =
      Units.mk0 (algebraMap k[X] (RatFunc k) (X - C (t i).val))
        (RatFunc.algebraMap_ne_zero (irreducible_X_sub_C _).ne_zero) :=
    Units.ext (RatFunc.coe_polyUnit _ _)
  rw [he]
  simpa only [natDegree_X_sub_C, one_nsmul] using
    principal_irreducible (irreducible_X_sub_C (t i).val)

private theorem ord_factor (a : kˣ) : (O).ord (linearFactorUnit a) = 0 := by
  rw [linearFactorUnit, RatFunc.coe_polyUnit]
  apply Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd
  simp [X_dvd_iff]

private theorem norm_factor (a : kˣ) : (O).normResidueOrOne (linearFactorUnit a) = -a := by
  apply Units.ext
  have h : ¬ X ∣ X - C a.val := by simp [X_dvd_iff]
  rw [linearFactorUnit, Place.coe_normResidueOrOne_polyUnit_at_zero h]
  simp

private theorem ord_infinity_factor (a : kˣ) :
    (I∞).ord ((linearFactorUnit a / (z) : (RatFunc k)ˣ) : RatFunc k) = 0 := by
  rw [Units.val_div_eq_div_val, Place.ord_div _ (Units.ne_zero _) (Units.ne_zero _),
    linearFactorUnit, RatFunc.coe_polyUnit, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    Place.ord_infty_X_sub_C, Units.val_mk0, Place.ord_infty, RatFunc.intDegree_X, sub_self]

private theorem infinity_factor (a : kˣ) :
    (I∞).normResidueOrOne (linearFactorUnit a / (z)) = 1 := by
  apply Units.ext
  have h := ord_infinity_factor a
  rw [Place.ord_infty, neg_eq_zero] at h
  rw [Place.coe_normResidueOrOne_infty h, ← RatFunc.leadingCoeffHom_apply,
    Units.val_div_eq_div_val, map_div₀, linearFactorUnit, RatFunc.coe_polyUnit,
    RatFunc.leadingCoeffHom_algebraMap, Units.val_mk0, RatFunc.leadingCoeffHom_X,
    (monic_X_sub_C _).leadingCoeff, div_one, Units.val_one]

private theorem norm_prod_zpow (P : Place k F) (u : ι → Fˣ)
    (hu : ∀ i ∈ s, P.ord (u i) = 0) (c : kˣ) (hd : P.degree = 1) :
    P.normResidueOrOne (Units.map (algebraMap k F : k →* F) c * ∏ i ∈ s, u i ^ x i) =
      c * ∏ i ∈ s, P.normResidueOrOne (u i) ^ x i := by
  have h : ∀ i ∈ s, P.ord ((u i ^ x i : Fˣ) : F) = 0 := by
    intro i hi
    rw [Units.val_zpow_eq_zpow_val, Place.ord_zpow, hu i hi, mul_zero]
  rw [Place.normResidueOrOne_mul (by simp), Place.normResidueOrOne_map_algebraMap, hd,
    pow_one, Place.normResidueOrOne_prod P s _ h]
  · simp_rw [Place.normResidueOrOne_zpow]
  · rw [Units.coe_prod, Place.ord_prod _ _ (fun i _ ↦ (u i ^ x i).ne_zero)]
    exact Finset.sum_eq_zero h

/-- The ratio of the incoming and outgoing values is determined by the divisor.
The frame at infinity divides by the signed degree power of the coordinate. -/
theorem normResidueOrOne_div_of_principal_linear {f : (RatFunc k)ˣ}
    (hf : principal (IsFunctionField.ratFunc k) f =
      (∑ i ∈ s, x i • WeilDivisor.ofPoint
        (Place.adicOfIrreducible (irreducible_X_sub_C (t i).val))) -
      (∑ i ∈ s, x i) • WeilDivisor.ofPoint (I∞)) :
    (I∞).normResidueOrOne (f / (z) ^ (∑ i ∈ s, x i)) /
      (O).normResidueOrOne f = ∏ i ∈ s, (-(t i)⁻¹) ^ x i := by
  obtain ⟨c, hc⟩ := exists_units_algebraMap_mul_of_principal_eq (IsFunctionField.ratFunc k)
    ((I∞).isIntegrallyClosedIn_of_degree_eq_one (Place.degree_infty k))
    (hf.trans (principal_prod_linear s t x).symm)
  have he : f = Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c *
      ∏ i ∈ s, linearFactorUnit (t i) ^ x i := Units.ext hc
  rw [he, mul_div_assoc, ← Finset.prod_zpow_eq_zpow_sum, ← Finset.prod_div_distrib]
  simp_rw [← div_zpow]
  rw [norm_prod_zpow s x (I∞) (fun i ↦ linearFactorUnit (t i) / (z))
      (fun i _ ↦ ord_infinity_factor _) c (Place.degree_infty k),
    norm_prod_zpow s x (O) (fun i ↦ linearFactorUnit (t i))
      (fun i _ ↦ ord_factor _) c (by rw [Place.degree_adicOfIrreducible, natDegree_X]),
    mul_div_mul_left_eq_div]
  simp [infinity_factor, norm_factor, ← Finset.prod_inv_distrib, ← inv_zpow]

/-- Pair the incoming and outgoing ends by any permutation. Multiplying the gluing
ratios removes the choice of function on every component, also for repeated centres. -/
theorem prod_normResidueOrOne_div_of_principal_linear {κ : Type*} [Fintype κ] [DecidableEq κ]
    (j : ι → κ) (σ : Equiv.Perm κ) (f : κ → (RatFunc k)ˣ)
    (hf : ∀ a, principal (IsFunctionField.ratFunc k) (f a) =
      (∑ i ∈ s with j i = a, x i • WeilDivisor.ofPoint
        (Place.adicOfIrreducible (irreducible_X_sub_C (t i).val))) -
      (∑ i ∈ s with j i = a, x i) • WeilDivisor.ofPoint (I∞)) :
    ∏ a, (I∞).normResidueOrOne (f (σ a) / (z) ^ (∑ i ∈ s with j i = σ a, x i)) /
      (O).normResidueOrOne (f a) = ∏ i ∈ s, (-(t i)⁻¹) ^ x i := by
  let g (a : κ) := (I∞).normResidueOrOne (f a / (z) ^ (∑ i ∈ s with j i = a, x i))
  rw [Finset.prod_div_distrib, Equiv.prod_comp σ g, ← Finset.prod_div_distrib,
    ← Finset.prod_fiberwise s j]
  exact Finset.prod_congr rfl fun a _ ↦ normResidueOrOne_div_of_principal_linear _ t x (hf a)

end Divisor
end TauCeti
