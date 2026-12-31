/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Map
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Derivation.PPow
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Differential.Basic
import TauCeti.RingTheory.Derivation.LogDeriv
import TauCeti.FieldTheory.RatFunc.Basic

/-!
# Differentiating rational functions

The formal derivative on the rational function field extends the polynomial derivative
and commutes with extension of the coefficient domain. For a split rational function,
`RatFunc.ratFuncD_div_eq_sum` computes its logarithmic derivative from the multiplicities
of the numerator and denominator using Mathlib's
`Polynomial.Splits.eval_derivative_div_eval_of_ne_zero`. Conversely,
`Finset.ratFuncD_prod_div_eq_sum` uses `Derivation.logDeriv` on units to realize any
finite sum of simple fractions with integral residues as the logarithmic derivative of an
explicit product. In prime characteristic, `TauCeti.ratFuncD_pPow` gives the vanishing
of the restricted power.
-/

public section

open scoped Polynomial

namespace TauCeti

/-- Formal differentiation with respect to the indeterminate of a rational function field. -/
noncomputable def ratFuncD (K : Type*) [CommRing K] [IsDomain K] :
    Derivation K (RatFunc K) (RatFunc K) :=
  Derivation.extendOfIsLocalization (nonZeroDivisors K[X])
    ((Algebra.linearMap K[X] (RatFunc K)).compDer (Polynomial.derivative' (R := K)))

/-- The localization description of the rational derivative. -/
theorem ratFuncD_def (K : Type*) [CommRing K] [IsDomain K] :
    ratFuncD K = Derivation.extendOfIsLocalization (nonZeroDivisors K[X])
      ((Algebra.linearMap K[X] (RatFunc K)).compDer (Polynomial.derivative' (R := K))) :=
  (rfl)

variable {K : Type*} [CommRing K] [IsDomain K]

/-- On polynomials, rational differentiation is polynomial differentiation. -/
@[simp]
theorem _root_.Polynomial.ratFuncD_algebraMap (f : K[X]) :
    ratFuncD K (algebraMap K[X] (RatFunc K) f) =
      algebraMap K[X] (RatFunc K) (Polynomial.derivative f) := by
  simp [ratFuncD_def, Derivation.extendOfIsLocalization_algebraMap]

@[simp]
theorem ratFuncD_X : ratFuncD K RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, Polynomial.ratFuncD_algebraMap, Polynomial.derivative_X, map_one]

@[simp]
theorem ratFuncD_C (a : K) : ratFuncD K (RatFunc.C a) = 0 := by
  rw [← RatFunc.algebraMap_eq_C, Derivation.map_algebraMap]

/-- The formal derivative of a rational function, expressed through its numerator and
denominator by the quotient rule. -/
theorem ratFuncD_eq_div {K : Type*} [Field K] (f : RatFunc K) :
    ratFuncD K f =
      algebraMap K[X] (RatFunc K)
          (Polynomial.derivative f.num * f.denom - f.num * Polynomial.derivative f.denom) /
        algebraMap K[X] (RatFunc K) (f.denom ^ 2) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [Derivation.leibniz_div]
  simp only [Polynomial.ratFuncD_algebraMap, smul_eq_mul, map_sub, map_mul, map_pow]
  ring

/-- Extending the coefficient domain commutes with formal differentiation. -/
@[simp]
theorem ratFuncD_ratFuncMapRingHom (L : Type*) [CommRing L] [IsDomain L]
    [Algebra K L] [FaithfulSMul K L] (a : RatFunc K) :
    ratFuncD L (ratFuncMapRingHom K L a) = ratFuncMapRingHom K L (ratFuncD K a) := by
  induction a using RatFunc.induction_on with | _ p q _
  simp only [map_div₀, Derivation.leibniz_div, smul_eq_mul, map_mul, map_sub, map_pow,
    map_inv₀, ratFuncMapRingHom_algebraMap, Polynomial.ratFuncD_algebraMap,
    Polynomial.derivative_map]

/-- In characteristic `p`, the restricted power of the rational derivative vanishes. -/
@[simp]
theorem ratFuncD_pPow (K : Type*) [CommRing K] [IsDomain K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    letI : CharP (RatFunc K) p := charP_of_injective_ringHom RatFunc.C_injective p
    (ratFuncD K).pPow p = 0 := by
  have : CharP (RatFunc K) p := charP_of_injective_ringHom RatFunc.C_injective p
  rw [ratFuncD_def, Derivation.pPow_extendOfIsLocalization, Derivation.pPow_derivative']
  simp [Derivation.extendOfIsLocalization_zero]

end TauCeti

namespace RatFunc

open TauCeti (ratFuncD ratFuncD_X ratFuncD_C)

variable {K : Type*} [CommRing K] [IsDomain K]

/-- The logarithmic derivative of a nonzero split polynomial in the rational function field.
The summation set can include extra points, for instance the roots of a denominator. -/
theorem _root_.Polynomial.Splits.ratFuncD_div_eq_sum {f : K[X]} (hf : f.Splits) (h : f ≠ 0)
    {s : Finset K} (hs : ∀ a ∈ f.roots, a ∈ s) :
    ratFuncD K (algebraMap K[X] (RatFunc K) f) / algebraMap K[X] (RatFunc K) f =
      ∑ a ∈ s, (f.rootMultiplicity a : RatFunc K) / (X - C a) := by
  classical
  have hx : (f.map (algebraMap K (RatFunc K))).eval X ≠ 0 := by
    rw [Polynomial.eval_map_algebraMap, aeval_X_left_eq_algebraMap]
    exact algebraMap_ne_zero h
  have e := (hf.map _).eval_derivative_div_eval_of_ne_zero hx
  simp only [Polynomial.derivative_map, Polynomial.eval_map_algebraMap,
    aeval_X_left_eq_algebraMap,
    hf.roots_map_of_injective (i := algebraMap K (RatFunc K)) (by
      rw [algebraMap_eq_C]
      exact C_injective),
    Multiset.map_map] at e
  rw [Finset.sum_multiset_map_count] at e
  rw [Polynomial.ratFuncD_algebraMap, e]
  simp only [Function.comp_apply, algebraMap_eq_C, nsmul_eq_mul, mul_one_div,
    Polynomial.count_roots]
  refine Finset.sum_subset (fun a ha ↦ hs a (Multiset.mem_toFinset.mp ha)) ?_
  intro a _ ha
  rw [← Polynomial.count_roots, Multiset.count_eq_zero_of_notMem
    (mt Multiset.mem_toFinset.mpr ha), Nat.cast_zero, zero_div]

/-- For split numerator and denominator, the logarithmic derivative has simple fractions
with residues given by the differences of root multiplicities. -/
theorem ratFuncD_div_eq_sum {K : Type*} [Field K] (f : RatFunc K) (hf : f ≠ 0)
    (hn : f.num.Splits) (hd : f.denom.Splits)
    {s : Finset K} (hs : ∀ a ∈ f.num.roots, a ∈ s)
    (ht : ∀ a ∈ f.denom.roots, a ∈ s) :
    ratFuncD K f / f = ∑ a ∈ s,
      ((f.num.rootMultiplicity a : RatFunc K) - (f.denom.rootMultiplicity a : RatFunc K)) /
        (X - C a) := by
  have hu := algebraMap_ne_zero (num_ne_zero hf)
  have hv := algebraMap_ne_zero f.denom_ne_zero
  simp only [sub_div, Finset.sum_sub_distrib]
  rw [← hn.ratFuncD_div_eq_sum (num_ne_zero hf) hs, ← hd.ratFuncD_div_eq_sum f.denom_ne_zero ht]
  -- Differential uses the canonical integer algebra on the rational function field.
  let : Algebra ℤ (RatFunc K) := Ring.toIntAlgebra _
  let : Differential (RatFunc K) := ⟨(ratFuncD K).restrictScalars ℤ⟩
  have e := Differential.logDeriv_div _ _ hu hv
  simp only [Differential.logDeriv, num_div_denom] at e
  exact e

end RatFunc

namespace Finset

open RatFunc
open TauCeti (ratFuncD ratFuncD_X ratFuncD_C)

variable {K : Type*} [CommRing K] [IsDomain K]

/-- The logarithmic derivative of a product of integer powers of linear factors. -/
theorem ratFuncD_prod_div_eq_sum (s : Finset K) (n : K → ℤ) :
    ratFuncD K (∏ a ∈ s, (X - C a) ^ n a) / (∏ a ∈ s, (X - C a) ^ n a) =
      ∑ a ∈ s, (n a : RatFunc K) / (X - C a) := by
  let u (a : K) := Units.mk0 (X - C a) (TauCeti.RatFunc.X_sub_C_ne_zero a)
  let v := ∑ a ∈ s, n a • Additive.ofMul (u a)
  have hv : (v.toMul : RatFunc K) = ∏ a ∈ s, (X - C a) ^ n a := by
    simp [v, toMul_sum, Units.coe_prod, Units.val_zpow_eq_zpow_val, u]
  rw [← hv]
  calc
    _ = (ratFuncD K).logDeriv v := by
      conv_rhs => rw [← ofMul_toMul v, Derivation.logDeriv_apply]
      rw [smul_eq_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv, mul_comm]
    _ = _ := by
      simp [v, map_sum, map_zsmul, u, zsmul_eq_mul, div_eq_mul_inv]

/-- Any finite sum of simple fractions with integral residues is a logarithmic derivative.
A primitive for the logarithmic derivative is the product of the corresponding integer
powers of the linear factors. -/
theorem exists_ratFuncD_div_eq_sum (s : Finset K) (n : K → ℤ) :
    ∃ f : RatFunc K, f ≠ 0 ∧
      ratFuncD K f / f = ∑ a ∈ s, (n a : RatFunc K) / (X - C a) := by
  exact ⟨_, Finset.prod_ne_zero_iff.mpr (fun a _ ↦
    zpow_ne_zero _ (TauCeti.RatFunc.X_sub_C_ne_zero a)), s.ratFuncD_prod_div_eq_sum n⟩

end Finset
