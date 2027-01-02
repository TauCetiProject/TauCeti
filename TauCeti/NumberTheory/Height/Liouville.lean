/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Affine

import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Liouville's inequality from local bounds

Let `z ≠ 0` be an element of a field with admissible absolute values, bounded at every place `v`
by a product `∏ k, max (⨆ i, v (y k i)) 1 ^ d k` of powers of the affine local factors of
finitely many tuples `y k`, possibly of different lengths, with an extra factor `C` at the
archimedean places. The product formula then bounds `z` from below at each archimedean place `v₀`:

`1 ≤ C ^ (totalWeight K - 1) * (∏ k, mulHeightAff (y k) ^ d k) * v₀ z`

(`Height.one_le_pow_mul_prod_mulHeightAff_pow_mul`). The factor `C` is paid at every archimedean
place except one copy of `v₀`: the product formula is used directly, rather than through the
height of `z`. For `1 ≤ C`, going through the height instead would give the weaker
`1 ≤ C ^ totalWeight K * (∏ k, mulHeightAff (y k) ^ d k) * v₀ z`, from the upper bound of
`Height.mulHeight₁_le_pow_mul_prod_mulHeightAff` and the lower bound `(mulHeight₁ z)⁻¹ ≤ v₀ z`;
for `C < 1` that upper bound is not available. The saving matters when `C` is the length of a
polynomial: over `ℚ`, where `totalWeight ℚ = 1`, the length does not enter at all.

For a number field `K` of degree `D` and an embedding `φ : K →+* ℂ` this reads
`1 ≤ C ^ (D - 1) * (∏ k, mulHeightAff (y k) ^ d k) * ‖φ z‖`
(`NumberField.one_le_pow_mul_prod_mulHeightAff_pow_mul_norm`). For `z = P(x)` the value of a
polynomial with integer coefficients and `C` its length, this is Liouville's inequality in
Waldschmidt's form, with the length raised to the power `D - 1` and the heights to the power `D`
(in the absolute normalization).

## Main results

* `Height.one_le_pow_mul_prod_mulHeightAff_pow_mul`: the lower bound at an archimedean
  absolute value.
* `NumberField.one_le_pow_mul_prod_mulHeightAff_pow_mul_norm`: the lower bound under a complex
  embedding of a number field.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  Proposition 3.14, p. 83.
-/

public section

open Finset

namespace Height

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {κ : Type*} [Fintype κ] {ι : κ → Type*}
  [∀ k, Finite (ι k)]

/-- **Liouville's inequality from local bounds.** Let `z ≠ 0` satisfy
`v z ≤ C * ∏ k, max (⨆ i, v (y k i)) 1 ^ d k` at every archimedean absolute value `v` and
`v z ≤ ∏ k, max (⨆ i, v (y k i)) 1 ^ d k` at every nonarchimedean one. Then at every archimedean
absolute value `v₀`, `1 ≤ C ^ (totalWeight K - 1) * (∏ k, mulHeightAff (y k) ^ d k) * v₀ z`.
The factor `C` is not paid at `v₀`, and it can be smaller than one. -/
theorem one_le_pow_mul_prod_mulHeightAff_pow_mul {z : K} (hz : z ≠ 0) (y : ∀ k, ι k → K)
    (d : κ → ℕ) {C : ℝ}
    (harch : ∀ v ∈ archAbsVal, v z ≤ C * ∏ k, max (⨆ i, v (y k i)) 1 ^ d k)
    (hnonarch : ∀ v ∈ nonarchAbsVal, v z ≤ ∏ k, max (⨆ i, v (y k i)) 1 ^ d k)
    {v₀ : AbsoluteValue K ℝ} (hv₀ : v₀ ∈ archAbsVal) :
    1 ≤ C ^ (totalWeight K - 1) * (∏ k, mulHeightAff (y k) ^ d k) * v₀ z := by
  -- `M v` is the product of the powers of the affine local factors at `v`; it is at least `1`.
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ k, max (⨆ i, v (y k i)) 1 ^ d k
  have hM1 (v : AbsoluteValue K ℝ) : 1 ≤ M v :=
    one_le_prod₀ fun _ _ ↦ one_le_pow₀ (le_max_right _ _)
  have hfin : (fun v : nonarchAbsVal ↦ M v.val).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.prod
      (fun k ↦ Function.HasFiniteMulSupport.fun_pow
        (hasFiniteMulSupport_max_iSup_nonarchAbsVal (y k)) (d k)) univ
  -- Remove one copy of `v₀` from the archimedean places.
  obtain ⟨A, hA⟩ := Multiset.exists_cons_of_mem hv₀
  have hcard : totalWeight K - 1 = Multiset.card A := by
    simp [totalWeight, hA]
  -- The factor `C` is nonnegative as soon as some place remains.
  have hC : 0 ≤ C ^ Multiset.card A := by
    rcases Multiset.empty_or_exists_mem A with rfl | ⟨v, hv⟩
    · simp
    refine pow_nonneg ?_ _
    have h := (v.nonneg z).trans (harch v (hA ▸ Multiset.mem_cons_of_mem hv))
    exact nonneg_of_mul_nonneg_left h (zero_lt_one.trans_le (hM1 v))
  have hArest : (A.map (· z)).prod ≤ C ^ Multiset.card A * (A.map M).prod := by
    calc (A.map (· z)).prod ≤ (A.map fun v ↦ C * M v).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ v.nonneg z)
            fun v hv ↦ harch v (hA ▸ Multiset.mem_cons_of_mem hv)
      _ = C ^ Multiset.card A * (A.map M).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  have hAM : (A.map M).prod ≤ (archAbsVal.map M).prod := by
    rw [hA, Multiset.map_cons, Multiset.prod_cons]
    exact le_mul_of_one_le_left (Multiset.prod_map_nonneg fun v _ ↦
      zero_le_one.trans (hM1 v)) (hM1 v₀)
  have hnon : ∏ᶠ v : nonarchAbsVal, v.val z ≤ ∏ᶠ v : nonarchAbsVal, M v.val :=
    finprod_le_finprod₀ (hasFiniteMulSupport hz) (fun v ↦ v.val.nonneg _) hfin
      fun v ↦ hnonarch v v.prop
  have hpf := product_formula hz
  rw [hA, Multiset.map_cons, Multiset.prod_cons] at hpf
  rw [hcard, prod_mulHeightAff_pow_eq]
  calc (1 : ℝ) = v₀ z * (A.map (· z)).prod * ∏ᶠ v : nonarchAbsVal, v.val z := by
        rw [← hpf, mul_assoc]
    _ ≤ v₀ z * (C ^ Multiset.card A * (archAbsVal.map M).prod) *
          ∏ᶠ v : nonarchAbsVal, M v.val := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (hArest.trans (mul_le_mul_of_nonneg_left hAM hC)) (v₀.nonneg z)) hnon
          (finprod_nonneg fun v ↦ v.val.nonneg _) (mul_nonneg (v₀.nonneg z) (mul_nonneg hC
            (Multiset.prod_map_nonneg fun v _ ↦ zero_le_one.trans (hM1 v))))
    _ = _ := by ring

end Height

namespace NumberField

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] [NumberField K] {κ : Type*} [Fintype κ] {ι : κ → Type*}
  [∀ k, Finite (ι k)]

/-- **Liouville's inequality from local bounds under a complex embedding.** Let `K` be a number
field of degree `D`, let `z ≠ 0` satisfy `v z ≤ C * ∏ k, max (⨆ i, v (y k i)) 1 ^ d k` at every
archimedean absolute value `v` of `K` and `v z ≤ ∏ k, max (⨆ i, v (y k i)) 1 ^ d k` at every
nonarchimedean one. Then `1 ≤ C ^ (D - 1) * (∏ k, mulHeightAff (y k) ^ d k) * ‖φ z‖` for every
embedding `φ : K →+* ℂ`. -/
theorem one_le_pow_mul_prod_mulHeightAff_pow_mul_norm (φ : K →+* ℂ) {z : K} (hz : z ≠ 0)
    (y : ∀ k, ι k → K) (d : κ → ℕ) {C : ℝ}
    (harch : ∀ v ∈ archAbsVal, v z ≤ C * ∏ k, max (⨆ i, v (y k i)) 1 ^ d k)
    (hnonarch : ∀ v ∈ nonarchAbsVal, v z ≤ ∏ k, max (⨆ i, v (y k i)) 1 ^ d k) :
    1 ≤ C ^ (Module.finrank ℚ K - 1) * (∏ k, mulHeightAff (y k) ^ d k) * ‖φ z‖ := by
  have h := one_le_pow_mul_prod_mulHeightAff_pow_mul hz y d harch hnonarch
    (v₀ := (InfinitePlace.mk φ).val)
    (mem_multisetInfinitePlace.mpr (InfinitePlace.mk φ).isInfinitePlace)
  rwa [totalWeight_eq_finrank, ← InfinitePlace.coe_apply, InfinitePlace.apply] at h

end NumberField
