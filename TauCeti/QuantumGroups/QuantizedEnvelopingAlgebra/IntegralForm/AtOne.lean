/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

/-!
# The toral generators of the specialized integral form at `v = 1`

Let `A = ℤ[v, v⁻¹]` and let `R` be a commutative `A`-algebra in which `v = 1`. In the specialized
integral form `U_R = R ⊗_A U_A` of a quantized enveloping algebra, the toral generators `K_y` are
central and satisfy `K_y² = 1`, for every `y ∈ Y`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.commute_specializedK`: `K_y` is central in `U_R`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedK_mul_self`: `K_y² = 1` in `U_R`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §6.7.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "𝕂" => FractionRing ℤ[T;T⁻¹]
local notation "v" => laurentParameter 𝕂

/-- If `v = 1` in `R`, then every power of `v` is `1` in `R`. -/
private theorem algebraMap_T_eq_one (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (n : ℤ) :
    algebraMap ℤ[T;T⁻¹] R (T n) = 1 := by
  have h := DFunLike.congr_fun
    (laurentEval_unique (1 : Rˣ) (algebraMap ℤ[T;T⁻¹] R).toIntAlgHom hR) (T n)
  exact h.trans (by simp)

/-- When `v = 1` in `R`, if `K_y` commutes with `x ∈ U_A` up to a power of `v`, then it commutes
with `1 ⊗ x` in `U_R`. -/
private theorem commute_specializedK_of_mul_eq (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) {y : Y}
    {x : integralForm D 𝕂} {n : ℤ} (h : k D v y * x.val = v ^ n • (x.val * k D v y)) :
    Commute (specializedK D R y) ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x) := by
  have h' : (⟨k D v y, k_mem_integralForm y⟩ : integralForm D 𝕂) * x =
      (T n : ℤ[T;T⁻¹]) • (x * ⟨k D v y, k_mem_integralForm y⟩) := by
    refine Subtype.ext ?_
    rw [Subalgebra.coe_smul, ← algebraMap_smul 𝕂 (T n : ℤ[T;T⁻¹]),
      algebraMap_T_eq_laurentParameter_zpow]
    exact h
  rw [commute_iff_eq, specializedK_def, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, h', ← TensorProduct.smul_tmul, Algebra.smul_def,
    algebraMap_T_eq_one hR, one_mul]

variable (D) in
/-- **`K_y` is central in `U_R`** when `v = 1` in `R`. -/
theorem commute_specializedK (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (y : Y)
    (x : IntegralFormBaseChange D R) : Commute (specializedK D R y) x := by
  set S : Subalgebra ℤ[T;T⁻¹] (integralForm D 𝕂) :=
    (Subalgebra.centralizer ℤ[T;T⁻¹] {specializedK D R y}).comap
      (Algebra.TensorProduct.includeRight : integralForm D 𝕂 →ₐ[ℤ[T;T⁻¹]] _)
  have mem {z} (hz : z ∈ integralForm D 𝕂)
      (h : Commute (specializedK D R y) ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] ⟨z, hz⟩)) :
      z ∈ S.map (integralForm D 𝕂).val :=
    ⟨⟨z, hz⟩, (Subalgebra.mem_centralizer_iff ℤ[T;T⁻¹]).mpr (by rintro _ rfl; exact h.eq), rfl⟩
  have hle : integralForm D 𝕂 ≤ S.map (integralForm D 𝕂).val := by
    refine integralForm_le D 𝕂 ((integralFormGenerators_subset_iff D 𝕂).mpr
      ⟨fun i m => mem (quantumDividedPower_e_mem_integralForm i m) ?_,
        fun i m => mem (quantumDividedPower_f_mem_integralForm i m) ?_,
        fun z => mem (k_mem_integralForm z) ?_,
        fun i m => mem (simpleToralBinomial_mem_integralForm i m) ?_,
        fun z c m => mem (toralBinomial_mem_integralForm z c m) ?_⟩)
    · refine commute_specializedK_of_mul_eq hR (n := D.pairing (D.root i) y * m) ?_
      rw [zpow_mul, zpow_natCast]
      exact k_mul_quantumDividedPower_e D v _ y i m
    · refine commute_specializedK_of_mul_eq hR (n := -D.pairing (D.root i) y * m) ?_
      rw [zpow_mul, zpow_natCast]
      exact k_mul_quantumDividedPower_f D v _ y i m
    · exact commute_specializedK_of_mul_eq hR (n := 0) (by
        rw [zpow_zero, one_smul]; exact commute_k_k D v y z)
    · exact commute_specializedK_of_mul_eq hR (n := 0) (by
        rw [zpow_zero, one_smul]
        have h := commute_k_toralBinomial D v y (v ^ D.symmetrizer i) (D.simpleTorus i) 0 m
        rwa [← simpleToralBinomial_def] at h)
    · exact commute_specializedK_of_mul_eq hR (n := 0) (by
        rw [zpow_zero, one_smul]; exact commute_k_toralBinomial D v y _ z c m)
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => exact h₁.add_right h₂
  | tmul r x =>
    obtain ⟨x', hx', hxx'⟩ := hle x.property
    obtain rfl : x' = x := Subtype.ext hxx'
    have h : Commute (specializedK D R y) ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x') :=
      (Subalgebra.mem_centralizer_iff ℤ[T;T⁻¹]).mp hx' _ rfl
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    exact h.smul_right r

variable (D) in
/-- **`K_y² = 1` in `U_R`** when `v = 1` in `R`: in `U_A`, the difference `K_y - K_y⁻¹` is
`(v - v⁻¹) [K_y; 0 choose 1]`. -/
theorem specializedK_mul_self (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (y : Y) :
    specializedK D R y * specializedK D R y = 1 := by
  have h : specializedK D R y = specializedK D R (-y) := by
    have hA : (⟨k D v y, k_mem_integralForm y⟩ : integralForm D 𝕂) -
        ⟨k D v (-y), k_mem_integralForm (-y)⟩ =
          (T 1 - T (-1) : ℤ[T;T⁻¹]) • ⟨_, toralBinomial_mem_integralForm y 0 1⟩ := by
      refine Subtype.ext ?_
      have hv : (v : 𝕂) - v⁻¹ ≠ 0 := by
        have := T_sub_T_ne_zero (R := ℤ) (show (1 : ℤ) ≠ -1 by decide)
        rw [← (FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] 𝕂).ne_iff, map_sub, map_zero,
          algebraMap_T_eq_laurentParameter_zpow, algebraMap_T_eq_laurentParameter_zpow, zpow_one,
          zpow_neg_one] at this
        exact this
      rw [Subalgebra.coe_smul, ← algebraMap_smul 𝕂 (T 1 - T (-1) : ℤ[T;T⁻¹]), map_sub,
        algebraMap_T_eq_laurentParameter_zpow, algebraMap_T_eq_laurentParameter_zpow, zpow_one,
        zpow_neg_one]
      simp only [toralBinomial_one, zpow_zero, neg_zero, one_smul, smul_inv_smul₀ hv,
        Subalgebra.coe_sub]
    rw [← sub_eq_zero, specializedK_def, specializedK_def, ← TensorProduct.tmul_sub, hA,
      ← TensorProduct.smul_tmul, Algebra.smul_def, map_sub, algebraMap_T_eq_one hR,
      algebraMap_T_eq_one hR, sub_self, zero_mul, TensorProduct.zero_tmul]
  nth_rewrite 2 [h]
  rw [specializedK_mul_specializedK, add_neg_cancel, specializedK_zero]

end QuantizedEnvelopingAlgebra

end TauCeti
