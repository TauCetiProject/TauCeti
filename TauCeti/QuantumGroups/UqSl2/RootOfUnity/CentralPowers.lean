/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.Commutator
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Central powers at roots of unity

The condition `q ^ (2 * l) = 1` makes the four generator powers central in the
native presentation of `UqSl2 q`. It is sufficient without genericity or primitivity,
and includes the totalized presentation at `q = ±1`. The exponent may be zero.

Mathematically this is what separates the root-of-unity theory from the generic one: a central
element acts on a finite-dimensional simple module by a scalar, so the four powers
`E ^ l`, `F ^ l`, `K ^ l` and `K⁻¹ ^ l` supply central character parameters that label the
finite-dimensional simple `UqSl2 q`-modules at a root of unity.

J. C. Jantzen, *Lectures on Quantum Groups*, GSM 6, AMS, 1996, Proposition 2.10,
printed pp. 22–23, proves this for a primitive root of order at least three.
Its proof uses the vanishing quantum integer and the commutator formulas of
`TauCeti/QuantumGroups/UqSl2/Commutator.lean`.
The even-order remark explains the stronger central squares at `q = i`.
The generic Casimir-generated description of the center is a separate theorem.
-/

public section

namespace TauCeti.UqSl2

variable {q : ℂ}

/-- The root condition makes the quantum integer of the same natural exponent vanish. This is
the hypothesis that both the raising and the lowering commutator formula need. -/
private theorem quantumInteger_eq_zero_of_pow_eq_one {l : ℕ} (hq : q ≠ 0)
    (hl : q ^ (2 * l) = 1) : quantumInteger q l = 0 := by
  refine (quantumInteger_eq_zero_iff hq (l : ℤ)).mpr ?_
  have he : (2 : ℤ) * (l : ℤ) = ((2 * l : ℕ) : ℤ) := by push_cast; ring
  rw [he, zpow_natCast]
  exact hl

/-- The raising power is central when `q ^ (2 * l) = 1`. -/
theorem e_pow_mem_center {l : ℕ} (hl : q ^ (2 * l) = 1) :
    e q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) := by
  by_cases hq : q = 0
  · subst q
    simpa only [e_zero] using pow_mem (zero_mem (Subalgebra.center ℂ (UqSl2 (0 : ℂ)))) l
  have hc : (q ^ 2) ^ l = 1 := by simpa only [← pow_mul] using hl
  refine Subalgebra.mem_center_iff.mpr (commute_of_commute_generators ?_ ?_ ?_)
  · exact (Commute.refl (e q)).pow_right l
  · refine (commute_iff_eq (f q) (e q ^ l)).mpr ?_
    rw [e_pow_mul_f, quantumInteger_eq_zero_of_pow_eq_one hq hl]
    simp
  · exact (commute_iff_eq (k q) (e q ^ l)).mpr (by rw [k_mul_e_pow, hc, one_smul])

/-- The lowering power is central when `q ^ (2 * l) = 1`. -/
theorem f_pow_mem_center {l : ℕ} (hl : q ^ (2 * l) = 1) :
    f q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) := by
  by_cases hq : q = 0
  · subst q
    simpa only [f_zero] using pow_mem (zero_mem (Subalgebra.center ℂ (UqSl2 (0 : ℂ)))) l
  have hc : (q⁻¹ ^ 2) ^ l = 1 := by simp only [inv_pow, ← pow_mul, hl, inv_one]
  refine Subalgebra.mem_center_iff.mpr (commute_of_commute_generators ?_ ?_ ?_)
  · refine (commute_iff_eq (e q) (f q ^ l)).mpr ?_
    rw [e_mul_f_pow, quantumInteger_eq_zero_of_pow_eq_one hq hl]
    simp
  · exact (Commute.refl (f q)).pow_right l
  · exact (commute_iff_eq (k q) (f q ^ l)).mpr (by rw [k_mul_f_pow, hc, one_smul])

/-- The weight power is central when `q ^ (2 * l) = 1`, without a nonzero assumption. -/
theorem k_pow_mem_center {l : ℕ} (hl : q ^ (2 * l) = 1) :
    k q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) := by
  have hc : (q ^ 2) ^ l = 1 := by simpa only [← pow_mul] using hl
  have hi : (q⁻¹ ^ 2) ^ l = 1 := by simp only [inv_pow, hc, inv_one]
  refine Subalgebra.mem_center_iff.mpr (commute_of_commute_generators ?_ ?_ ?_)
  · exact ((commute_iff_eq (k q ^ l) (e q)).mpr
      ((pow_mul_of_mul_eq_smul_mul k_mul_e l).trans (by rw [hc, one_smul]))).symm
  · exact ((commute_iff_eq (k q ^ l) (f q)).mpr
      ((pow_mul_of_mul_eq_smul_mul k_mul_f l).trans (by rw [hi, one_smul]))).symm
  · exact (Commute.refl (k q)).pow_right l

/-- The inverse weight power is central under the same condition: it is the inverse of the unit
`kUnit q ^ l`, whose value `k q ^ l` is already central. -/
theorem kInv_pow_mem_center {l : ℕ} (hl : q ^ (2 * l) = 1) :
    kInv q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) := by
  have hk := Subalgebra.mem_center_iff.mp (k_pow_mem_center hl)
  refine Subalgebra.mem_center_iff.mpr fun a => ?_
  have hc : Commute a ((kUnit q ^ l : (UqSl2 q)ˣ) : UqSl2 q) := by
    rw [Units.val_pow_eq_pow_val, val_kUnit]
    exact hk a
  have h := hc.units_inv_right
  rwa [← inv_pow, Units.val_pow_eq_pow_val, val_inv_kUnit] at h

/-- Jantzen's Proposition 2.10 for primitive roots: at a primitive `l`-th root of unity all four
generator powers of exponent `l` are central. Neither oddness nor an order bound is needed by
the native totalized presentation. -/
theorem _root_.IsPrimitiveRoot.uqSl2_central_powers {l : ℕ} (hq : IsPrimitiveRoot q l) :
    e q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) ∧
    f q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) ∧
    k q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) ∧
    kInv q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) := by
  have hl : q ^ (2 * l) = 1 := by rw [mul_comm 2 l, pow_mul, hq.pow_eq_one, one_pow]
  exact ⟨e_pow_mem_center hl, f_pow_mem_center hl, k_pow_mem_center hl, kInv_pow_mem_center hl⟩

-- At `q = i` the four squares are already central, as in Jantzen's even-order remark.
example :
    e Complex.I ^ 2 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) ∧
    f Complex.I ^ 2 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) ∧
    k Complex.I ^ 2 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) ∧
    kInv Complex.I ^ 2 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) :=
  have hl : Complex.I ^ (2 * 2) = 1 := by norm_num [Complex.I_pow_four]
  ⟨e_pow_mem_center hl, f_pow_mem_center hl, k_pow_mem_center hl, kInv_pow_mem_center hl⟩

/-- `K ^ 4` is central in `UqSl2 Complex.I`. At `q = i` the condition `q ^ (2 * l) = 1` already
holds at `l = 2`, so the square is central and the fourth power is a power of it. This is the
explicit fourth-power check of QuantumGroups §8.1. -/
theorem k_pow_four_mem_center_I :
    k Complex.I ^ 4 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) :=
  have hsq : k Complex.I ^ 2 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) :=
    k_pow_mem_center (by norm_num [Complex.I_pow_four])
  by simpa only [← pow_mul] using pow_mem hsq 2

end TauCeti.UqSl2
