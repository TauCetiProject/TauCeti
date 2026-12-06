/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# The index of the Hecke congruence subgroup

The prime-factor product for the index of `Γ₀(N)` can be expressed using reciprocals in a
field of characteristic zero.
-/

public section

namespace CongruenceSubgroup

/-- The index of `Γ₀(N)` equals `N ∏_{p ∣ N} (1 + 1/p)` in any field of characteristic zero. -/
theorem Gamma0_index_eq_mul_prod_one_add_inv (N : ℕ) {K : Type*} [Field K] [CharZero K] :
    ((Gamma0 N).index : K) = N * ∏ p ∈ N.primeFactors, (1 + (p : K)⁻¹) := by
  have hp0 {p : ℕ} (hp : p ∈ N.primeFactors) : (p : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod : (∏ p ∈ N.primeFactors, (p : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ ↦ hp0
  have h := congrArg (Nat.cast (R := K)) (Gamma0_index_mul_prod_primeFactors (N := N))
  push_cast at h
  rw [eq_div_of_mul_eq hprod h, mul_div_assoc, ← Finset.prod_div_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun p hp ↦ ?_)
  field_simp [hp0 hp]

end CongruenceSubgroup
