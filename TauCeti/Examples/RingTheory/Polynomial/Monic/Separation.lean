/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.Polynomial.Monic.Separation

/-!
# Monic separation and the one-step theorem: checks

Over `ℤ`, the relation `q - 1 = (q + 1) - 2` puts `q - 1` in `(q + 1) + 2ℤ[q]`, so
`(q - 1) ^ 3 ∈ (q + 1) + 4ℤ[q]`. Over the `2`-adic integers `ℤ₂`:

* the partial sums of `∑ 2 ^ n` converge modulo `q` for the `2`-adic topology;
* the map from the `(q ^ 2 - 1)`-adic completion of `ℤ₂[q]` to its `(q - 1)`-adic completion is
  bijective, as `ℤ₂` is complete at its maximal ideal `(2)`, which contains the difference `2` of
  `q + 1` and `q - 1`.
-/

public section

open Polynomial IsLocalRing

namespace TauCeti.Examples

open PolyFamilyLimit

/-- `(q - 1) ^ 3 ∈ (q + 1) + 4ℤ[q]`, as `q - 1 = (q + 1) - 2`. -/
example : (X - 1 : ℤ[X]) ^ 3 ∈ Ideal.span {X + 1} ⊔ (Ideal.span {(4 : ℤ)}).map C := by
  have h : (X - 1 : ℤ[X]) ^ 1 ∈ Ideal.span {X + 1} ⊔ (Ideal.span {(2 : ℤ)}).map C := by
    rw [pow_one, show (X - 1 : ℤ[X]) = (X + 1) + -C 2 by rw [C_ofNat]; ring]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self _)
      (neg_mem (Ideal.mem_map_of_mem C (Ideal.mem_span_singleton_self 2)))
  simpa [Ideal.span_singleton_pow] using mul_pow_mem_span_sup_of_pow_mem (G := 1) h 1 2

/-- The partial sums of `∑ 2 ^ n` converge modulo `q` for the `2`-adic topology. -/
example : ∃ L : ℤ_[2][X], ∀ b, C (∑ n ∈ Finset.range b, 2 ^ n) - L ∈
    Ideal.span {X} ⊔ (maximalIdeal ℤ_[2] ^ b).map C := by
  have h2 : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (by norm_num)
  refine (monic_X (R := ℤ_[2])).exists_forall_sub_mem_span_sup fun {b c} hbc ↦ ?_
  rw [← map_sub, Finset.sum_range_sub_sum_range hbc]
  refine Ideal.mem_sup_right (Ideal.mem_map_of_mem C (Ideal.sum_mem _ fun n hn ↦ ?_))
  exact Ideal.pow_le_pow_right (Finset.mem_filter.1 hn).2 (Ideal.pow_mem_pow h2 n)

/-- The `(q ^ 2 - 1)`-adic completion of `ℤ₂[q]` is isomorphic to its `(q - 1)`-adic one. -/
example : Function.Bijective (reduce (g := fun k : ℕ ↦ ((X - 1) * (X + 1) : ℤ_[2][X]) ^ k)
    (h := fun k : ℕ ↦ (X - 1 : ℤ_[2][X]) ^ k)
    (fun a b ↦ ⟨max a b, pow_dvd_pow _ (le_max_left a b), pow_dvd_pow _ (le_max_right a b)⟩)
    fun k ↦ ⟨k, pow_dvd_pow_of_dvd (dvd_mul_right _ _) k⟩) := by
  have h2 : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (by norm_num)
  refine reduce_mul_pow_bijective ((monic_X_sub_C 1).mul (monic_X_add_C 1))
    (I := maximalIdeal ℤ_[2]) (Ideal.le_radical ?_) _ _
  rw [show (X - C 1 : ℤ_[2][X]) = (X + C 1) + -C 2 by rw [map_one, C_ofNat]; ring]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self _)
    (neg_mem (Ideal.mem_map_of_mem C h2))

end TauCeti.Examples
