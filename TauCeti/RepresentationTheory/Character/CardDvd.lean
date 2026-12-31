/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.Tensor.Power

/-!
# Integer character values and the order of the group

Let `χ` be the character of a finite-dimensional representation `V` of a finite group `G` over a
field. The powers `χ ^ d` are the characters of the tensor powers of `V`, so the sum over `G` of
any integer polynomial in `χ` is an integer multiple of `|G|`
(`Representation.exists_sum_aeval_character_eq_card_mul`). Taking the polynomial that vanishes at
the values of `χ` away from the identity gives `Representation.card_dvd_prod_finrank_sub`: in
characteristic zero, if every `χ g` with `g ≠ 1` lies in a finite set `S` of integers, then `|G|`
divides `∏ z ∈ S, (dim V - z)`.

This divisibility bounds the order of a finite group by the values of a faithful character. It is
the source of Schur's proof of Minkowski's bound for finite groups of rational matrices.

## References

* I. Schur, *Über eine Klasse von endlichen Gruppen linearer Substitutionen*, Sitzungsber. Preuss.
  Akad. Wiss. (1905), 77–91.
* J.-P. Serre, *Bounds for the orders of the finite subgroups of G(k)*, arXiv:1011.0346, §2.
-/

public section

open Module Polynomial

namespace Representation

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (ρ : Representation K G V)

/-- The sum over a finite group of an integer polynomial in a character is an integer multiple of
the order of the group. -/
theorem exists_sum_aeval_character_eq_card_mul [Fintype G] (P : ℤ[X]) :
    ∃ m : ℤ, ∑ g : G, aeval (ρ.character g) P = (Nat.card G : K) * m := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨a, ha⟩ := hP
    obtain ⟨b, hb⟩ := hQ
    exact ⟨a + b, by simp [Finset.sum_add_distrib, ha, hb, mul_add]⟩
  | monomial d c =>
    by_cases hG : (Nat.card G : K) = 0
    · have htr : ∑ g : G, ρ.character g ^ d = 0 := by
        simpa [char_tensorPower, char_trivial, Module.finrank_self] using
          (ρ.tensorPower d).sum_character_mul_character_inv_eq_zero_of_natCard_eq_zero
            (trivial K G K) hG
      exact ⟨0, by simp [aeval_monomial, ← Finset.mul_sum, htr]⟩
    let : Invertible (Nat.card G : K) := invertibleOfNonzero hG
    refine ⟨c * finrank K (invariants (ρ.tensorPower d)), ?_⟩
    have h := card_inv_mul_sum_char_eq_finrank (ρ.tensorPower d)
    rw [inv_mul_eq_iff_eq_mul₀ hG] at h
    simp only [char_tensorPower] at h
    simp only [aeval_monomial, ← Finset.mul_sum, h]
    push_cast
    simp only [eq_intCast]
    ring

/-- If the values of a character away from the identity lie in a finite set `S` of integers, then
the order of the group divides the product of the differences between the degree and the elements
of `S`. The representation is over a field of characteristic zero. -/
theorem card_dvd_prod_finrank_sub [CharZero K] [Finite G] (S : Finset ℤ)
    (hS : ∀ g : G, g ≠ 1 → ∃ z ∈ S, ρ.character g = z) :
    (Nat.card G : ℤ) ∣ ∏ z ∈ S, ((finrank K V : ℤ) - z) := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨m, hm⟩ := ρ.exists_sum_aeval_character_eq_card_mul (Lagrange.nodal S id)
  refine ⟨m, ?_⟩
  rw [Finset.sum_eq_single 1] at hm
  · rw [char_one, ← Int.cast_natCast, aeval_intCast_eq_intCast_eval, Lagrange.eval_nodal] at hm
    exact_mod_cast hm
  · intro g _ hg
    obtain ⟨z, hz, h⟩ := hS g hg
    rw [h, aeval_intCast_eq_intCast_eval, ← id_eq z, Lagrange.eval_nodal_at_node hz, Int.cast_zero]
  · simp

end Representation
