/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.UniversalValues.Injective

/-!
# Evaluation uniqueness: examples

Habiro's evaluation uniqueness theorem (Theorem 6.1) holds over every subring `R` of an algebraic
closure of `ℚ`, a domain algebraic over `ℤ`: if `S` is connected over `R` and some `n ∈ S` is
adjacent to infinitely many orders of `T ⊆ S`, the universal values at `T` determine the elements
of `R[q]^S`.

Over `ℤ` the positive orders are connected, and the order one is adjacent to every prime power. So
an element of the Habiro ring `ℤ[q]^{n > 0}` is determined by its residues modulo the `Φ_p` for `p`
prime, and also by its residues modulo the `Φ_{2 ^ (a + 1)}`. Finitely many orders never suffice:
the nonzero element `Φ₁ Φ₂ = q ^ 2 - 1` has residues `0` modulo `Φ₁` and `Φ₂`.

Over `ZMod 2` the powers of two form a connected set of orders, and the residues modulo the
`Φ_{2 ^ a}` determine the elements of `(ZMod 2)[q]^{2 ^ a}`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 6.1.
-/

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- Habiro's evaluation uniqueness theorem (Theorem 6.1), over a subring of an algebraic closure
of `ℚ`. -/
example (R : Subring (AlgebraicClosure ℚ)) {S T : Set ℕ} (hS : IsCycloAdjConnected R S)
    (hTS : T ⊆ S) (hadj : ∃ n ∈ S, {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite) :
    Function.Injective (universalValues R hTS) := by
  have : Algebra.IsAlgebraic ℤ R := ⟨fun x ↦ (isAlgebraic_algHom_iff R.subtype.toIntAlgHom
    Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2
      (Algebra.IsAlgebraic.isAlgebraic _))⟩
  obtain ⟨n, hn, h⟩ := hadj
  exact universalValues_injective hS hTS hn h

/-- Over `ℤ`, an element of the Habiro ring is determined by its universal values at the
primes. -/
example : Function.Injective
    (universalValues ℤ (S := {n | 0 < n}) (T := {p | p.Prime}) fun _ hp ↦ hp.pos) := by
  refine universalValues_injective isCycloAdjConnected_int_pos _ (n := 1) Nat.one_pos
    (Nat.infinite_setOfPred_prime.mono fun p hp ↦ ⟨hp, ?_⟩)
  simpa using (cycloAdjacent_self_mul_prime_pow_iff one_ne_zero hp one_ne_zero).2
    hp.isHausdorff_int_span_singleton

/-- Over `ℤ`, an element of the Habiro ring is determined by its universal values at the orders
`2 ^ (a + 1)`. -/
example : Function.Injective (universalValues ℤ (S := {n | 0 < n})
    (T := Set.range fun a ↦ 2 ^ (a + 1)) (Set.range_subset_iff.2 fun _ ↦ Nat.two_pow_pos _)) := by
  refine universalValues_injective isCycloAdjConnected_int_pos _ (n := 1) Nat.one_pos
    ((Set.infinite_range_of_injective fun a b h ↦ Nat.succ_injective
      (Nat.pow_right_injective le_rfl h)).mono ?_)
  rintro _ ⟨a, rfl⟩
  refine ⟨⟨a, rfl⟩, ?_⟩
  simpa using (cycloAdjacent_self_mul_prime_pow_iff one_ne_zero Nat.prime_two
    a.succ_ne_zero).2 Nat.prime_two.isHausdorff_int_span_singleton

/-- Finitely many orders never suffice: over `ℤ`, the universal values at the orders one and two do
not determine the elements of the Habiro ring. -/
example : ¬Function.Injective
    (universalValues ℤ (S := {n | 0 < n}) (T := {1, 2}) (by simp [Set.insert_subset_iff])) :=
  universalValues_not_injective_of_finite _ (Set.toFinite _) (n := 1) Nat.one_pos one_pos

/-- The witness: the element `q ^ 2 - 1 = Φ₁ Φ₂` of the Habiro ring is nonzero, and its universal
values at the orders one and two are `0`. -/
example (h : ({1, 2} : Set ℕ) ⊆ {n | 0 < n}) :
    fromPoly ℤ {n | 0 < n} (X ^ 2 - 1) ≠ 0 ∧
      universalValues ℤ h (fromPoly ℤ {n | 0 < n} (X ^ 2 - 1)) = 0 := by
  refine ⟨fun h0 ↦ X_pow_sub_C_ne_zero two_pos (1 : ℤ)
    (fromPoly_injective (n := 1) Nat.one_pos one_pos (by simpa using h0)),
    funext fun ⟨m, hm⟩ ↦ ?_⟩
  rw [Pi.zero_apply, universalValues_apply, PolyFamilyLimit.proj_fromPoly, AdjoinRoot.mk_eq_zero]
  rcases hm with rfl | rfl
  · exact (⟨X + 1, by rw [cyclotomic_one]; ring⟩ : cyclotomic 1 ℤ ∣ X ^ 2 - 1)
  · exact (⟨X - 1, by rw [cyclotomic_two]; ring⟩ : cyclotomic 2 ℤ ∣ X ^ 2 - 1)

/-- Over `ZMod 2`, an element of `(ZMod 2)[q]^{2 ^ a}` is determined by its universal values. -/
example : Function.Injective
    (universalValues (ZMod 2) (Set.Subset.refl (Set.range fun a ↦ 2 ^ a))) := by
  have hadj (a : ℕ) : CycloAdjacent (ZMod 2) 1 (2 ^ a) := by
    rcases a with _ | a
    · exact cycloAdjacent_refl 1
    · exact (cycloAdjacent_iff_of_charP Nat.prime_two (Nat.one_lt_two_pow a.succ_ne_zero).ne).2
        ⟨a + 1, a.succ_pos, .inr (one_mul _).symm⟩
  refine universalValues_injective (n := 1) ?_ _ ⟨0, pow_zero 2⟩
    ((Set.infinite_range_of_injective (Nat.pow_right_injective le_rfl)).mono ?_)
  · refine Relation.isChainConnectedOn_iff_exists.2 ⟨1, ⟨0, pow_zero 2⟩, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact .single ⟨⟨0, pow_zero 2⟩, ⟨a, rfl⟩, hadj a⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, hadj a⟩

end TauCeti.Examples
