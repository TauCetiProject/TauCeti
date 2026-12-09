/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.RestrictInjective

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-!
# Restriction between integral cyclotomic completions

Over `ℤ` the cyclotomic polynomial `Φ₂ = q + 1` is related to `Φ₁ = q - 1` with witnessing ideal
`(2)`, as `Φ₂ = Φ₁ + 2`. Hence the `(q ^ 2 - 1)`-adic completion of `ℤ[q]` embeds in the
`(q - 1)`-adic one, the restriction from the orders `{1, 2}` to `{1}` is injective, and the full
integral cyclotomic completion embeds in its restriction to order one; `Φ₁` monic-separates
`{Φ₁, Φ₂}`. On the other hand `Φ₆ - q Φ₁ = 1`: the comaximal pair `Φ₁`, `Φ₆` is not related, and
`Φ₁` does not monic-separate `{Φ₁, Φ₆}`.
-/

public section

open Polynomial Relation

namespace TauCeti.Examples

open CycloCompletion PolyFamilyLimit

/-! ### The relation between cyclotomic polynomials -/

/-- `Φ₂ ⇒_ℤ Φ₁` with witnessing ideal `(2)`: `Φ₂ = Φ₁ + 2`. -/
example : RadicalRel (cyclotomic 2 ℤ) (cyclotomic 1 ℤ) := by
  refine radicalRel_iff.2 ⟨Ideal.span {2},
    isHausdorff_span_singleton_iff_not_isUnit.2 Int.prime_two.not_isUnit, Ideal.le_radical ?_⟩
  rw [cyclotomic_two, cyclotomic_one, Ideal.map_span, Set.image_singleton,
    show (X + 1 : ℤ[X]) = X - 1 + C 2 by rw [C_ofNat]; ring]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _)

/-- `Φ₆ - q Φ₁ = 1`: the cyclotomic polynomials of orders one and six are coprime over `ℤ`. -/
theorem isCoprime_cyclotomic_one_six : IsCoprime (cyclotomic 1 ℤ) (cyclotomic 6 ℤ) :=
  ⟨-X, 1, by rw [cyclotomic_one, cyclotomic_six]; ring⟩

/-- The comaximal pair `Φ₁`, `Φ₆` is not related over `ℤ`. -/
theorem not_radicalRel_cyclotomic_one_six :
    ¬RadicalRel (cyclotomic 1 ℤ) (cyclotomic 6 ℤ) :=
  isCoprime_cyclotomic_one_six.not_radicalRel (cyclotomic.monic 6 ℤ)
    (not_isUnit_of_natDegree_pos _ (by rw [natDegree_cyclotomic]; decide))

/-! ### Monic separation -/

/-- Starting at `Φ₁` reaches `{Φ₁, Φ₂}` over `ℤ`, in one step `Φ₁ ⇒_ℤ Φ₂`. -/
example : MonicSeparates {cyclotomic 1 ℤ} {cyclotomic 1 ℤ, cyclotomic 2 ℤ} := by
  refine monicSeparates_iff.2 fun g hg ↦ ⟨cyclotomic 1 ℤ, rfl, ?_⟩
  rcases hg with rfl | rfl
  · exact .refl
  · exact .single ⟨.inl rfl, .inr rfl,
      (cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 1, one_pos, .inr rfl⟩)).radicalRel⟩

/-- The empty set separates no nonempty set. -/
example : ¬MonicSeparates (∅ : Set ℤ[X]) {cyclotomic 1 ℤ} := by
  simp

/-- `Φ₁` does not separate `{Φ₁, Φ₆}`: no chain of the relation inside `{Φ₁, Φ₆}` leads from `Φ₁`
to `Φ₆`, although `1` and `6` are joined through `2` in the set of all orders. -/
example : ¬MonicSeparates {cyclotomic 1 ℤ} {cyclotomic 1 ℤ, cyclotomic 6 ℤ} := by
  intro h
  obtain ⟨f, rfl, hf⟩ := monicSeparates_iff.1 h (cyclotomic 6 ℤ) (.inr rfl)
  -- Every polynomial reachable from `Φ₁` inside `{Φ₁, Φ₆}` is `Φ₁`.
  suffices h : ∀ c, ReflTransGen (fun a b ↦ a ∈ ({cyclotomic 1 ℤ, cyclotomic 6 ℤ} : Set ℤ[X]) ∧
      b ∈ ({cyclotomic 1 ℤ, cyclotomic 6 ℤ} : Set ℤ[X]) ∧ RadicalRel a b) (cyclotomic 1 ℤ) c →
      c = cyclotomic 1 ℤ from
    cyclotomic_injective.ne (by decide : (6 : ℕ) ≠ 1) (h _ hf)
  intro c hc
  induction hc with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨-, hc, hbc⟩ := hbc
    rcases hc with rfl | rfl
    · rfl
    · exact absurd (ih ▸ hbc) not_radicalRel_cyclotomic_one_six

/-! ### Injective restrictions -/

/-- The `(q ^ 2 - 1)`-adic completion of `ℤ[q]` embeds in its `(q - 1)`-adic completion. -/
example : Function.Injective (reduce (g := fun k : ℕ ↦ (cyclotomic 1 ℤ * cyclotomic 2 ℤ) ^ k)
    (h := fun k : ℕ ↦ cyclotomic 1 ℤ ^ k)
    (fun a b ↦ ⟨max a b, pow_dvd_pow _ (le_max_left a b), pow_dvd_pow _ (le_max_right a b)⟩)
    fun k ↦ ⟨k, pow_dvd_pow_of_dvd (dvd_mul_right _ _) k⟩) :=
  reduce_mul_pow_injective ((cyclotomic.monic 1 ℤ).mul (cyclotomic.monic 2 ℤ))
    (cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 1, one_pos, .inr rfl⟩)).radicalRel _ _

/-- Restriction from the orders `{1, 2}` to `{1}` is injective over `ℤ`. -/
example : Function.Injective
    (restrict ℤ (Set.singleton_subset_iff.2 (Set.mem_insert 1 {2}) : ({1} : Set ℕ) ⊆ {1, 2})) :=
  restrict_injective_of_isCycloAdjConnected
    (Relation.isChainConnectedOn_pair_iff.2
      (cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 1, one_pos, .inr rfl⟩)))
    (Set.singleton_nonempty 1) _

/-- The full integral cyclotomic completion embeds in the order-one completion. -/
example : Function.Injective
    (restrict ℤ (Set.singleton_subset_iff.2 Nat.one_pos : ({1} : Set ℕ) ⊆ {n | 0 < n})) :=
  restrict_int_injective (Set.singleton_nonempty 1) _

/-- Over `ℤ`, restriction from the divisors of twelve to the divisors of four is injective. -/
example : Function.Injective (restrict ℤ (Finset.coe_subset.2
    (Nat.divisors_subset_of_dvd (by decide : (12 : ℕ) ≠ 0) (by decide : 4 ∣ 12)))) :=
  restrict_divisors_injective (by decide) (by decide) fun p hp ↦
    isHausdorff_span_singleton_iff_not_isUnit.2
      (Nat.prime_iff_prime_int.1 (Nat.prime_of_mem_primeFactors hp)).not_isUnit

end TauCeti.Examples
