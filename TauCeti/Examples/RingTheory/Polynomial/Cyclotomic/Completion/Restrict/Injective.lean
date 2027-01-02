/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Injective

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-!
# Restriction between integral cyclotomic completions

Over `ℤ` the cyclotomic polynomial `Φ₂ = q + 1` is related to `Φ₁ = q - 1` with witnessing ideal
`(2)`, as `Φ₂ = Φ₁ + 2`. Hence the `(q ^ 2 - 1)`-adic completion of `ℤ[q]` embeds in the
`(q - 1)`-adic one, the restriction from the orders `{1, 2}` to `{1}` is injective, and the full
integral cyclotomic completion embeds in its restriction to order one; `Φ₁` monic-separates
`{Φ₁, Φ₂}`. On the other hand `Φ₆ - q Φ₁ = 1`: the comaximal pair `Φ₁`, `Φ₆` is not related, and
`Φ₁` does not monic-separate `{Φ₁, Φ₆}`. Over `ℚ`, where `2` is a unit, `Φ₂` is not related to `Φ₁`
either. The order `0`, with `Φ₀ = 1`, and characteristic two, where `Φ₂ = Φ₁`, show that the
hypotheses in the comparison of Habiro's relation with adjacency of orders are needed.
-/

public section

open Polynomial Relation

namespace TauCeti.Examples

open CycloCompletion PolyFamilyLimit

/-! ### The relation between cyclotomic polynomials -/

/-- `Φ₂ ⇒_ℤ Φ₁` with witnessing ideal `(2)`: `Φ₂ = Φ₁ + 2`. -/
example : RadicalRel ℤ (cyclotomic 2 ℤ) (cyclotomic 1 ℤ) := by
  refine radicalRel_iff.2 ⟨Ideal.span {2},
    isHausdorff_span_singleton_iff_not_isUnit.2 Int.prime_two.not_isUnit, Ideal.le_radical ?_⟩
  rw [cyclotomic_two, cyclotomic_one, Ideal.map_span, Set.image_singleton,
    show (X + 1 : ℤ[X]) = X - 1 + C 2 by rw [C_ofNat]; ring]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _)

/-- Over `ℚ` the relation `Φ₂ ⇒ Φ₁` fails, since `2` is a unit. -/
example : ¬RadicalRel ℚ (cyclotomic 2 ℚ) (cyclotomic 1 ℚ) := by
  rw [← cycloAdjacent_iff_radicalRel one_ne_zero, cycloAdjacent_iff_eq]
  decide

/-- For the order `0` the relation does not detect adjacency: `Φ₁ ⇒_ℤ Φ₀ = 1`, although `1` and
`0` are not adjacent over `ℤ`. -/
example : RadicalRel ℤ (cyclotomic 1 ℤ) (cyclotomic 0 ℤ) ∧ ¬CycloAdjacent ℤ 1 0 := by
  refine ⟨.of_dvd (by simp), not_cycloAdjacent_of_cycloAdjIndex_eq_one ?_⟩
  exact cycloAdjIndex_eq_one_iff.2 ⟨by decide, fun p a hp _ ↦
    ⟨by simp, by simpa using (pow_pos hp.pos a).ne⟩⟩

/-- The comaximal pair `Φ₁`, `Φ₆` is not related over `ℤ`. -/
theorem not_radicalRel_cyclotomic_one_six :
    ¬RadicalRel ℤ (cyclotomic 1 ℤ) (cyclotomic 6 ℤ) :=
  isCoprime_cyclotomic_one_six.not_radicalRel (cyclotomic.monic 6 ℤ)
    (not_isUnit_of_natDegree_pos _ (by rw [natDegree_cyclotomic]; decide))

/-! ### Monic separation -/

/-- Starting at `Φ₁` reaches `{Φ₁, Φ₂}` over `ℤ`, in one step `Φ₁ ⇒_ℤ Φ₂`. -/
example : MonicSeparates ℤ {cyclotomic 1 ℤ} {cyclotomic 1 ℤ, cyclotomic 2 ℤ} := by
  refine monicSeparates_iff.2 fun g hg ↦ ⟨cyclotomic 1 ℤ, rfl, ?_⟩
  rcases hg with rfl | rfl
  · exact .refl
  · exact .single ⟨.inl rfl, .inr rfl,
      (cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 1, one_pos, .inr rfl⟩)).radicalRel⟩

/-- The empty set separates no nonempty set. -/
example : ¬MonicSeparates ℤ (∅ : Set ℤ[X]) {cyclotomic 1 ℤ} := by
  simp

/-- `Φ₁` does not separate `{Φ₁, Φ₆}`: no chain of the relation inside `{Φ₁, Φ₆}` leads from `Φ₁`
to `Φ₆`, although `1` and `6` are joined through `2` in the set of all orders. -/
example : ¬MonicSeparates ℤ {cyclotomic 1 ℤ} {cyclotomic 1 ℤ, cyclotomic 6 ℤ} := by
  have h := monicSeparates_image_cyclotomic_iff (R := ℤ) (M := ℤ) (S := {1, 6}) (T := {1})
    (by simp) (by simp)
  rw [Set.image_pair, Set.image_singleton] at h
  rw [h]
  intro hchain
  have h16 : CycloAdjacent ℤ 1 6 := isChainConnectedOn_pair_iff.1 <|
    isChainConnectedOn_iff_exists.2 ⟨1, .inl rfl, by simpa using hchain⟩
  exact not_radicalRel_cyclotomic_one_six h16.radicalRel

/-- In `monicSeparates_image_cyclotomic_iff` the starting orders must lie in the target set. In
characteristic two `Φ₂ = Φ₁`, so the polynomials of the orders `{2}` separate those of `{1}`,
but no chain inside `{1}` starts at `2`. -/
example : MonicSeparates (ZMod 2) ((fun n ↦ cyclotomic n (ZMod 2)) '' {2})
      ((fun n ↦ cyclotomic n (ZMod 2)) '' {1}) ∧
    ¬∃ m ∈ ({2} : Set ℕ), ReflTransGen
      (fun a b ↦ a ∈ ({1} : Set ℕ) ∧ b ∈ ({1} : Set ℕ) ∧ CycloAdjacent (ZMod 2) a b) m 1 := by
  constructor
  · have h : cyclotomic 2 (ZMod 2) = cyclotomic 1 (ZMod 2) := by
      rw [cyclotomic_two, cyclotomic_one, CharTwo.sub_eq_add]
    simp only [Set.image_singleton, h]
    exact .of_subset subset_rfl
  · rintro ⟨m, rfl, h⟩
    rcases h.cases_head with h | ⟨c, ⟨h, -⟩, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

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
    (Nat.prime_of_mem_primeFactors hp).isHausdorff_int_span_singleton

end TauCeti.Examples
