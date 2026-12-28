/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Avoiding small sets by orbits of units

An infinite-order unit has an injective forward orbit through every unit. An infinite quotient
by its cyclic subgroup guarantees a full orbit disjoint from any finite set. In an uncountable
group with zero, a full orbit can avoid any countable set. These avoidance results give framing
points for rational difference systems whose orbits miss prescribed singularities.
-/

public section

namespace Units

/-- A non-torsion unit has an injective forward orbit through every unit. -/
theorem injective_pow_mul_of_not_isOfFinOrder {M : Type*} [Monoid M] (q : Mˣ) {z₀ : Mˣ}
    (hq : ¬ IsOfFinOrder q) :
    Function.Injective fun k : ℕ ↦ (q : M) ^ k * (z₀ : M) := fun _ _ hjk ↦
  (injective_pow_iff_not_isOfFinOrder.mpr hq) (mul_right_cancel (b := z₀) (Units.ext (by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using hjk)))

variable {K : Type*}

/-- Avoidance along the full orbit of a unit implies avoidance along its forward orbit. -/
theorem forall_pow_mul_notMem_of_forall_zpow_mul_notMem [Monoid K] (q : Kˣ) {z₀ : Kˣ} {S : Set K}
    (h : ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ S) :
    ∀ k : ℕ, (q : K) ^ k * (z₀ : K) ∉ S := fun k ↦ by
  simpa only [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val] using h (k : ℤ)

/-- When `Kˣ ⧸ Subgroup.zpowers q` is infinite, every finite set `S ⊆ K` is disjoint from some
full `q^ℤ`-orbit in `Kˣ`. -/
theorem exists_forall_zpow_mul_notMem_of_finite [CommMonoid K] (q : Kˣ)
    [Infinite (Kˣ ⧸ Subgroup.zpowers q)] {S : Set K} (hS : S.Finite) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ S := by
  let T : Set (Kˣ ⧸ Subgroup.zpowers q) :=
    QuotientGroup.mk '' ((Units.val : Kˣ → K) ⁻¹' S)
  have hT : T.Finite := (hS.preimage Units.val_injective.injOn).image _
  obtain ⟨c, hc⟩ := hT.exists_notMem
  obtain ⟨z₀, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨z₀, fun k hk ↦ hc ⟨q ^ k * z₀, hk, ?_⟩⟩
  rw [mul_comm (q ^ k) z₀]
  exact QuotientGroup.mk_mul_of_mem z₀ (Subgroup.zpow_mem_zpowers q k)

/-- In an uncountable group with zero `K`, every countable set `S ⊆ K` is disjoint from some full
`q^ℤ`-orbit in `Kˣ`. -/
theorem exists_forall_zpow_mul_notMem_of_countable [GroupWithZero K] (q : Kˣ) [Uncountable K]
    {S : Set K} (hS : S.Countable) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ S := by
  let bad : Set K := {0} ∪ ⋃ k : ℤ, (fun x : K ↦ ((q ^ (-k) : Kˣ) : K) * x) '' S
  have hbad : bad.Countable :=
    (Set.countable_singleton 0).union (Set.countable_iUnion fun _ ↦ hS.image _)
  have hne : ∃ z : K, z ∉ bad := by
    by_contra hall
    push Not at hall
    have huniv : bad = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv, Set.countable_univ_iff] at hbad
    exact not_countable_iff.mpr inferInstance hbad
  obtain ⟨z, hz⟩ := hne
  have hz₀ : z ≠ 0 := fun h ↦ hz (Or.inl h)
  refine ⟨Units.mk0 z hz₀, fun k hk ↦ hz (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩))⟩
  refine ⟨((q ^ k * Units.mk0 z hz₀ : Kˣ) : K), hk, ?_⟩
  dsimp only
  rw [← Units.val_mul]
  simp only [zpow_neg, _root_.inv_mul_cancel_left, Units.val_mk0]

end Units
