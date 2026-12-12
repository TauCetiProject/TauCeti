/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import TauCeti.GameTheory.PureNash

/-!
# Smooth games and the price of anarchy

Smoothness bounds the sum of the costs incurred when each player separately switches to
their strategy in a comparison profile. In a pure Nash equilibrium none of these deviations
lowers the deviator's cost. Combining the inequalities gives Roughgarden's bound against
every comparison profile, including those of zero social cost.

As in `TauCeti.GameTheory.Potential`, the payoff of each player is its cost in the order dual.

## References

* T. Roughgarden, *Intrinsic Robustness of the Price of Anarchy*, 2015,
  Definition 2.1 and Section 2.1.
-/

public section

namespace TauCeti

open Function

variable {N : Type*} [Fintype N] {A : N → Type*} {R : Type*}

/-- The total cost paid by all players at the profile `a`. -/
def socialCost [AddCommMonoid R] (C : N → (∀ i, A i) → R) (a : ∀ i, A i) : R :=
  ∑ i, C i a

theorem socialCost_eq_sum [AddCommMonoid R] (C : N → (∀ i, A i) → R) (a : ∀ i, A i) :
    socialCost C a = ∑ i, C i a := by rw [socialCost]

variable [DecidableEq N] {C : N → (∀ i, A i) → R} {a : ∀ i, A i} {lam mu : R}

/-- A cost game is `(lam, mu)`-smooth if the sum of the unilateral deviation costs from
`a` toward `o` is bounded by the indicated combination of the two social costs. -/
def IsSmooth [AddCommMonoid R] [Mul R] [LE R] (C : N → (∀ i, A i) → R) (lam mu : R) : Prop :=
  ∀ a o : ∀ i, A i,
    ∑ i, C i (update a i (o i)) ≤ lam * socialCost C o + mu * socialCost C a

theorem isSmooth_iff [AddCommMonoid R] [Mul R] [LE R] :
    IsSmooth C lam mu ↔ ∀ a o : ∀ i, A i,
      ∑ i, C i (update a i (o i)) ≤ lam * socialCost C o + mu * socialCost C a := Iff.rfl

/-- At equilibrium the sum of unilateral deviation costs dominates the social cost. -/
theorem IsPureNashEquilibrium.socialCost_le_sum_update
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    (ha : IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (C i x)) a)
    (o : ∀ i, A i) : socialCost C a ≤ ∑ i, C i (update a i (o i)) := by
  rw [socialCost_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ isPureNashEquilibrium_univ_iff.mp ha i (o i)

/-- Roughgarden's smoothness bound for a pure Nash equilibrium `a`, with no sign restriction
on the costs or on `lam`. The comparison profile `o` need not be optimal. -/
theorem IsSmooth.socialCost_le_of_isPureNashEquilibrium
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (h : IsSmooth C lam mu) (hmu : mu < 1)
    (ha : IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (C i x)) a)
    (o : ∀ i, A i) : socialCost C a ≤ lam / (1 - mu) * socialCost C o := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hmu), mul_comm, sub_mul, one_mul,
    sub_le_iff_le_add]
  exact (ha.socialCost_le_sum_update o).trans (isSmooth_iff.mp h a o)

end TauCeti
