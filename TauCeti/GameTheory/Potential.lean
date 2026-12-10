/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import TauCeti.GameTheory.PureNash
import Mathlib.Data.Set.Card
import TauCeti.Logic.Function.Update

/-!
# Potential games

A cost game assigns to each player `i` and each pure profile `a : ∀ i, A i` the cost `C i a`,
which player `i` minimizes. A unilateral deviation of player `i` to `b` is
`Function.update a i b`. A potential is one function on profiles that follows the cost changes
of unilateral deviations, exactly or in sign. Pure Nash equilibria of a cost game are the pure
Nash equilibria `TauCeti.IsPureNashEquilibrium` of the payoffs `OrderDual.toDual (C i a)` with
unrestricted strategy sets: a lower cost is a higher payoff.

## Main definitions

* `TauCeti.IsExactPotential C Φ`: each unilateral deviation changes the cost of the deviator and
  `Φ` by the same amount.
* `TauCeti.IsOrdinalPotential C Φ`: a unilateral deviation strictly lowers the cost of the
  deviator exactly when it strictly lowers `Φ`.
* `TauCeti.IsGeneralizedOrdinalPotential C Φ`: a unilateral deviation that strictly lowers the
  cost of the deviator strictly lowers `Φ`.
* `TauCeti.IsImprovementStep C a a'`: one player changes its own strategy and strictly lowers
  its cost.
* `TauCeti.HasFiniteImprovementProperty C`: no infinite sequence of improvement steps exists.

## Main statements

* `TauCeti.IsExactPotential.isOrdinalPotential` and
  `TauCeti.IsOrdinalPotential.isGeneralizedOrdinalPotential`.
* `TauCeti.IsExactPotential.isPureNashEquilibrium_iff`: with an exact potential `Φ`, a profile
  is a pure Nash equilibrium exactly when no unilateral deviation lowers `Φ`.
* `TauCeti.isExactPotential_iff_sub_update_eq`: `Φ` is an exact potential exactly when no
  `C i - Φ` changes under a deviation of player `i`.
* `TauCeti.IsExactPotential.exists_eq_add_const`: with finitely many players, two exact
  potentials of one game differ by a constant.
* `TauCeti.exists_isPureNashEquilibrium_of_isGeneralizedOrdinalPotential`: a game with finitely
  many players, finite nonempty strategy sets and a generalized ordinal potential has a pure
  Nash equilibrium.
* `TauCeti.hasFiniteImprovementProperty_iff`: with finitely many players and finite strategy
  sets, a game has the finite improvement property exactly when it has a real-valued
  generalized ordinal potential.

## References

* Monderer and Shapley 1996.
-/

public section

namespace TauCeti

open Function

variable {N : Type*} [DecidableEq N] {A : N → Type*} {R T : Type*}

section Definitions

/-- `Φ` is an exact potential of the cost game `C`: each unilateral deviation changes the cost
of the deviating player and `Φ` by the same amount. -/
def IsExactPotential [Sub R] (C : N → (∀ i, A i) → R) (Φ : (∀ i, A i) → R) : Prop :=
  ∀ a i (b : A i), C i (update a i b) - C i a = Φ (update a i b) - Φ a

/-- `Φ` is an ordinal potential of the cost game `C`: a unilateral deviation strictly lowers the
cost of the deviating player exactly when it strictly lowers `Φ`. -/
def IsOrdinalPotential [LT R] [LT T] (C : N → (∀ i, A i) → R) (Φ : (∀ i, A i) → T) : Prop :=
  ∀ a i (b : A i), C i (update a i b) < C i a ↔ Φ (update a i b) < Φ a

/-- `Φ` is a generalized ordinal potential of the cost game `C`: a unilateral deviation that
strictly lowers the cost of the deviating player strictly lowers `Φ`. -/
def IsGeneralizedOrdinalPotential [LT R] [LT T] (C : N → (∀ i, A i) → R)
    (Φ : (∀ i, A i) → T) : Prop :=
  ∀ a i (b : A i), C i (update a i b) < C i a → Φ (update a i b) < Φ a

/-- An improvement step of the cost game `C` from `a` to `a'`: one player changes only its own
strategy and strictly lowers its cost. -/
def IsImprovementStep [LT R] (C : N → (∀ i, A i) → R) (a a' : ∀ i, A i) : Prop :=
  ∃ i, ∃ b : A i, a' = update a i b ∧ C i a' < C i a

/-- The cost game `C` has the finite improvement property: no infinite sequence of profiles
has an improvement step from each term to the next. -/
def HasFiniteImprovementProperty [LT R] (C : N → (∀ i, A i) → R) : Prop :=
  ¬ ∃ s : ℕ → ∀ i, A i, ∀ k, IsImprovementStep C (s k) (s (k + 1))

end Definitions

variable {C : N → (∀ i, A i) → R}

section Characterizations

/-- Unfolding lemma for `IsExactPotential`. -/
theorem isExactPotential_iff [Sub R] {Φ : (∀ i, A i) → R} :
    IsExactPotential C Φ ↔
      ∀ a i (b : A i), C i (update a i b) - C i a = Φ (update a i b) - Φ a :=
  Iff.rfl

/-- A unilateral deviation changes the cost of the deviating player and an exact potential by
the same amount. -/
theorem IsExactPotential.sub_eq [Sub R] {Φ : (∀ i, A i) → R} (h : IsExactPotential C Φ)
    (a : ∀ i, A i) (i : N) (b : A i) :
    C i (update a i b) - C i a = Φ (update a i b) - Φ a :=
  h a i b

/-- Unfolding lemma for `IsOrdinalPotential`. -/
theorem isOrdinalPotential_iff [LT R] [LT T] {Φ : (∀ i, A i) → T} :
    IsOrdinalPotential C Φ ↔
      ∀ a i (b : A i), C i (update a i b) < C i a ↔ Φ (update a i b) < Φ a :=
  Iff.rfl

/-- A unilateral deviation strictly lowers the cost of the deviating player exactly when it
strictly lowers an ordinal potential. -/
theorem IsOrdinalPotential.lt_iff [LT R] [LT T] {Φ : (∀ i, A i) → T}
    (h : IsOrdinalPotential C Φ) (a : ∀ i, A i) (i : N) (b : A i) :
    C i (update a i b) < C i a ↔ Φ (update a i b) < Φ a :=
  h a i b

/-- Unfolding lemma for `IsGeneralizedOrdinalPotential`. -/
theorem isGeneralizedOrdinalPotential_iff [LT R] [LT T] {Φ : (∀ i, A i) → T} :
    IsGeneralizedOrdinalPotential C Φ ↔
      ∀ a i (b : A i), C i (update a i b) < C i a → Φ (update a i b) < Φ a :=
  Iff.rfl

/-- A unilateral deviation that strictly lowers the cost of the deviating player strictly
lowers a generalized ordinal potential. -/
theorem IsGeneralizedOrdinalPotential.lt_of_lt [LT R] [LT T] {Φ : (∀ i, A i) → T}
    (h : IsGeneralizedOrdinalPotential C Φ) {a : ∀ i, A i} {i : N} {b : A i}
    (hlt : C i (update a i b) < C i a) : Φ (update a i b) < Φ a :=
  h a i b hlt

/-- Unfolding lemma for `IsImprovementStep`. -/
theorem isImprovementStep_iff [LT R] {a a' : ∀ i, A i} :
    IsImprovementStep C a a' ↔ ∃ i, ∃ b : A i, a' = update a i b ∧ C i a' < C i a :=
  Iff.rfl

/-- A unilateral deviation that strictly lowers the cost of the deviating player is an
improvement step. -/
theorem isImprovementStep_update [LT R] {a : ∀ i, A i} {i : N} {b : A i}
    (h : C i (update a i b) < C i a) : IsImprovementStep C a (update a i b) :=
  ⟨i, b, rfl, h⟩

/-- Unfolding lemma for `HasFiniteImprovementProperty`. -/
theorem hasFiniteImprovementProperty_iff_not_exists [LT R] :
    HasFiniteImprovementProperty C ↔
      ¬ ∃ s : ℕ → ∀ i, A i, ∀ k, IsImprovementStep C (s k) (s (k + 1)) :=
  Iff.rfl

/-- The finite improvement property says that the converse of the improvement step relation is
well founded. -/
theorem hasFiniteImprovementProperty_iff_wellFounded [LT R] :
    HasFiniteImprovementProperty C ↔ WellFounded (swap (IsImprovementStep C)) := by
  simp only [wellFounded_iff_isEmpty_descending_chain, isEmpty_subtype,
    hasFiniteImprovementProperty_iff_not_exists, not_exists, Function.swap]

end Characterizations

section Exact

variable {Φ Ψ : (∀ i, A i) → R}

/-- An exact potential is an ordinal potential. -/
theorem IsExactPotential.isOrdinalPotential [AddGroup R] [LT R] [AddRightStrictMono R]
    (h : IsExactPotential C Φ) : IsOrdinalPotential C Φ :=
  isOrdinalPotential_iff.2 fun a i b ↦ by rw [← sub_neg, h.sub_eq, sub_neg]

/-- An ordinal potential is a generalized ordinal potential. -/
theorem IsOrdinalPotential.isGeneralizedOrdinalPotential [LT R] [LT T] {Φ : (∀ i, A i) → T}
    (h : IsOrdinalPotential C Φ) : IsGeneralizedOrdinalPotential C Φ :=
  isGeneralizedOrdinalPotential_iff.2 fun a i b ↦ (h.lt_iff a i b).1

/-- With an exact potential `Φ`, a profile is a pure Nash equilibrium of the cost game `C`
exactly when no unilateral deviation lowers `Φ`. -/
theorem IsExactPotential.isPureNashEquilibrium_iff [AddGroup R] [LE R] [AddRightMono R]
    (h : IsExactPotential C Φ) {a : ∀ i, A i} :
    IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (C i x)) a ↔
      ∀ i (b : A i), Φ a ≤ Φ (update a i b) := by
  rw [isPureNashEquilibrium_univ_iff]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ ?_
  rw [OrderDual.toDual_le_toDual, ← sub_nonneg, h.sub_eq, sub_nonneg]

/-- `Φ` is an exact potential of `C` exactly when, for each player `i`, the function `C i - Φ`
does not change under a deviation of player `i`: the game is the sum of the coordination game
with cost `Φ` for all players and a game in which no cost depends on the strategy of its own
player. -/
theorem isExactPotential_iff_sub_update_eq [AddCommGroup R] :
    IsExactPotential C Φ ↔
      ∀ a i (b : A i), C i (update a i b) - Φ (update a i b) = C i a - Φ a := by
  simp only [isExactPotential_iff, sub_eq_sub_iff_sub_eq_sub]

/-- With finitely many players, two exact potentials of the same cost game differ by a
constant. -/
theorem IsExactPotential.exists_eq_add_const [Finite N] [AddGroup R]
    (hΦ : IsExactPotential C Φ) (hΨ : IsExactPotential C Ψ) : ∃ c, ∀ a, Φ a = Ψ a + c := by
  rcases isEmpty_or_nonempty (∀ i, A i) with hA | ⟨⟨a₀⟩⟩
  · exact ⟨0, fun a ↦ hA.elim a⟩
  have hupdate (a : ∀ i, A i) (i : N) (b : A i) :
      -Ψ (update a i b) + Φ (update a i b) = -Ψ a + Φ a := by
    have h := (hΦ.sub_eq a i b).symm.trans (hΨ.sub_eq a i b)
    rw [sub_eq_iff_eq_add, sub_eq_add_neg, add_assoc] at h
    rw [h, neg_add_cancel_left]
  refine ⟨-Ψ a₀ + Φ a₀, fun a ↦ ?_⟩
  rw [← neg_add_eq_iff_eq_add,
    apply_eq_apply_of_forall_update_eq (F := fun x ↦ -Ψ x + Φ x) hupdate a a₀]

end Exact

section Improvement

variable {Φ : (∀ i, A i) → T}

/-- An improvement step strictly lowers a generalized ordinal potential. -/
theorem IsGeneralizedOrdinalPotential.lt_of_isImprovementStep [LT R] [LT T]
    (hΦ : IsGeneralizedOrdinalPotential C Φ) {a a' : ∀ i, A i}
    (h : IsImprovementStep C a a') : Φ a' < Φ a := by
  obtain ⟨i, b, rfl, hlt⟩ := isImprovementStep_iff.1 h
  exact hΦ.lt_of_lt hlt

/-- Composing a generalized ordinal potential with a strictly monotone map gives a generalized
ordinal potential. -/
theorem IsGeneralizedOrdinalPotential.comp [LT R] [Preorder T] {S : Type*} [Preorder S]
    {f : T → S} (hΦ : IsGeneralizedOrdinalPotential C Φ) (hf : StrictMono f) :
    IsGeneralizedOrdinalPotential C (f ∘ Φ) :=
  isGeneralizedOrdinalPotential_iff.2 fun _ _ _ hlt ↦ hf (hΦ.lt_of_lt hlt)

/-- With finitely many players and finite strategy sets, a game with a generalized ordinal
potential has the finite improvement property. -/
theorem IsGeneralizedOrdinalPotential.hasFiniteImprovementProperty [Finite N]
    [∀ i, Finite (A i)] [LT R] [Preorder T] (hΦ : IsGeneralizedOrdinalPotential C Φ) :
    HasFiniteImprovementProperty C := by
  refine hasFiniteImprovementProperty_iff_not_exists.2 fun ⟨s, hs⟩ ↦ ?_
  have hanti : StrictAnti (Φ ∘ s) :=
    strictAnti_nat_of_succ_lt fun k ↦ hΦ.lt_of_isImprovementStep (hs k)
  exact not_injective_infinite_finite s hanti.injective.of_comp

/-- A game with the finite improvement property and at least one profile has a pure Nash
equilibrium. -/
theorem HasFiniteImprovementProperty.exists_isPureNashEquilibrium [LinearOrder R]
    [Nonempty (∀ i, A i)] (h : HasFiniteImprovementProperty C) :
    ∃ a, IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (C i x)) a := by
  -- A minimal profile of the well-founded relation has no improvement step from it.
  obtain ⟨a, -, ha⟩ :=
    (hasFiniteImprovementProperty_iff_wellFounded.1 h).has_min Set.univ Set.univ_nonempty
  refine ⟨a, isPureNashEquilibrium_univ_iff.2 fun i b ↦ ?_⟩
  rw [OrderDual.toDual_le_toDual]
  -- `ha` is stated with `swap (IsImprovementStep C) x a`, which is `IsImprovementStep C a x`.
  exact not_lt.1 fun hlt ↦ ha _ (Set.mem_univ _) (isImprovementStep_update hlt)

/-- A game with finitely many players, finite nonempty strategy sets and a generalized ordinal
potential has a pure Nash equilibrium. -/
theorem exists_isPureNashEquilibrium_of_isGeneralizedOrdinalPotential [Finite N]
    [∀ i, Finite (A i)] [Nonempty (∀ i, A i)] [LinearOrder R] [Preorder T]
    (hΦ : IsGeneralizedOrdinalPotential C Φ) :
    ∃ a, IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (C i x)) a :=
  hΦ.hasFiniteImprovementProperty.exists_isPureNashEquilibrium

/-- With finitely many players and finite strategy sets, a game with the finite improvement
property has a generalized ordinal potential with values in `ℕ`. -/
theorem HasFiniteImprovementProperty.exists_isGeneralizedOrdinalPotential [Finite N]
    [∀ i, Finite (A i)] [LT R] (h : HasFiniteImprovementProperty C) :
    ∃ Φ : (∀ i, A i) → ℕ, IsGeneralizedOrdinalPotential C Φ := by
  -- The potential of `a` is the number of profiles that a nonempty finite sequence of
  -- improvement steps reaches from `a`.
  have hwf := (hasFiniteImprovementProperty_iff_wellFounded.1 h).transGen
  refine ⟨fun a ↦ {x | Relation.TransGen (swap (IsImprovementStep C)) x a}.ncard,
    isGeneralizedOrdinalPotential_iff.2 fun a i b hlt ↦ Set.ncard_lt_ncard ?_⟩
  -- `swap (IsImprovementStep C) x a` is `IsImprovementStep C a x`.
  have hstep : swap (IsImprovementStep C) (update a i b) a := isImprovementStep_update hlt
  refine (Set.ssubset_iff_of_subset fun x hx ↦ Relation.TransGen.tail hx hstep).2
    ⟨update a i b, Relation.TransGen.single hstep, fun hx ↦ hwf.irrefl.irrefl _ hx⟩

/-- With finitely many players and finite strategy sets, a game has the finite improvement
property exactly when it has a real-valued generalized ordinal potential. -/
theorem hasFiniteImprovementProperty_iff [Finite N] [∀ i, Finite (A i)] [LT R] :
    HasFiniteImprovementProperty C ↔
      ∃ Φ : (∀ i, A i) → ℝ, IsGeneralizedOrdinalPotential C Φ := by
  refine ⟨fun h ↦ ?_, fun ⟨Φ, hΦ⟩ ↦ hΦ.hasFiniteImprovementProperty⟩
  obtain ⟨Φ, hΦ⟩ := h.exists_isGeneralizedOrdinalPotential
  exact ⟨_, hΦ.comp Nat.strictMono_cast⟩

end Improvement

end TauCeti
