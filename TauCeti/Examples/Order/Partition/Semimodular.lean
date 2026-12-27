/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Grade
public import TauCeti.Order.Partition.Semimodular

/-!
# The partitions of a four-element set are semimodular but not modular

The partitions `01|23` and `02|13` of `{0, 1, 2, 3}` have rank `2` each, while their meet has rank
`0` and their join has rank `3`. So the rank inequality `ρ(P ⊓ Q) + ρ(P ⊔ Q) ≤ ρ(P) + ρ(Q)` of an
upper semimodular lattice is strict here, and the lattice of partitions of `{0, 1, 2, 3}` is not
modular.
-/

public section

open Finset

namespace TauCeti.Examples.PartitionSemimodular

/-- The partition `01|23`. -/
def pairs₁ : Finpartition (univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2, 3}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- The partition `02|13`. -/
def pairs₂ : Finpartition (univ : Finset (Fin 4)) where
  parts := {{0, 2}, {1, 3}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- The partition `01|2|3`. -/
def onePair : Finpartition (univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2}, {3}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- The common refinement of `01|23` and `02|13` is the partition into singletons. -/
theorem pairs₁_inf_pairs₂ : pairs₁ ⊓ pairs₂ = ⊥ := le_bot_iff.1 (by decide)

/-- The partition with one part covers `02|13`. -/
theorem pairs₂_covBy_top : pairs₂ ⋖ ⊤ :=
  Finpartition.covBy_iff_le_and_card.2 ⟨le_top, by decide⟩

/-- The join of `02|13` with any partition that does not refine it is the partition with one
part. -/
theorem sup_pairs₂_eq_top {P : Finpartition (univ : Finset (Fin 4))} (h : ¬P ≤ pairs₂) :
    P ⊔ pairs₂ = ⊤ :=
  (pairs₂_covBy_top.eq_or_eq le_sup_right le_top).resolve_left fun h' => h (sup_eq_right.1 h')

/-- Joining `02|13` with `01|2|3` already gives the partition with one part. -/
theorem onePair_sup_pairs₂ : onePair ⊔ pairs₂ = ⊤ :=
  sup_pairs₂_eq_top (by decide)

/-- The partition `01|2|3` refines `01|23`. -/
theorem onePair_le_pairs₁ : onePair ≤ pairs₁ := by decide

/-- The join of `01|23` and `02|13` is the partition with one part. -/
theorem pairs₁_sup_pairs₂ : pairs₁ ⊔ pairs₂ = ⊤ :=
  sup_pairs₂_eq_top (by decide)

example : IsUpperModularLattice (Finpartition (univ : Finset (Fin 4))) := inferInstance

/-- The rank inequality of a semimodular lattice is strict for `01|23` and `02|13`: it reads
`0 + 3 < 2 + 2`. -/
example : grade ℕ (pairs₁ ⊓ pairs₂) + grade ℕ (pairs₁ ⊔ pairs₂) <
    grade ℕ pairs₁ + grade ℕ pairs₂ := by
  rw [pairs₁_inf_pairs₂, pairs₁_sup_pairs₂, Finpartition.grade_top, Finpartition.grade_eq,
    Finpartition.grade_eq, Finpartition.grade_eq]
  decide

/-- The partitions of a four-element set do not form a modular lattice: `01|2|3` refines `01|23`,
but `(01|2|3 ⊔ 02|13) ⊓ 01|23 = 01|23`, while `01|2|3 ⊔ (02|13 ⊓ 01|23) = 01|2|3`. -/
example : ¬IsModularLattice (Finpartition (univ : Finset (Fin 4))) := fun _ => by
  have h := sup_inf_assoc_of_le pairs₂ onePair_le_pairs₁
  rw [onePair_sup_pairs₂, inf_comm pairs₂, pairs₁_inf_pairs₂, top_inf_eq, sup_bot_eq] at h
  exact absurd h (by decide)

end TauCeti.Examples.PartitionSemimodular
