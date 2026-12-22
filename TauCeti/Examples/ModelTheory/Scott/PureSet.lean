/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Scott.PureSet

/-!
# Regression examples: Scott heights of pure sets

Through public statements only, these examples check that pure sets separate the external
Scott height from the internal Scott rank:

* the countably infinite pure set has Scott height `ω` and internal Scott rank `1`, so it attains
  the bound `scottHeight M ≤ internalScottRank M + ω`;
* the pure set with `m` elements has Scott height `m + 1`, the empty one included, so no bound of
  the Scott height by the internal Scott rank plus a fixed natural number holds;
* a pure set with three elements stabilizes externally at level `4` but not at level `3`.
-/

open FirstOrder TauCeti
open scoped Ordinal

attribute [local instance] Language.emptyStructure

-- The countably infinite pure set has Scott height `ω`.
example : scottHeight (L := Language.empty) ℕ = ω := by simp

-- It attains the bound of the Scott height by the internal Scott rank plus `ω`.
example :
    scottHeight (L := Language.empty) ℕ =
      internalScottRank (L := Language.empty) ℕ + ω := by
  simp

-- The pure set with `m` elements has Scott height `m + 1`.
example (m : ℕ) : scottHeight (L := Language.empty) (Fin m) = m + 1 := by simp

-- The empty pure set has Scott height `1`: at level `0` it is equivalent to a singleton.
example : scottHeight (L := Language.empty) Empty = 1 := by simp

-- No bound of the Scott height by the internal Scott rank plus a natural number `n` holds.
example (n : ℕ) :
    ¬ scottHeight (L := Language.empty) (Fin (n + 1)) ≤
      internalScottRank (L := Language.empty) (Fin (n + 1)) + n := by
  simp only [scottHeight_empty_eq_natCard_add_one, Nat.card_fin, internalScottRank_empty,
    not_le]
  norm_cast
  omega

-- A pure set with three elements stabilizes externally at level `4` but not at level `3`.
example :
    StabilizesCompletely (L := Language.empty) (Fin 3) (4 : Ordinal.{0}) ∧
      ¬ StabilizesCompletely (L := Language.empty) (Fin 3) (3 : Ordinal.{0}) := by
  simp only [stabilizesCompletely_empty_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Nat.cast_le]
  refine ⟨fun k hk => ?_, fun h => (h 3 le_rfl).false⟩
  exact_mod_cast Nat.lt_succ_of_le hk
