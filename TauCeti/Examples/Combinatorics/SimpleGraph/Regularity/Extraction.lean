/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.Regularity.Extraction

/-!
# Regression examples: extraction of good sets

At height `1` the extraction is a single split: a set of `s > 0` vertices that is not `q⁻¹`-good
contains the leaves of a special tree of height `1`, the vertex without a vote and one leaf on
each side of it.
-/

open Finset SimpleGraph

-- A set of `s > 0` vertices that is not `q⁻¹`-good contains the leaves of a special tree of
-- height `1`.
example {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (hq : 0 < q) {X : Finset V}
    (hX : 0 < #X) (hg : ¬ G.IsGood (q : ℝ)⁻¹ X) : G.HasSpecialTreeIn (X : Set V) 1 := by
  refine (exists_isGood_or_hasSpecialTreeIn G hq hX 0 (by simp)).resolve_left ?_
  rintro ⟨j, hj, Y, hYX, hY, hYg⟩
  obtain rfl : j = 0 := Nat.le_zero.1 hj
  exact hg (eq_of_subset_of_card_le hYX (by simp [hY]) ▸ hYg)
