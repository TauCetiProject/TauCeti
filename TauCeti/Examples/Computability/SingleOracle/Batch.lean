/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.SingleOracle.Batch

/-!
# Two oracle queries with different uses

Queries at addresses zero and five have uses one and six. Agreement below six preserves
both runs. Even agreement below five can leave the second query with a different output.
-/

open TauCeti.Oracle.Single Code

-- Both queries initially return zero. Agreement below six suffices at all later fuels.
example {τ : ℕ → Option ℕ} (h : Set.EqOn (fun _ => some 0) τ (Set.Iio 6)) :
    ∀ i ∈ ({0, 5} : Finset ℕ), ∀ t ≥ i + 1, evaln τ t oracle i = some ⟨0, i + 1⟩ := by
  apply forall_evaln_eq_some_of_eqOn_sup_use (σ := fun _ => some 0)
    (d := fun i => ⟨0, i + 1⟩)
  · intro i _
    simp
  · simpa using h

-- Changing only the answer at five preserves the first run and changes the second.
example :
    ∃ τ : ℕ → Option ℕ, Set.EqOn (fun _ => some 0) τ (Set.Iio 5) ∧
      evaln τ 6 oracle 0 = some ⟨0, 1⟩ ∧ evaln τ 6 oracle 5 = some ⟨1, 6⟩ := by
  refine ⟨fun n => if n = 5 then some 1 else some 0, ?_, ?_, ?_⟩
  · intro n hn
    simp [(Set.mem_Iio.mp hn).ne]
  · simp
  · simp
