/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Viterbi
import Mathlib.Tactic.NormNum

/-!
# Binary Viterbi scores

Start from a fair hidden state and use a binary symmetric transition and emission channel,
each with error probability `1/4`. After two false observations followed by a true observation,
the best path ending in either state has the same joint density.
-/

public section
namespace TauCeti.Examples.HMMViterbi

open scoped ENNReal

/-- The six terminal-state scores for a fair initial state, transition and emission error
probabilities of one quarter, and observations `false, false, true`.
The observation sequence beyond time two can be arbitrary. -/
theorem viterbi_binary_symmetric (M : HMM Bool Bool) (y : ℕ → Bool)
    (hinit : ∀ s, M.init s = ENNReal.ofReal (1 / 2))
    (htrans : ∀ r s, M.trans r s = ENNReal.ofReal (if r = s then 3 / 4 else 1 / 4))
    (hemit : ∀ s o, (M.dens s o : ℝ≥0∞) = ENNReal.ofReal (if s = o then 3 / 4 else 1 / 4))
    (h₀ : y 0 = false) (h₁ : y 1 = false) (h₂ : y 2 = true) :
    M.viterbi y 0 false = ENNReal.ofReal (3 / 8) ∧
    M.viterbi y 0 true = ENNReal.ofReal (1 / 8) ∧
    M.viterbi y 1 false = ENNReal.ofReal (27 / 128) ∧
    M.viterbi y 1 true = ENNReal.ofReal (3 / 128) ∧
    M.viterbi y 2 false = ENNReal.ofReal (81 / 2048) ∧
    M.viterbi y 2 true = ENNReal.ofReal (81 / 2048) := by
  norm_num [HMM.viterbi_succ, iSup_bool_eq, hinit, htrans, hemit, h₀, h₁, h₂,
    ← ENNReal.ofReal_mul, ← ENNReal.ofReal_max]

end TauCeti.Examples.HMMViterbi
