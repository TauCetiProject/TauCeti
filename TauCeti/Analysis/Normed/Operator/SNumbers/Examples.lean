/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Rank
public import TauCeti.Analysis.Normed.Operator.SNumbers.Basic

/-!
# Examples of strict s-number values

`IsStrictSNumberSequence.apply_id_lp` computes strict s-numbers of the identity on finite
`lp` spaces using identity normalization and the canonical equivalence with `PiLp`.
-/

public section

open scoped ENNReal

namespace TauCeti.SNumbers

/-- For `1 ≤ p`, a strict s-number sequence takes the value `1` on the identity of
`lp (fun _ : Fin m ↦ 𝕜) p` at every index `n < m`. -/
theorem IsStrictSNumberSequence.apply_id_lp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {s : SNumberFamily 𝕜} (hs : IsStrictSNumberSequence s) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n m : ℕ} (hn : n < m) :
    s (ContinuousLinearMap.id 𝕜 (lp (fun _ : Fin m ↦ 𝕜) p)) n = 1 := by
  apply hs.normalize_of_lt_rank
  rw [lp.rank_fin_fun]
  exact_mod_cast hn

end TauCeti.SNumbers
