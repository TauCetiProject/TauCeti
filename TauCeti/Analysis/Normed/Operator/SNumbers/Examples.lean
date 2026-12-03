/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.Analysis.Normed.Operator.SNumbers.Basic

/-!
# Examples of strict s-number values

`IsStrictSNumberSequence.apply_id_piLp` gives the comparison value `1` for the identity
on a finite scalar `PiLp` space at every index below its dimension. Non-strict s-number
sequences, such as Hilbert numbers, can take smaller values.
-/

public section

open scoped ENNReal

universe u

namespace TauCeti.SNumbers

/-- For `1 ≤ p`, a strict s-number sequence takes the value `1` on the identity of
`PiLp p (fun _ : ι ↦ 𝕜)` at every index below the cardinality of the finite index type `ι`. -/
theorem IsStrictSNumberSequence.apply_id_piLp {𝕜 ι : Type u} [NontriviallyNormedField 𝕜]
    [Fintype ι] {s : SNumberFamily 𝕜} (hs : IsStrictSNumberSequence s)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (hn : n < Fintype.card ι) :
    s (ContinuousLinearMap.id 𝕜 (PiLp p (fun _ : ι ↦ 𝕜))) n = 1 := by
  apply hs.normalize_of_lt_rank
  rw [(WithLp.linearEquiv p 𝕜 (ι → 𝕜)).rank_eq, rank_fun']
  exact_mod_cast hn

end TauCeti.SNumbers
