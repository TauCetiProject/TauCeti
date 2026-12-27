/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.C0Ideal
public import TauCeti.Analysis.Normed.Lp.Indicator

/-!
# Indicator functions in `c₀`

The indicator function of a set, as an element of `ℓ^∞`, lies in `c₀` exactly when the set is finite
(`lp.indicatorOne_mem_c0Ideal_iff`).
-/

public section

open Filter Set Topology

namespace lp

/-- The indicator function of `s` lies in `c₀` if and only if `s` is finite. -/
@[simp high] -- Prefer finiteness of `s` to unfolding membership with `lp.mem_c0Ideal`.
theorem indicatorOne_mem_c0Ideal_iff {ι 𝕜 : Type*} [NormedField 𝕜] {s : Set ι} :
    indicatorOne 𝕜 s ∈ c0Ideal (fun _ : ι => 𝕜) ↔ s.Finite := by
  rw [mem_c0Ideal]
  refine ⟨fun h => ?_, fun h => tendsto_const_nhds.congr' ?_⟩
  · refine (eventually_cofinite.mp (h.eventually_lt_const one_pos)).subset fun k hk => ?_
    simp [hk]
  · filter_upwards [h.compl_mem_cofinite] with k hk
    simp [show k ∉ s from hk]

end lp
