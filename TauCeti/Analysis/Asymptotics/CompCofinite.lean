/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Little-o estimates along indices that need not tend to infinity

An estimate `b j = o(g j)` can be read along indices `k i` that tend to the filter of the estimate
(`Asymptotics.IsLittleO.comp_tendsto`). For an estimate along the cofinite filter, for example as
`j → ∞` in `ℕ`, the indices need not tend to anything: each bound for `b` fails for finitely many
indices only, on which `b` is bounded. So `b (k i) = o(h i)` still holds for a function `h` that
dominates `g (k i)` and whose norm tends to infinity (`Asymptotics.IsLittleO.comp_of_isBigO`).
-/

public section

open Filter

namespace Asymptotics

/-- If `b j = o(g j)` along the cofinite filter, `g (k i) = O(h i)` and `‖h i‖ → ∞`, then
`b (k i) = o(h i)`, for arbitrary indices `k i`. For indices in `ℕ`, the cofinite filter is `atTop`
(`Nat.cofinite_eq_atTop`). -/
theorem IsLittleO.comp_of_isBigO {ι κ E F G : Type*} [Norm E] [Norm F] [Norm G] {b : κ → E}
    {g : κ → F} {h : ι → G} {l : Filter ι} {k : ι → κ} (hb : b =o[cofinite] g)
    (hk : (fun i ↦ g (k i)) =O[l] h) (hh : Tendsto (fun i ↦ ‖h i‖) l atTop) :
    (fun i ↦ b (k i)) =o[l] h := by
  obtain ⟨C, hkC⟩ := isBigO_iff.1 hk
  have hC : 0 < |C| + 1 := by positivity
  refine isLittleO_iff.2 fun c hc ↦ ?_
  have hfin := eventually_cofinite.1 (isLittleO_iff.1 hb (div_pos hc hC))
  -- The finitely many terms at which the bound `c / (|C| + 1)` fails are at most `B`.
  obtain ⟨B, hB⟩ := (hfin.image fun j ↦ ‖b j‖).bddAbove
  filter_upwards [hkC, hh.eventually_ge_atTop (B / c), hh.eventually_ge_atTop 0]
    with i hi hBi h0
  by_cases hki : ‖b (k i)‖ ≤ c / (|C| + 1) * ‖g (k i)‖
  · calc ‖b (k i)‖ ≤ c / (|C| + 1) * ‖g (k i)‖ := hki
      _ ≤ c / (|C| + 1) * ((|C| + 1) * ‖h i‖) := by
        gcongr
        exact hi.trans (by gcongr; exact (le_abs_self C).trans (lt_add_one _).le)
      _ = c * ‖h i‖ := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  · exact (hB ⟨k i, hki, rfl⟩).trans ((div_le_iff₀' hc).1 hBi)

end Asymptotics
