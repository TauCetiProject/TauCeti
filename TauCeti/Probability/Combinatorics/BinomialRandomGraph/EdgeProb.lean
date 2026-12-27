/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval

/-!
# The edge probability `c / n` of a sparse random graph

The sparse binomial random graph on `n` vertices has edge probability `c / n`, so that a vertex has
about `c` neighbours on average. The number `c / n` is a probability only when `0 ≤ c ≤ n`, whereas
the random graph `G(n, p)` takes a parameter `p` of the unit interval. We therefore clip `c / n` to
`[0, 1]`. For `c ≥ 0` this changes nothing once `n ≥ c`, so it does not affect limits as `n → ∞`:
eventually `n * edgeProb c n = c`.

## Main definitions

* `TauCeti.RandomGraph.edgeProb`: the number `c / n`, clipped to `[0, 1]`.

## Main results

* `TauCeti.RandomGraph.coe_edgeProb_of_le`: `edgeProb c n = c / n` for `0 ≤ c ≤ n`.
* `TauCeti.RandomGraph.natCast_mul_edgeProb_le`: `n * edgeProb c n ≤ c` for `c ≥ 0`.
* `TauCeti.RandomGraph.eventually_natCast_mul_edgeProb_eq`,
  `TauCeti.RandomGraph.tendsto_natCast_mul_edgeProb`: for `c ≥ 0`, `n * edgeProb c n` is
  eventually equal to `c`, and hence tends to `c`.
-/

public section

open Filter unitInterval
open scoped Topology

namespace TauCeti.RandomGraph

/-- The edge probability `c / n` of a sparse random graph on `n` vertices, clipped to `[0, 1]`. It
is `c / n` for `0 ≤ c ≤ n`, and `0` for `n = 0`. -/
noncomputable def edgeProb (c : ℝ) (n : ℕ) : I :=
  Set.projIcc 0 1 zero_le_one (c / n)

theorem edgeProb_def (c : ℝ) (n : ℕ) : edgeProb c n = Set.projIcc 0 1 zero_le_one (c / n) :=
  (rfl)

theorem coe_edgeProb (c : ℝ) (n : ℕ) : (edgeProb c n : ℝ) = max 0 (min 1 (c / n)) :=
  Set.coe_projIcc ..

@[simp]
theorem edgeProb_zero_right (c : ℝ) : edgeProb c 0 = 0 :=
  Subtype.ext (by simp [coe_edgeProb])

@[simp]
theorem edgeProb_zero_left (n : ℕ) : edgeProb 0 n = 0 :=
  Subtype.ext (by simp [coe_edgeProb])

variable {c : ℝ} {n : ℕ}

/-- For `0 ≤ c ≤ n` the number `c / n` lies in `[0, 1]`, and clipping does not change it. -/
theorem coe_edgeProb_of_le (hc : 0 ≤ c) (hn : c ≤ n) : (edgeProb c n : ℝ) = c / n := by
  rw [edgeProb_def, Set.projIcc_of_mem _ ⟨by positivity, div_le_one_of_le₀ hn n.cast_nonneg⟩]

/-- For `c ≥ 0`, clipping only decreases `c / n`, so the product `n * edgeProb c n` is at most
`c`. -/
theorem natCast_mul_edgeProb_le (hc : 0 ≤ c) (n : ℕ) : n * (edgeProb c n : ℝ) ≤ c := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [coe_edgeProb, max_eq_right (le_min zero_le_one (by positivity)), ← le_div_iff₀' hn0]
  exact min_le_right _ _

/-- For `c ≥ 0`, the product `n * edgeProb c n` is equal to `c` for all large `n`. -/
theorem eventually_natCast_mul_edgeProb_eq (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, n * (edgeProb c n : ℝ) = c := by
  filter_upwards [eventually_ge_atTop ⌈c⌉₊, eventually_gt_atTop 0] with n hn hn0
  rw [coe_edgeProb_of_le hc (Nat.ceil_le.1 hn), mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn0.ne')]

/-- For `c ≥ 0`, the product `n * edgeProb c n` tends to `c`. -/
theorem tendsto_natCast_mul_edgeProb (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ n * (edgeProb c n : ℝ)) atTop (𝓝 c) :=
  tendsto_const_nhds.congr' ((eventually_natCast_mul_edgeProb_eq hc).mono fun _ h ↦ h.symm)

end TauCeti.RandomGraph
