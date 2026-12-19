/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Logic.Function.Iterate

/-!
# Iterates along pseudo-orbits

An `α`-*pseudo-orbit* of a map `f` is a sequence `x` with `dist (f (x n)) (x (n + 1)) < α` for
every `n`: each step follows `f` up to an error `α`. For a uniformly continuous map, the true
orbit of each point of a fine enough pseudo-orbit follows the pseudo-orbit for any prescribed
number of steps.

## Main results

* `UniformContinuous.exists_pos_forall_dist_iterate_lt`: along a fine enough pseudo-orbit of a
  uniformly continuous map, the first `N` iterates of each point stay close to the pseudo-orbit.
-/

public section

open Function

namespace UniformContinuous

variable {X : Type*} [PseudoMetricSpace X] {f : X → X}

/-- Along an `α`-pseudo-orbit `x` of a uniformly continuous map `f`, with `α` small enough in terms
of `N` and `γ > 0`, the first `N` iterates of each `x m` stay `γ`-close to the pseudo-orbit:
`dist (f^[r] (x m)) (x (m + r)) < γ` for `r ≤ N`. -/
theorem exists_pos_forall_dist_iterate_lt (hf : UniformContinuous f) (N : ℕ) {γ : ℝ}
    (hγ : 0 < γ) :
    ∃ α > 0, ∀ x : ℕ → X, (∀ n, dist (f (x n)) (x (n + 1)) < α) →
      ∀ m, ∀ r ≤ N, dist (f^[r] (x m)) (x (m + r)) < γ := by
  induction N generalizing γ with
  | zero =>
    refine ⟨1, one_pos, fun x _ m r hr ↦ ?_⟩
    obtain rfl := Nat.le_zero.1 hr
    simpa using hγ
  | succ N ih =>
    obtain ⟨η, hη, hηf⟩ := Metric.uniformContinuous_iff.1 hf (γ / 2) (half_pos hγ)
    obtain ⟨α, hα, hαx⟩ := ih hη
    refine ⟨min α (γ / 2), lt_min hα (half_pos hγ), fun x hx m r hr ↦ ?_⟩
    cases r with
    | zero => simpa using hγ
    | succ r =>
      have h₁ := hηf (hαx x (fun n ↦ (hx n).trans_le (min_le_left _ _)) m r (by omega))
      have h₂ := (hx (m + r)).trans_le (min_le_right _ _)
      calc dist (f^[r + 1] (x m)) (x (m + r + 1))
          ≤ dist (f (f^[r] (x m))) (f (x (m + r))) + dist (f (x (m + r))) (x (m + r + 1)) := by
            rw [iterate_succ_apply']
            exact dist_triangle _ _ _
        _ < γ / 2 + γ / 2 := add_lt_add h₁ h₂
        _ = γ := add_halves γ

end UniformContinuous
