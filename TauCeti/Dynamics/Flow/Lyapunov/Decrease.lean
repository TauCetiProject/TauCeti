/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Uniform decrease of a Lyapunov function away from the rest points

Let `φ` be a flow of `ℝ` and `f` a continuous function that decreases strictly along every orbit
that is not a rest point. On a compact set without rest points the decrease is uniform: in a given
time `τ > 0`, forward and backward, `f` changes by at least some `m > 0` which does not depend on
the point.

## Main results

* `Flow.exists_pos_forall_le_sub_of_isCompact`: the uniform decrease on a compact set.
-/

public section

open Set

namespace Flow

variable {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {f : X → ℝ}

/-- **Uniform decrease on compact sets.** If the continuous function `f` decreases strictly along
every orbit that is not a rest point, and the compact set `K` contains no rest point, then `f`
decreases by at least some `m > 0` during the time `τ` before and during the time `τ` after every
point of `K`. -/
theorem exists_pos_forall_le_sub_of_isCompact
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f) {K : Set X}
    (hK : IsCompact K) (hKφ : ∀ x ∈ K, ¬∀ t, φ t x = x) {τ : ℝ} (hτ : 0 < τ) :
    ∃ m > 0, ∀ x ∈ K, m ≤ f x - f (φ τ x) ∧ m ≤ f (φ (-τ) x) - f x := by
  have hφ (t : ℝ) : Continuous fun x ↦ f (φ t x) :=
    hf.comp (φ.continuous continuous_const continuous_id)
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le'
    (f := fun x ↦ min (f x - f (φ τ x)) (f (φ (-τ) x) - f x)) (a := 0)
    ((hf.sub (hφ τ)).min ((hφ (-τ)).sub hf)).continuousOn fun x hx ↦ by
      have hanti := strictAnti_apply_of_not_forall_eq hlt (hKφ x hx)
      have h₁ := hanti hτ
      have h₂ := hanti (neg_lt_zero.2 hτ)
      simp only [φ.map_zero_apply] at h₁ h₂
      exact lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)
  exact ⟨m, hm, fun x hx ↦ le_min_iff.1 (hmK x hx)⟩

end Flow
