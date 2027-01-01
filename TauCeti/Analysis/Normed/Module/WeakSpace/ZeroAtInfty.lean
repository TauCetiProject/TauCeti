/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Analysis.Normed.Module.Dual.JamesBoundary
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Weak convergence of sequences in `C₀(X, 𝕜)`

A sequence of real or complex functions vanishing at infinity on a topological space converges
weakly if and only if it is bounded for the supremum norm and converges pointwise
(`ZeroAtInftyContinuousMap.tendsto_toWeakSpace_iff`). No local compactness or separation
assumption on the space is needed.

Every `f : C₀(X, 𝕜)` attains its norm at a point, so the multiples of point evaluations by scalars
of norm at most `1` form a James boundary of `C₀(X, 𝕜)`, and the statement is a case of the
Rainwater–Simons theorem `TauCeti.tendsto_toWeakSpace_of_forall_mem_tendsto`.
-/

public section

open Bornology Filter Set Topology
open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]

/-- **Weak convergence in `C₀(X, 𝕜)`.** A sequence of functions vanishing at infinity converges
weakly to `f` exactly when it is norm bounded and converges pointwise to `f`. -/
theorem tendsto_toWeakSpace_iff {u : ℕ → C₀(X, 𝕜)} {f : C₀(X, 𝕜)} :
    Tendsto (fun n ↦ toWeakSpace 𝕜 C₀(X, 𝕜) (u n)) atTop (𝓝 (toWeakSpace 𝕜 C₀(X, 𝕜) f)) ↔
      IsBounded (range u) ∧ ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) := by
  refine ⟨fun h ↦ ⟨h.isBounded_range_of_toWeakSpace, fun x ↦ ?_⟩, fun ⟨hu, h⟩ ↦ ?_⟩
  · simpa using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 h (evalCLM 𝕜 x)
  · rcases isEmpty_or_nonempty X with hX | hX
    · simpa only [eq_of_empty _ f] using tendsto_const_nhds
    refine TauCeti.tendsto_toWeakSpace_of_forall_mem_tendsto
      (B := {φ | ∃ (c : 𝕜) (x : X), ‖c‖ ≤ 1 ∧ φ = c • evalCLM 𝕜 x}) ?_ (fun g ↦ ?_) hu ?_
    · rintro _ ⟨c, x, hc, rfl⟩
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
      simpa using mul_le_mul hc (norm_coe_le_norm g x) (norm_nonneg _) zero_le_one
    · obtain ⟨x, hx⟩ := exists_norm_coe_eq_norm g
      obtain ⟨c, hc, hcg⟩ := RCLike.exists_norm_eq_mul_self (g x)
      exact ⟨_, ⟨c, x, hc.le, rfl⟩, by simp [← hcg, hx]⟩
    · rintro _ ⟨c, x, -, rfl⟩
      simpa using (h x).const_mul c

end ZeroAtInftyContinuousMap
