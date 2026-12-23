/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HalfSpaceDomain
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Checks for half-space domains

* The set `{t ≥ 0, ‖x‖ < 1 + β t}` is a half-space domain, while the closed set
  `{t ≥ 0, ‖x‖ ≤ 1 + t}` is not one when `E ≠ 0`: it contains a point `(0, x)` with `‖x‖ = 1` but
  no neighbourhood of it in the initial slice.
* The half-space itself is a half-space domain although it is not open in `ℝ × E`, so half-space
  domains are not the open sets contained in the half-space.
* The half-space `[t₀ - 1, ∞) × E` is not a half-space domain for the initial time `t₀`.
-/

public section

open Set Topology Metric

namespace TauCeti.Examples

variable {E : Type*} [NormedAddCommGroup E]

/-- The set `{t ≥ 0, ‖x‖ < 1 + β t}`, whose lateral boundary moves with the speed `β`, is a
half-space domain. -/
theorem isHalfSpaceDomain_norm_lt (β : ℝ) :
    IsHalfSpaceDomain 0 {q : ℝ × E | 0 ≤ q.1 ∧ ‖q.2‖ < 1 + β * q.1} := by
  have h : IsOpen {q : ℝ × E | ‖q.2‖ < 1 + β * q.1} := isOpen_lt (by fun_prop) (by fun_prop)
  convert h.isHalfSpaceDomain_inter 0 using 1
  ext
  simp [and_comm]

/-- The closed set `{t ≥ 0, ‖x‖ ≤ 1 + t}` is not a half-space domain. -/
theorem not_isHalfSpaceDomain_norm_le [NormedSpace ℝ E] [Nontrivial E] :
    ¬ IsHalfSpaceDomain 0 {q : ℝ × E | 0 ≤ q.1 ∧ ‖q.2‖ ≤ 1 + q.1} := by
  intro h
  -- The initial slice is the closed unit ball, which is not open.
  have hopen : IsOpen (closedBall (0 : E) 1) := by
    convert h.isOpen_slice le_rfl using 1
    ext
    simp
  have h1 := hopen.interior_eq
  rw [interior_closedBall _ one_ne_zero] at h1
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  have h2 : x ∈ ball (0 : E) 1 := h1 ▸ (by simp [hx])
  simp [hx] at h2

/-- The half-space `[t₀, ∞) × E` is not open in `ℝ × E`, although it is a half-space domain by
`isHalfSpaceDomain_Ici_prod_univ`. -/
theorem not_isOpen_Ici_prod_univ (t₀ : ℝ) : ¬ IsOpen (Ici t₀ ×ˢ (univ : Set E)) := by
  intro h
  have h1 := (h.preimage (.prodMk_left (0 : E))).interior_eq
  simp only [mk_preimage_prod_left (mem_univ _), interior_Ici] at h1
  exact lt_irrefl t₀ (h1.symm.subset self_mem_Ici)

/-- An earlier half-space is not a half-space domain: domains lie after the initial time. -/
theorem not_isHalfSpaceDomain_Ici_sub_one (t₀ : ℝ) :
    ¬ IsHalfSpaceDomain t₀ (Ici (t₀ - 1) ×ˢ (univ : Set E)) := fun h ↦ by
  have := h.le_fst (p := (t₀ - 1, 0)) (by simp)
  simp only at this
  linarith

end TauCeti.Examples
