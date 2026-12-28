/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Unit directions of collinear sets

A collinear set in a real normed affine space lies on a line `{r • e +ᵥ p}` whose direction `e` is a
unit vector. A set with at most one point lies on a line in every direction, so the direction space
has to be nontrivial.

## Main results

* `Collinear.exists_norm_eq_one_and_forall_eq_smul_vadd`: the unit direction of a collinear set.
-/

public section

/-- A collinear set lies on a line through any given one of its points, whose direction is a unit
vector. -/
theorem Collinear.exists_norm_eq_one_and_forall_eq_smul_vadd {V P : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Nontrivial V] [AddTorsor V P] {s : Set P} (hs : Collinear ℝ s) {p : P}
    (hp : p ∈ s) : ∃ e : V, ‖e‖ = 1 ∧ ∀ q ∈ s, ∃ r : ℝ, q = r • e +ᵥ p := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp).1 hs
  rcases eq_or_ne v 0 with rfl | hv0
  · obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
    refine ⟨e, he, fun q hq ↦ ⟨0, ?_⟩⟩
    obtain ⟨r, hr⟩ := hv q hq
    simpa using hr
  · refine ⟨(‖v‖⁻¹ : ℝ) • v, norm_smul_inv_norm hv0, fun q hq ↦ ?_⟩
    obtain ⟨r, hr⟩ := hv q hq
    refine ⟨r * ‖v‖, ?_⟩
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), mul_one, hr]
