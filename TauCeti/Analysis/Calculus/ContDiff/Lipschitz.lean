/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Lipschitz bounds for `C¹` and `C²` maps

A map that is `C¹` on an open convex set, with derivative bounded by `C` there, is `C`-Lipschitz
on it (`ContDiffOn.lipschitzOnWith_of_norm_fderiv_le`): this is the mean value theorem
`Convex.lipschitzOnWith_of_nnNorm_fderiv_le`, with the differentiability read off from the
regularity. A map that is `C²` at a point is `C¹` near it, with Lipschitz derivative there
(`ContDiffAt.exists_lipschitzOnWith_fderiv`).

## Main declarations

* `ContDiffOn.lipschitzOnWith_of_norm_fderiv_le`: a `C¹` map on an open convex set with derivative
  bounded by `C` is `C`-Lipschitz there.
* `ContDiffAt.exists_lipschitzOnWith_fderiv`: near a point at which it is `C²`, a map is `C¹` and
  has Lipschitz derivative.
-/

public section

open Filter Set
open scoped NNReal Topology

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}

/-- **A `C¹` map with bounded derivative is Lipschitz.** On an open convex set `U`, a map that is
`C¹` on `U` with derivative of norm at most `C` there is `C`-Lipschitz on `U`. -/
theorem ContDiffOn.lipschitzOnWith_of_norm_fderiv_le [NormedSpace ℝ E] {U : Set E} {C : ℝ≥0}
    (hf : ContDiffOn 𝕜 1 f U) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hb : ∀ x ∈ U, ‖fderiv 𝕜 f x‖ ≤ C) : LipschitzOnWith C f U :=
  hUc.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := 𝕜)
    (fun _ hx ↦ (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
    fun x hx ↦ NNReal.coe_le_coe.1 (hb x hx)

/-- Near a point at which a map is `C²`, it is `C¹` and its derivative is Lipschitz. -/
theorem ContDiffAt.exists_lipschitzOnWith_fderiv {x : E} (hf : ContDiffAt 𝕜 2 f x) :
    ∃ L : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith L (fderiv 𝕜 f) t ∧ ∀ z ∈ t, ContDiffAt 𝕜 1 f z := by
  obtain ⟨L, t, ht, hL⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have h1 := (hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).eventually (by simp)
  exact ⟨L, t ∩ {z | ContDiffAt 𝕜 1 f z}, inter_mem ht h1, hL.mono inter_subset_left,
    fun z hz ↦ hz.2⟩
