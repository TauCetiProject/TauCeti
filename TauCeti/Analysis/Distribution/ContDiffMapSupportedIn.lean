/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn

/-!
# Basic facts about functions supported in a compact set

Elementary properties of the space `𝓓^{n}_{K}(E, F)` of `C^n` functions `E → F` supported in a
compact set `K`.

## Main results

* `ContDiffMapSupportedIn.differentiable`: for `1 ≤ n`, the elements of `𝓓^{n}_{K}(E, F)` are
  differentiable.
* `ContDiffMapSupportedIn.eq_zero_of_not_finiteDimensional`: when `E` is infinite-dimensional,
  `𝓓^{n}_{K}(E, F)` is zero.
* `ContDiffMapSupportedIn.structureMapCLM_apply_eq_zero_of_notMem`: the structure maps, that is
  the derivatives of `f ∈ 𝓓^{n}_{K}(E, F)`, vanish off `K`.
* `ContDiffMapSupportedIn.isVonNBounded_iff`: bounded sets of `𝓓^{n}_{K}(E, F)` are those with
  uniformly bounded derivatives of each order at most `n`.
-/

public section

open Bornology TopologicalSpace
open scoped Distributions

namespace ContDiffMapSupportedIn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ∞} {K : Compacts E}

/-- For `1 ≤ n`, a `C^n` function supported in `K` is differentiable. -/
protected theorem differentiable (hn : 1 ≤ n) (f : 𝓓^{n}_{K}(E, F)) : Differentiable ℝ f :=
  f.contDiff.differentiable (by exact_mod_cast (one_ne_zero.bot_lt.trans_le hn).ne')

/-- When `E` is infinite-dimensional, every function in `𝓓^{n}_{K}(E, F)` is zero, since a
nonzero continuous function with compact support forces finite dimension (Riesz,
`HasCompactSupport.eq_zero_or_finiteDimensional`). -/
theorem eq_zero_of_not_finiteDimensional (hE : ¬FiniteDimensional ℝ E)
    (f : 𝓓^{n}_{K}(E, F)) : f = 0 :=
  DFunLike.coe_injective <|
    (f.hasCompactSupport.eq_zero_or_finiteDimensional ℝ f.continuous).resolve_right hE

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- The structure maps vanish off `K`. -/
theorem structureMapCLM_apply_eq_zero_of_notMem (i : ℕ) (f : 𝓓^{n}_{K}(E, F)) {x : E}
    (hx : x ∉ K) : structureMapCLM 𝕜 n i f x = 0 := by
  rw [structureMapCLM_apply]
  split_ifs
  · exact f.iteratedFDeriv_zero_on_compl hx
  · simp

variable {𝕜} in
/-- A set of functions in `𝓓^{n}_{K}(E, F)` is von Neumann bounded exactly when, for each order
`i ≤ n`, their derivatives of order `i` are bounded uniformly. -/
theorem isVonNBounded_iff {s : Set 𝓓^{n}_{K}(E, F)} :
    IsVonNBounded 𝕜 s ↔ ∀ i : ℕ, i ≤ n → ∃ R, ∀ f ∈ s, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ R := by
  rw [(ContDiffMapSupportedIn.withSeminorms 𝕜 E F n K).isVonNBounded_iff_seminorm_bounded]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨r, -, hr⟩ := h i
    exact ⟨r, fun f hf x ↦ (norm_iteratedFDeriv_apply_le_seminorm 𝕜 hi).trans (hr f hf).le⟩
  by_cases hi : i ≤ n
  · obtain ⟨R, hR⟩ := h i hi
    refine ⟨max R 0 + 1, by positivity, fun f hf ↦ ?_⟩
    refine ((ContDiffMapSupportedIn.seminorm_le_iff 𝕜 (le_max_right R 0) i f).2
      fun _ x _ ↦ (hR f hf x).trans (le_max_left R 0)).trans_lt (lt_add_one _)
  · refine ⟨1, one_pos, fun f _ ↦ ?_⟩
    simp [ContDiffMapSupportedIn.seminorm_eq_bot_of_gt 𝕜 (not_le.1 hi)]

end ContDiffMapSupportedIn
