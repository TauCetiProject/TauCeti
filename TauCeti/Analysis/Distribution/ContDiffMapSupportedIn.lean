/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Basic facts about functions supported in a compact set

Elementary properties of the space `𝓓^{n}_{K}(E, F)` of `C^n` functions `E → F` supported in a
compact set `K`.

## Main results

* `ContDiffMapSupportedIn.differentiable`: for `1 ≤ n`, the elements of `𝓓^{n}_{K}(E, F)` are
  differentiable.
* `ContDiffMapSupportedIn.eq_zero_of_not_finiteDimensional`: when `E` is infinite-dimensional,
  `𝓓^{n}_{K}(E, F)` is zero.
* `ContDiffMapSupportedIn.exists_eqOn_one_of_subset_interior`: any compact subset of the
  interior of `K` admits a cutoff supported in `K` and equal to one on that subset.
* `ContDiffMapSupportedIn.structureMapCLM_apply_eq_zero_of_notMem`: the structure maps, that is
  the derivatives of `f ∈ 𝓓^{n}_{K}(E, F)`, vanish off `K`.
* `ContDiffMapSupportedIn.isVonNBounded_iff`: bounded sets of `𝓓^{n}_{K}(E, F)` are those with
  uniformly bounded derivatives of each order at most `n`.
* `ContDiffMapSupportedIn.supSeminorm_eq_of_scalars`: the `C^k` seminorms over two nontrivially
  normed fields acting on `F` compatibly with its real structure coincide.
* `ContDiffMapSupportedIn.supSeminorm_postcompCLM_le`: postcomposition with `T` increases the
  `C^k` seminorms at most by the factor `‖T‖`.
* `ContDiffMapSupportedIn.supSeminorm_postcompCLM_le_of_norm_le_one`: in particular a map of norm
  at most one, such as the real or imaginary part `ℂ →L[ℝ] ℝ`, does not increase them.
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

/-- A compact set `K` in the interior of a compact set `K'` has a `C^n` cutoff supported in `K'`
and equal to one on `K`. In infinite dimension `K'` has empty interior (Riesz), so `K` is empty. -/
theorem exists_eqOn_one_of_subset_interior [One F] {K' : Compacts E}
    (h : (K : Set E) ⊆ interior K') : ∃ χ : 𝓓^{n}_{K'}(E, F), Set.EqOn χ 1 K := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · exact ⟨0, fun x hx ↦ absurd (FiniteDimensional.of_totallyBounded_nhds ℝ
      (mem_interior_iff_mem_nhds.1 (h hx)) K'.isCompact.totallyBounded) hE⟩
  obtain ⟨ψ, hψ, -, hψ1, -, hψK'⟩ := K.isCompact.exists_contDiff_cutoff isOpen_interior h
  have hs : Function.support (fun y ↦ ψ y • (1 : F)) ⊆ K' :=
    (Function.support_smul_subset_left _ _).trans <|
      (subset_tsupport _).trans (hψK'.trans interior_subset)
  refine ⟨.of_support_subset ((hψ.of_le (by simp)).smul contDiff_const) hs, fun x hx ↦ ?_⟩
  have hx1 : ψ x = 1 := interior_subset (hψ1 hx)
  change ψ x • (1 : F) = 1
  rw [hx1, one_smul]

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

/-- The `C^k` seminorms do not depend on the scalar field over which they are considered: they
coincide for any two nontrivially normed fields `𝕜` and `𝕜'` acting on `F` by actions that commute
with its real scalar action. -/
theorem supSeminorm_eq_of_scalars (𝕜' : Type*) [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' F]
    [SMulCommClass ℝ 𝕜' F] (k : ℕ) (f : 𝓓^{n}_{K}(E, F)) :
    ContDiffMapSupportedIn.supSeminorm 𝕜 E F n K k f =
      ContDiffMapSupportedIn.supSeminorm 𝕜' E F n K k f := by
  simp only [ContDiffMapSupportedIn.supSeminorm, Seminorm.finset_sup_apply,
    ContDiffMapSupportedIn.seminorm_apply, structureMapCLM_eq_of_scalars 𝕜 𝕜']

section Postcomp

variable {𝕜} {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [SMulCommClass ℝ 𝕜 F']

/-- The `C^k` seminorms grow at most by the factor `‖T‖` under postcomposition with `T`. -/
theorem supSeminorm_postcompCLM_le [LinearMap.CompatibleSMul F F' ℝ 𝕜] (T : F →L[𝕜] F')
    (k : ℕ) (f : 𝓓^{n}_{K}(E, F)) :
    ContDiffMapSupportedIn.supSeminorm 𝕜 E F' n K k (postcompCLM T f) ≤
      ‖T‖ * ContDiffMapSupportedIn.supSeminorm 𝕜 E F n K k f :=
  Seminorm.finset_sup_apply_le (by positivity) fun _ hi ↦ (seminorm_postcompLM_le 𝕜 T f).trans
    (by gcongr; exact Seminorm.le_finset_sup_apply hi)

/-- Postcomposition with a continuous linear map of norm at most one, such as the real or
imaginary part `ℂ →L[ℝ] ℝ`, does not increase the `C^k` seminorms. The seminorms of the argument
may be taken over any nontrivially normed field `𝕜'` acting on `F` by an action that commutes with
its real scalar action. -/
theorem supSeminorm_postcompCLM_le_of_norm_le_one [LinearMap.CompatibleSMul F F' ℝ 𝕜]
    {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F]
    {T : F →L[𝕜] F'} (hT : ‖T‖ ≤ 1) (k : ℕ) (f : 𝓓^{n}_{K}(E, F)) :
    ContDiffMapSupportedIn.supSeminorm 𝕜 E F' n K k (postcompCLM T f) ≤
      ContDiffMapSupportedIn.supSeminorm 𝕜' E F n K k f :=
  (supSeminorm_postcompCLM_le T k f).trans <| by
    rw [supSeminorm_eq_of_scalars 𝕜 𝕜']
    exact mul_le_of_le_one_left (apply_nonneg _ _) hT

end Postcomp

end ContDiffMapSupportedIn
