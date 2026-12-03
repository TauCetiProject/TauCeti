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
* `ContDiffMapSupportedIn.structureMapCLM_apply_eq_zero_of_notMem`: the structure maps, that is
  the derivatives of `f ∈ 𝓓^{n}_{K}(E, F)`, vanish off `K`.
* `ContDiffMapSupportedIn.supSeminorm_eq_of_scalars`: the `C^k` seminorms over two nontrivially
  normed fields acting on `F` compatibly with its real structure coincide.
* `ContDiffMapSupportedIn.supSeminorm_postcompCLM_le`: postcomposition with `T` increases the
  `C^k` seminorms at most by the factor `‖T‖`.
* `ContDiffMapSupportedIn.supSeminorm_postcompCLM_le_of_norm_le_one`: in particular a map of norm
  at most one, such as the real or imaginary part `ℂ →L[ℝ] ℝ`, does not increase them.
-/

public section

open TopologicalSpace
open scoped Distributions

namespace ContDiffMapSupportedIn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ∞} {K : Compacts E}

/-- For `1 ≤ n`, a `C^n` function supported in `K` is differentiable. -/
protected theorem differentiable (hn : 1 ≤ n) (f : 𝓓^{n}_{K}(E, F)) : Differentiable ℝ f :=
  f.contDiff.differentiable (by exact_mod_cast (one_ne_zero.bot_lt.trans_le hn).ne')

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (𝕜) in
/-- The structure maps vanish off `K`. -/
theorem structureMapCLM_apply_eq_zero_of_notMem (i : ℕ) (f : 𝓓^{n}_{K}(E, F)) {x : E}
    (hx : x ∉ K) : structureMapCLM 𝕜 n i f x = 0 := by
  rw [structureMapCLM_apply]
  split_ifs
  · exact f.iteratedFDeriv_zero_on_compl hx
  · simp

variable (𝕜) in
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

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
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
