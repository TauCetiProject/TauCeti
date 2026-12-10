/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Topology.Algebra.Module.Span

/-!
# Density of real compactly supported Schwartz functions

On a finite-dimensional real normed space `X`, the real compactly supported Schwartz functions,
read as complex ones through `Complex.ofRealCLM`, span a dense complex subspace of `𝓢(X, ℂ)`
(`SchwartzMap.dense_span_ofReal_hasCompactSupport`). This combines Mathlib's
`SchwartzMap.dense_hasCompactSupport` for real functions with the decomposition of a complex
Schwartz function into its real and imaginary parts (`SchwartzMap.postcompCLM_re_add_I_smul_im`).

So to show that a complex subspace of `𝓢(X, ℂ)` is dense, it is enough to approximate the real
compactly supported Schwartz functions, for instance by real test functions.
-/

public section

open scoped SchwartzMap

namespace SchwartzMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Density of real compactly supported Schwartz functions.** On a finite-dimensional real
normed space `X`, the real compactly supported Schwartz functions, read as complex ones, span a
dense complex subspace of `𝓢(X, ℂ)`. -/
theorem dense_span_ofReal_hasCompactSupport :
    Dense (Submodule.span ℂ (postcompCLM Complex.ofRealCLM ''
      {g : 𝓢(X, ℝ) | HasCompactSupport g}) : Set 𝓢(X, ℂ)) := by
  set S := Submodule.span ℂ (postcompCLM Complex.ofRealCLM '' {g : 𝓢(X, ℝ) | HasCompactSupport g})
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.eq_top_iff']
  intro f
  -- Every real Schwartz function is a limit of compactly supported ones.
  have hreal (g : 𝓢(X, ℝ)) : g.postcompCLM Complex.ofRealCLM ∈
      S.topologicalClosure.restrictScalars ℝ :=
    (postcompCLM Complex.ofRealCLM).continuous.apply_mem_of_dense_span
      (p := S.topologicalClosure.restrictScalars ℝ)
      (dense_hasCompactSupport.mono Submodule.subset_span) S.isClosed_topologicalClosure
      (fun g hg ↦ S.le_topologicalClosure (Submodule.subset_span ⟨g, hg, rfl⟩)) g
  rw [← postcompCLM_re_add_I_smul_im f]
  exact add_mem (hreal _) (Submodule.smul_mem _ _ (hreal _))

end SchwartzMap
