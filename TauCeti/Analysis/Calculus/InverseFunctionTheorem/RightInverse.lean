/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Local right inverses of maps with a split strict derivative

Let `f : E → F` have strict derivative `f'` at `a`, and suppose that `f'` has a continuous linear
right inverse `R`, for instance because `f'` is onto a finite-dimensional space. Then `f` has a
local right inverse near `f a` which tends to `a`
(`HasStrictFDerivAt.exists_tendsto_eventually_apply_eq`). The inverse function theorem applies to
the restriction `y ↦ f (a + R y)` of `f` to an affine section, a map from `F` to itself with
derivative the identity at `0`. Only `F` needs to be complete, unlike in the implicit function
theorem `HasStrictFDerivAt.implicitFunction`, which also needs `E` to be complete.
-/

public section

open Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A map with a split strict derivative has a convergent local right inverse.** If `f` has
strict derivative `f'` at `a`, `f'` has a continuous linear right inverse and `F` is complete, then
there is a map `g` with `f (g y) = y` for all `y` near `f a` which tends to `a` as `y` tends to
`f a`. The source `E` need not be complete. -/
theorem HasStrictFDerivAt.exists_tendsto_eventually_apply_eq [CompleteSpace F] {f : E → F}
    {f' : E →L[𝕜] F} {a : E} (hf : HasStrictFDerivAt f f' a) (h : f'.HasRightInverse) :
    ∃ g : F → E, Tendsto g (𝓝 (f a)) (𝓝 a) ∧ ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  obtain ⟨R, hR⟩ := h
  have hf0 : HasStrictFDerivAt f f' (a + R 0) := by simpa using hf
  -- The restriction of `f` to the affine section `y ↦ a + R y` has derivative the identity.
  have hc : HasStrictFDerivAt (fun y : F ↦ f (a + R y))
      ((ContinuousLinearEquiv.refl 𝕜 F : F ≃L[𝕜] F) : F →L[𝕜] F) 0 := by
    convert hf0.comp (0 : F) (R.hasStrictFDerivAt.const_add a) using 1
    ext y
    exact (hR y).symm
  have h1 := hc.localInverse_tendsto
  have h2 := hc.eventually_right_inverse
  simp only [map_zero, add_zero] at h1 h2
  refine ⟨fun y ↦ a + R (hc.localInverse _ _ _ y), ?_, h2⟩
  have h3 := ((R.continuous.tendsto 0).comp h1).const_add a
  rwa [map_zero, add_zero] at h3
