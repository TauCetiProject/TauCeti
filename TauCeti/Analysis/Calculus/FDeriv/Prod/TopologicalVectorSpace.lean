/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Derivatives of pairs and bilinear expressions on topological vector spaces

Mathlib's `HasFDerivAt.prodMk` and `ContinuousLinearMap.hasFDerivAt_of_bilinear` ask for a norm on
the domain. The versions here hold on any topological vector space, such as an infinite product of
lines, which need not be normable.

## Main results

* `HasFDerivAt.prodMk_of_tvs`: the derivative of `y ↦ (f y, g y)`.
* `ContinuousLinearMap.hasFDerivAt_of_bilinear_of_tvs`: the derivative of `y ↦ B (f y) (g y)` for a
  continuous bilinear map `B`.
-/

public section

/-- The derivative of a pair of functions between topological vector spaces. This is
`HasFDerivAt.prodMk` without norms. -/
theorem HasFDerivAt.prodMk_of_tvs {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
    [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] [ContinuousSMul 𝕜 F]
    [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G] [ContinuousSMul 𝕜 G]
    {f : E → F} {g : E → G} {f' : E →L[𝕜] F} {g' : E →L[𝕜] G} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ (f y, g y)) (f'.prod g') x :=
  .of_isLittleOTVS (hf.isLittleOTVS.prodMk hg.isLittleOTVS)

/-- **The product rule for a continuous bilinear map** `B` applied to two functions on a topological
vector space. This is `ContinuousLinearMap.hasFDerivAt_of_bilinear` without a norm on the
domain. -/
theorem ContinuousLinearMap.hasFDerivAt_of_bilinear_of_tvs {𝕜 E F G H : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (B : F →L[𝕜] G →L[𝕜] H) {f : E → F} {g : E → G} {f' : E →L[𝕜] F} {g' : E →L[𝕜] G} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ B (f y) (g y)) (B (f x) ∘L g' + B.flip (g x) ∘L f') x := by
  have h := (B.isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x (hf.prodMk_of_tvs hg)
  rw [Function.comp_def] at h
  refine h.congr_fderiv ?_
  ext v
  simp [IsBoundedBilinearMap.deriv_apply]
