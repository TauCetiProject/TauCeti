/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.Sobolev.DifferentialNorm
public import TauCeti.Geometry.Manifold.Sobolev.Map.PullbackForm

/-!
# Examples: pullback of differential forms along Sobolev maps

Checks of `TauCeti.RoughForm.pullbackAlong`.

* In degree zero the pullback is composition with `f`, whatever the family `Df`
  (`pullbackAlong_apply_degree_zero`).
* The real and imaginary parts of the pullback of a complex-valued form are the pullbacks of its
  real and imaginary parts (`re_pullbackAlong`, `im_pullbackAlong`).
* For the map `t ↦ |t|^{1/2}` of the line, which is not differentiable at `0`, the pullback of
  every continuous one-form is locally `Lᵖ` for `1 ≤ p < 2` (`memLpLocForm_pullbackAlong_sqrtAbs`).
-/

public section

open scoped ENNReal Manifold

namespace TauCeti.PullbackFormCheck

variable {E H M E' H' N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} {k : ℕ}

/-- In degree zero, `f^♯ω = ω ∘ f`. -/
theorem pullbackAlong_apply_degree_zero (ω : RoughForm J N F 0) (x : M) :
    RoughForm.pullbackAlong f Df ω x 0 = ω (f x) 0 := by
  rw [RoughForm.pullbackAlong_apply]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The real part of the pullback is the pullback of the real part. -/
theorem re_pullbackAlong (ω : RoughForm J N ℂ k) (x : M) (v : Fin k → TangentSpace I x) :
    (RoughForm.pullbackAlong f Df ω x v).re =
      RoughForm.pullbackAlong f Df (RoughForm.mapCoeff Complex.reCLM ω) x v := by
  simp

/-- The imaginary part of the pullback is the pullback of the imaginary part. -/
theorem im_pullbackAlong (ω : RoughForm J N ℂ k) (x : M) (v : Fin k → TangentSpace I x) :
    (RoughForm.pullbackAlong f Df ω x v).im =
      RoughForm.pullbackAlong f Df (RoughForm.mapCoeff Complex.imCLM ω) x v := by
  simp

/-- The pullback of a continuous one-form along `t ↦ |t|^{1/2}` is locally `Lᵖ` for
`1 ≤ p < 2`. -/
theorem memLpLocForm_pullbackAlong_sqrtAbs {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p < 2)
    {ω : RoughForm 𝓘(ℝ) ℝ F 1} (hω : IsSmoothForm 𝓘(ℝ) 0 ω) :
    MemLpLocForm 𝓘(ℝ) p (RoughForm.pullbackAlong (fun t : ℝ ↦ ‖t‖ ^ (1 / 2 : ℝ))
      DifferentialNormCheck.sqrtAbsDeriv ω) := by
  simpa using ((DifferentialNormCheck.isSobolevMap_sqrtAbs_iff hp).2 hp2).memLpLocForm_pullbackAlong
    DifferentialNormCheck.hasWeakMFDerivMap_sqrtAbs hω

end TauCeti.PullbackFormCheck
