/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
public import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization

/-!
# Smooth dependence of Schwartz slices on the parameter

For a Schwartz function on `P × E`, apply a continuous linear map `T` from Schwartz space on
`E` to a complex normed space to each slice. The result depends smoothly on the parameter in
`P`. All derivatives can be taken before slicing, in directions with zero second component.
In particular this applies to the inclusion into `Lᵖ`, where the derivative has to exist in
norm even though the representatives are defined only almost everywhere.

The proof uses `TemperedDistribution.contDiff_schwartzConvolution` and its derivative formula
for the distribution on the product obtained by restricting to the slice at zero.
-/

public section

open LineDeriv TemperedDistribution
open scoped SchwartzMap ContDiff

namespace SchwartzMap

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Pair a kernel with the distribution supported on the slice at zero, reflecting the second
coordinate to cancel the reflection in the convolution. -/
private noncomputable def sliceDistribution (T : 𝓢(E, ℂ) →L[ℂ] F) : 𝓢'(P × E, F) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ <|
    T ∘L reflectTranslateCLM ℂ 0 ∘L sliceRightCLM ℂ 0

private theorem apply_sliceRightCLM_eq_schwartzConvolution (f : 𝓢(P × E, ℂ))
    (T : 𝓢(E, ℂ) →L[ℂ] F) :
    (fun p ↦ T (sliceRightCLM ℂ p f)) =
      schwartzConvolution (sliceDistribution T) f ∘ ContinuousLinearMap.inl ℝ P E := by
  funext p
  have h (g : 𝓢(P × E, ℂ)) : sliceDistribution T g =
      T (reflectTranslateCLM ℂ 0 (sliceRightCLM ℂ 0 g)) := (rfl)
  rw [Function.comp_apply, schwartzConvolution_apply, h]
  apply congrArg T
  ext x
  simp

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

/-- The slices of a Schwartz function, tested by a continuous linear map to a normed space,
depend smoothly on the frozen variable. -/
theorem contDiff_apply_sliceRightCLM (f : 𝓢(P × E, ℂ)) (T : 𝓢(E, ℂ) →L[ℂ] F) :
    ContDiff ℝ ∞ fun p ↦ T (sliceRightCLM ℂ p f) := by
  rw [apply_sliceRightCLM_eq_schwartzConvolution]
  exact (contDiff_schwartzConvolution _ _).comp (ContinuousLinearMap.inl ℝ P E).contDiff

/-- A mixed derivative in the parameter can be taken on the joint Schwartz kernel before
slicing and applying the continuous linear map. -/
theorem iteratedFDeriv_apply_sliceRightCLM (f : 𝓢(P × E, ℂ)) (T : 𝓢(E, ℂ) →L[ℂ] F)
    (p : P) {n : ℕ} (v : Fin n → P) :
    iteratedFDeriv ℝ n (fun q ↦ T (sliceRightCLM ℂ q f)) p v =
      T (sliceRightCLM ℂ p (∂^{fun i ↦ (v i, (0 : E))} f)) := by
  rw [apply_sliceRightCLM_eq_schwartzConvolution,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ (contDiff_schwartzConvolution _ _) _ (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_schwartzConvolution_apply]
  exact congrFun (apply_sliceRightCLM_eq_schwartzConvolution _ T).symm p

end SchwartzMap
