/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Smooth vector bundles under a linear change of model

Let `I` be a model with corners on a normed space `E` and `e : E ≃L[ℝ] E'` a continuous linear
equivalence. The model `I.transContinuousLinearEquiv e` reads the same charts of a manifold `M` in
`E'` instead of `E`, so the identity of `M` is a diffeomorphism between the two models
(`ContinuousLinearEquiv.toTransContinuousLinearEquiv`).

A `C^n` vector bundle for `I` is therefore a `C^n` vector bundle for
`I.transContinuousLinearEquiv e` (`ContMDiffVectorBundle.transContinuousLinearEquiv`), since its
coordinate changes are the same maps.
-/

public section

open Bundle
open scoped ContDiff

variable {E E' H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (e : E ≃L[ℝ] E')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞ω}

/-- A `C^n` vector bundle for the model `I` is a `C^n` vector bundle for the model
`I.transContinuousLinearEquiv e`: the coordinate changes are the same maps, and the identity of the
base is a diffeomorphism between the two models. -/
instance ContMDiffVectorBundle.transContinuousLinearEquiv [h : ContMDiffVectorBundle n F V I] :
    ContMDiffVectorBundle n F V (I.transContinuousLinearEquiv e) where
  contMDiffOn_coordChangeL t t' _ _ :=
    (h.contMDiffOn_coordChangeL t t').comp
      (e.toTransContinuousLinearEquiv (n := n) I M).symm.contMDiff.contMDiffOn
      fun _ hx ↦ hx
