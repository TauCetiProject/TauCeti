/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Bounded sets under continuous linear equivalences

`ContinuousLinearEquiv.isBounded_image_iff` characterizes norm-bounded sets under continuous
linear equivalences of seminormed spaces. It applies in particular to the continuous linear
equivalence underlying an isomorphism of affinoid algebras.
-/

public section

/-- A continuous linear equivalence of seminormed spaces over a nontrivially normed field
preserves and reflects norm-bounded sets. -/
theorem ContinuousLinearEquiv.isBounded_image_iff {K E F : Type*} [NontriviallyNormedField K]
    [SeminormedAddCommGroup E] [NormedSpace K E] [SeminormedAddCommGroup F] [NormedSpace K F]
    (e : E ≃L[K] F) {s : Set E} :
    Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s := by
  refine ⟨fun h ↦ ?_, e.lipschitzWith.isBounded_image⟩
  simpa only [e.symm_image_image] using e.symm.lipschitzWith.isBounded_image h
