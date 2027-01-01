/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Topology.Instances.Matrix.Trace

/-!
# The real part of the trace of matrices

For matrices over `𝕜 = ℝ` or `ℂ`, the map `X ↦ Re tr X` is a continuous real-linear map that
vanishes on commutators, `Re tr(X Y) = Re tr(Y X)`. As for `Matrix.traceCLM`, the matrices carry the
entrywise product topology, with which the topologies of Mathlib's scoped matrix norms agree by
definition, so the map can be used with each of them.

## Main definitions

* `Matrix.reTraceCLM`: the real part of the trace as a continuous real-linear map.
-/

public section

noncomputable section

namespace Matrix

variable (n 𝕜 : Type*) [Fintype n] [RCLike 𝕜]

/-- The real part of the trace of square matrices over `ℝ` or `ℂ`, as a continuous real-linear map
for the entrywise product topology. -/
def reTraceCLM : Matrix n n 𝕜 →L[ℝ] ℝ :=
  (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).comp (traceCLM n ℝ 𝕜)

variable {n 𝕜}

/-- `Matrix.reTraceCLM` is the real part of the trace. -/
@[simp]
theorem reTraceCLM_apply (X : Matrix n n 𝕜) : reTraceCLM n 𝕜 X = RCLike.re X.trace := by
  rw [reTraceCLM, ContinuousLinearMap.comp_apply, traceCLM_apply, RCLike.reCLM_apply]

/-- The real part of the trace of the identity matrix is its size. -/
theorem reTraceCLM_one [DecidableEq n] : reTraceCLM n 𝕜 1 = Fintype.card n := by
  simp

/-- The real part of the trace of a product does not depend on the order of the factors. -/
theorem reTraceCLM_mul_comm (X Y : Matrix n n 𝕜) :
    reTraceCLM n 𝕜 (X * Y) = reTraceCLM n 𝕜 (Y * X) := by
  rw [reTraceCLM_apply, reTraceCLM_apply, trace_mul_comm]

end Matrix
