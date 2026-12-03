/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# Curls of test functions

For vectors `a` and `b` and a scalar test function `φ`, the field `∂_b φ • a - ∂_a φ • b` is a
solenoidal test field: its divergence is `∂_a ∂_b φ - ∂_b ∂_a φ = 0`. It is the divergence of the
antisymmetric matrix field `φ (a ⊗ b - b ⊗ a)`. In the plane, with `a` and `b` an orthonormal
basis, it is the rotated gradient of the stream function `φ`; in three dimensions it is the curl
of `φ` times a fixed vector.

In every dimension these fields detect curl-free fields: a field `u` has symmetric distributional
derivatives exactly when it pairs to zero with all of them. They are used to show that solenoidal
test fields are dense among solenoidal fields.

## Main declarations

* `TestFunction.curlCLM`: the curl `φ ↦ ∂_b φ • a - ∂_a φ • b`, as a continuous linear map
  `𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, E)`.
* `TestFunction.curlCLM_mem_solenoidalSubmodule`: curls of test functions are solenoidal.
-/

public section

namespace TestFunction

open LineDeriv TopologicalSpace
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-- The **curl** `∂_b φ • a - ∂_a φ • b` of a scalar test function `φ` in the plane of the
vectors `a` and `b`, as a continuous linear map into the test vector fields. -/
noncomputable def curlCLM (a b : E) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, E) :=
  postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ a) ∘L lineDerivCLM ℝ b -
    postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ b) ∘L lineDerivCLM ℝ a

/-- The curl of a test function at a point. -/
@[simp]
theorem curlCLM_apply (a b : E) (φ : 𝓓(Ω, ℝ)) (x : E) :
    curlCLM a b φ x = ∂_{b} φ x • a - ∂_{a} φ x • b := by
  simp [curlCLM]

/-- The curl of a test function has divergence zero. -/
@[simp]
theorem divergenceCLM_curlCLM [FiniteDimensional ℝ E] (a b : E) (φ : 𝓓(Ω, ℝ)) :
    divergenceCLM (curlCLM a b φ) = 0 := by
  have h : curlCLM a b φ = postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ a) (∂_{b} φ) -
      postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ b) (∂_{a} φ) := by
    ext x
    simp
  rw [h, map_sub, divergenceCLM_postcompCLM_toSpanSingleton,
    divergenceCLM_postcompCLM_toSpanSingleton, lineDerivOp_comm, sub_self]

/-- **Curls of test functions are solenoidal test fields.** -/
theorem curlCLM_mem_solenoidalSubmodule [FiniteDimensional ℝ E] (a b : E) (φ : 𝓓(Ω, ℝ)) :
    curlCLM a b φ ∈ solenoidalSubmodule Ω :=
  mem_solenoidalSubmodule_iff.2 (divergenceCLM_curlCLM a b φ)

end TestFunction
