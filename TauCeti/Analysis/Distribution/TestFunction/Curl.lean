/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.InnerProductSpace.TwoDim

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

On an oriented Euclidean plane with quarter turn `J`, the curl of `φ` is `-J ∇φ`, with no choice
of frame (`Orientation.curlCLM`). In every positively oriented orthonormal frame `(e, J e)` it is
`TestFunction.curlCLM e (J e)` (`Orientation.curlCLM_eq_testFunctionCurlCLM`), and it commutes
with directional derivatives and with the Laplacian.

## Main declarations

* `TestFunction.curlCLM`: the curl `φ ↦ ∂_b φ • a - ∂_a φ • b`, as a continuous linear map
  `𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, E)`.
* `TestFunction.curlCLM_mem_solenoidalSubmodule`: curls of test functions are solenoidal.
* `Orientation.curlCLM`: the curl `φ ↦ -J ∇φ` on an oriented plane.
* `Orientation.curlCLM_eq_testFunctionCurlCLM`: in a positively oriented orthonormal frame
  `(e, J e)` it is `TestFunction.curlCLM e (J e)`.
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

namespace Orientation

open LineDeriv Module TopologicalSpace
open scoped Distributions Gradient RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  (o : Orientation ℝ E (Fin 2)) {Ω : Opens E}

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

local notation "J" => (o.rightAngleRotation : E →L[ℝ] E)

/-- The **curl** `-J ∇χ` of a scalar test function `χ` on an oriented plane, where `J` is the
quarter turn, as a continuous linear map into the test vector fields. In a positively oriented
orthonormal frame `(e, J e)` it is the field `∂_{J e} χ • e - ∂_e χ • J e`, that is
`TestFunction.curlCLM e (J e) χ` (`Orientation.curlCLM_eq_testFunctionCurlCLM`). -/
noncomputable def curlCLM : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, E) :=
  TestFunction.postcompCLM (-J) ∘L TestFunction.gradientCLM

/-- The curl of a test function at a point. -/
@[simp]
theorem curlCLM_apply (χ : 𝓓(Ω, ℝ)) (x : E) :
    o.curlCLM χ x = -o.rightAngleRotation (∇ (χ : E → ℝ) x) := by
  simp [curlCLM, TestFunction.postcompCLM_apply]

/-- In a positively oriented orthonormal frame `(e, J e)` the curl `-J ∇χ` is the curl
`∂_{J e} χ • e - ∂_e χ • J e` in the plane of `e` and `J e`. -/
theorem curlCLM_eq_testFunctionCurlCLM {e : E} (he : ‖e‖ = 1) :
    o.curlCLM = TestFunction.curlCLM (Ω := Ω) e (o.rightAngleRotation e) := by
  ext χ x
  have hg (v : E) : fderiv ℝ (χ : E → ℝ) x v = ⟪∇ (χ : E → ℝ) x, v⟫ := by
    simp [gradient]
  rw [curlCLM_apply, TestFunction.curlCLM_apply, TestFunction.lineDerivOp_apply_eq_fderiv,
    TestFunction.lineDerivOp_apply_eq_fderiv, hg, hg]
  conv_lhs => rw [o.eq_inner_smul_add_inner_smul he (∇ (χ : E → ℝ) x)]
  simp only [map_add, map_smul, o.rightAngleRotation_rightAngleRotation, real_inner_comm]
  module

/-- Directional derivatives commute with the curl. -/
theorem lineDerivOp_curlCLM (w : E) (χ : 𝓓(Ω, ℝ)) : ∂_{w} (o.curlCLM χ) = o.curlCLM (∂_{w} χ) := by
  have h := TestFunction.lineDerivOp_gradientCLM (Ω := Ω) w χ
  simp only [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ] at h ⊢
  simp only [curlCLM, ContinuousLinearMap.comp_apply, TestFunction.lineDerivCLM_postcompCLM, h]

/-- The Laplacian commutes with the curl. -/
theorem laplacianCLM_curlCLM (χ : 𝓓(Ω, ℝ)) :
    LineDeriv.laplacianCLM ℝ E 𝓓(Ω, E) (o.curlCLM χ) =
      o.curlCLM (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) χ) := by
  simp [LineDeriv.laplacianCLM_eq_sum (stdOrthonormalBasis ℝ E), lineDerivOp_curlCLM]

/-- **The curl `-J ∇χ` of a test function is solenoidal**, as the curl in any positively oriented
orthonormal frame (`TestFunction.curlCLM_mem_solenoidalSubmodule`). -/
theorem curlCLM_mem_solenoidalSubmodule (χ : 𝓓(Ω, ℝ)) :
    o.curlCLM χ ∈ TestFunction.solenoidalSubmodule Ω := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = 2)
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  rw [o.curlCLM_eq_testFunctionCurlCLM he]
  exact TestFunction.curlCLM_mem_solenoidalSubmodule _ _ χ

end Orientation
