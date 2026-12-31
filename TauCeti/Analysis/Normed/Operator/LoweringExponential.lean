/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Exponentials and logarithms of operators lowering a submodule

Let `T ≤ S` be submodules of a Banach space `X`, with `T` closed. If a bounded operator `A` maps
`S` into `T`, then so does `exp A - 1` (`ContinuousLinearMap.exp_apply_sub_mem`). Conversely, if
`B - 1` maps `S` into `T` and `‖B - 1‖ < 1`, then `log B` maps `S` into `T`
(`ContinuousLinearMap.log_apply_mem`). So for `A` near `0`, uniformly in `S` and `T`, the operator
`A` maps `S` into `T` as soon as `exp A - 1` does
(`ContinuousLinearMap.eventually_forall_apply_mem_of_exp_apply_sub_mem`).

Applied to the consecutive steps of a filtration, this compares the operators that lower the
filtration with the unipotent operators that preserve it and act trivially on its quotients.

## Main results

* `ContinuousLinearMap.exp_apply_sub_mem`: `exp A - 1` maps `S` into `T` if `A` does.
* `ContinuousLinearMap.log_apply_mem`: `log B` maps `S` into `T` if `B - 1` does.
* `ContinuousLinearMap.eventually_forall_apply_mem_of_exp_apply_sub_mem`: the converse of the first
  statement, for `A` near `0`.
-/

public section

open NormedSpace Topology

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {S T : Submodule 𝕜 X}

omit [CharZero 𝕜] in
/-- If `A` maps `S` into `T ≤ S`, then so do the powers `A ^ (n + 1)`. -/
private theorem pow_succ_apply_mem {A : X →L[𝕜] X} (hTS : T ≤ S) (hA : ∀ y ∈ S, A y ∈ T) (n : ℕ)
    {y : X} (hy : y ∈ S) : (A ^ (n + 1)) y ∈ T := by
  induction n generalizing y with
  | zero => simpa using hA y hy
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact ih (hTS (hA y hy))

variable [CompleteSpace X]

/-- If a bounded operator `A` maps `S` into a closed submodule `T ≤ S`, then so does
`exp A - 1`. -/
theorem exp_apply_sub_mem [ContinuousSMul ℚ 𝕜] {A : X →L[𝕜] X} (hT : IsClosed (T : Set X))
    (hTS : T ≤ S) (hA : ∀ y ∈ S, A y ∈ T) {y : X} (hy : y ∈ S) : exp A y - y ∈ T := by
  have h := ((exp_series_hasSum_exp' (𝔸 := X →L[𝕜] X) (𝕂 := 𝕜) A).mapL
    (ContinuousLinearMap.apply 𝕜 X y))
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, map_smul, apply_apply, pow_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul, one_apply_eq_self] at h1
  exact hT.mem_of_tendsto h1 <| .of_forall fun _ ↦ T.sum_mem fun n _ ↦
    T.smul_mem _ (pow_succ_apply_mem hTS hA n hy)

/-- If `B - 1` maps `S` into a closed submodule `T ≤ S` and `‖B - 1‖ < 1`, then `log B` maps `S`
into `T`. -/
theorem log_apply_mem {B : X →L[𝕜] X} (hB : ‖B - 1‖ < 1) (hT : IsClosed (T : Set X))
    (hTS : T ≤ S) (h : ∀ y ∈ S, B y - y ∈ T) {y : X} (hy : y ∈ S) : log B y ∈ T := by
  refine hT.mem_of_tendsto ((hasSum_log_of_norm_sub_one_lt_one 𝕜 hB).mapL
    (ContinuousLinearMap.apply 𝕜 X y)) <| .of_forall fun _ ↦ T.sum_mem fun n _ ↦ ?_
  rcases n with _ | n
  · simp
  · exact T.smul_mem _ (pow_succ_apply_mem hTS (A := B - 1) h n hy)

variable (X) in
/-- For a bounded operator `A` near `0` and submodules `T ≤ S` with `T` closed, if `exp A - 1` maps
`S` into `T`, then so does `A`. -/
theorem eventually_forall_apply_mem_of_exp_apply_sub_mem [NormedAlgebra ℚ 𝕜] :
    ∀ᶠ A : X →L[𝕜] X in 𝓝 0, ∀ S T : Submodule 𝕜 X, IsClosed (T : Set X) → T ≤ S →
      (∀ y ∈ S, exp A y - y ∈ T) → ∀ y ∈ S, A y ∈ T := by
  let _ : NormedAlgebra ℚ (X →L[𝕜] X) := NormedAlgebra.restrictScalars ℚ 𝕜 _
  filter_upwards [eventually_log_exp (X →L[𝕜] X), (tendsto_exp_nhds_zero_nhds_one ℚ).eventually
    (Metric.ball_mem_nhds (1 : X →L[𝕜] X) one_pos)] with A hA hA1 S T hT hTS h y hy
  have hlog := log_apply_mem (mem_ball_iff_norm.1 hA1) hT hTS h hy
  rwa [hA] at hlog

end ContinuousLinearMap
