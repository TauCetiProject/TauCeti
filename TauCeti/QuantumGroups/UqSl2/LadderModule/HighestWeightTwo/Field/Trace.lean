/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.HighestWeightTwo.Field.NativeMatrices
public import Mathlib.LinearAlgebra.Trace

/-! # Ordinary trace coordinates of native highest-weight-two intertwiners

The scalar action of an actual Uq-linear endomorphism is recovered by ordinary complex
trace divided by three. The standard cyclic quotient coordinate is exercised in the consumer
using the existing general trace API.
-/

public noncomputable section
namespace TauCeti.UqSl2

variable (q : ℂ) [Fact (q ≠ 0)]

/-- Ordinary trace recovers an arbitrary native intertwiner by its trace. -/
theorem nativeLadderTwo_end_trace_scalar (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (LadderModule q 2 1)) :
    ∀ v : LadderModule q 2 1, φ v =
      (LinearMap.trace ℂ (LadderModule q 2 1) (φ.restrictScalars ℂ) / 3) • v := by
  let b := LadderModule.basis q 2 1
  have hcomm (x : UqSl2 q) :
      LinearMap.toMatrix b b (φ.restrictScalars ℂ) *
        LinearMap.toMatrix b b (LadderModule.rep q 2 1 x) =
      LinearMap.toMatrix b b (LadderModule.rep q 2 1 x) *
        LinearMap.toMatrix b b (φ.restrictScalars ℂ) := by
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
    congr 1
    ext v
    simpa only [mul_apply_eq_comp, LinearMap.restrictScalars_apply,
      ← LadderModule.smul_def] using φ.map_smul x v
  obtain ⟨c, hc, _⟩ := highestWeightTwoField_linearMap_eq_scalar b Fact.out hq
    (φ.restrictScalars ℂ)
    (by simpa only [b, nativeLadderTwo_toMatrix_e] using hcomm (e q))
    (by simpa only [b, nativeLadderTwo_toMatrix_f] using hcomm (f q))
    (by simpa only [b, nativeLadderTwo_toMatrix_k] using hcomm (k q))
  have hdim : Module.finrank ℂ (LadderModule q 2 1) = 3 := by
    simp
  have ht : LinearMap.trace ℂ (LadderModule q 2 1) (φ.restrictScalars ℂ) = c * 3 := by
    rw [hc, Module.End.one_eq_id, map_smul, LinearMap.trace_id, hdim]
    simp only [smul_eq_mul, Nat.cast_ofNat]
  have hcoeff : LinearMap.trace ℂ (LadderModule q 2 1) (φ.restrictScalars ℂ) / 3 = c := by
    rw [ht]
    field_simp
  intro v
  have hv := congrArg (fun ψ : Module.End ℂ (LadderModule q 2 1) => ψ v) hc
  simpa only [LinearMap.restrictScalars_apply, LinearMap.smul_apply,
    one_apply_eq_self, hcoeff] using hv

end TauCeti.UqSl2
