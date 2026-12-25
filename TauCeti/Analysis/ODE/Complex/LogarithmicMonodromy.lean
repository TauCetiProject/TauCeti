/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Complex.Conformal.Continuation.Log
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Monodromy in a constant-residue logarithmic frame

For the local logarithmic connection with matrix `A dz/z`, a positive
meridian acts in this frame by the matrix exponential of `-(2 * π * I) • A`.
The theorem gives the continued horizontal germs in the transverse coordinate
with the initial fibre identified by the normalized logarithm.

This is the transverse calculation in the constant local frame used for
Deligne's canonical logarithmic extension. The sign follows the connection
convention in Deligne, *Équations différentielles à points singuliers réguliers*,
LNM 163 (1970), II.1.17.1 (p. 54) and II.5.5(ii) (p. 96).
-/

public section

namespace TauCeti

open Filter Metric Set unitInterval
open scoped Matrix Topology


private theorem exists_logContinuation_with_exp {ρ : ℝ} (hρ : 0 < ρ) :
    let γ : I → ℂ := fun t ↦ circleMap 0 ρ (2 * Real.pi * t)
    ∃ L : I → ℂ → ℂ, IsAnalyticContinuationAlong L γ univ ∧
      L 0 = Complex.log ∧ (∀ z, L 1 z = Complex.log z + 2 * Real.pi * Complex.I) ∧
      ∀ t, (Complex.exp ∘ L t) =ᶠ[𝓝 (γ t)] id := by
  let γ : I → ℂ := fun t ↦ circleMap 0 ρ (2 * Real.pi * t)
  obtain ⟨L, hL, hL0, hL1⟩ := exists_isAnalyticContinuationAlong_log_circleMap hρ
  have hExp : IsAnalyticContinuationAlong (fun t ↦ Complex.exp ∘ L t) γ univ :=
    hL.analyticAt_comp (Φ := Complex.exp) (fun _ _ ↦ analyticAt_cexp)
  have h0 : (Complex.exp ∘ L 0) =ᶠ[𝓝 (γ 0)] id := by
    rw [hL0]
    filter_upwards [eventually_ne_nhds
      (circleMap_ne_center hρ.ne' : γ 0 ≠ 0)] with z hz
    exact Complex.exp_log hz
  exact ⟨L, hL, hL0, hL1, fun _ ↦ hExp.eventuallyEq_of_mapsTo
    (U := univ) isPreconnected_univ isOpen_univ differentiableOn_id (by simp)
    (mem_univ 0) (mem_univ _) h0⟩

open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_logarithmicExponentialVec
    {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) (a : d → ℂ) (w : ℂ) :
    HasDerivAt (fun u ↦ NormedSpace.exp (u • (-A)) *ᵥ a)
      ((-A) *ᵥ (NormedSpace.exp (w • (-A)) *ᵥ a)) w := by
  let L : Matrix d d ℂ →L[ℂ] (d → ℂ) :=
    ⟨(Matrix.mulVecBilin ℂ ℂ).flip a, continuous_id.matrix_mulVec continuous_const⟩
  have h := L.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_exp_smul_const' (-A) w)
  change HasDerivAt (fun u ↦ NormedSpace.exp (u • (-A)) *ᵥ a)
    (((-A) * NormedSpace.exp (w • (-A))) *ᵥ a) w at h
  simpa only [Matrix.mulVec_mulVec] using h

private theorem hasDerivAt_logarithmicHorizontalVec
    {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) (a : d → ℂ) (w₀ : ℂ)
    {q : ℂ} {L : ℂ → ℂ} (hL : ContinuousAt L q)
    (hExp : (Complex.exp ∘ L) =ᶠ[𝓝 q] id) :
    let f : ℂ → d → ℂ := fun z ↦ NormedSpace.exp ((L z - w₀) • (-A)) *ᵥ a
    HasDerivAt f ((q⁻¹ • (-A)) *ᵥ f q) q := by
  have heq : Complex.exp (L q) = q := hExp.eq_of_nhds
  have hlog : HasDerivAt L (Complex.exp (L q))⁻¹ q :=
    HasDerivAt.of_local_left_inverse hL (Complex.hasDerivAt_exp (L q))
      (Complex.exp_ne_zero _) hExp
  rw [heq] at hlog
  simpa only [Function.comp_def, Matrix.smul_mulVec] using
    (hasDerivAt_logarithmicExponentialVec A a (L q - w₀)).scomp q (hlog.sub_const w₀)

/-- In the constant logarithmic frame for the connection `d + A dz/z`, the positive
meridian continues the horizontal germ based at `ρ` to the value
`exp (-(2 * π * I) • A) *ᵥ a`. The initial germ is given by the principal logarithm
normalized at `ρ`. The residue matrix can have arbitrary spectrum. -/
theorem exists_meridian_continuation_of_constant_logarithmic_connection
    {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) (a : d → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let γ : I → ℂ := fun t ↦ circleMap 0 ρ (2 * Real.pi * t)
    ∃ f : I → ℂ → d → ℂ, IsAnalyticContinuationAlong f γ univ ∧
      (∀ t, ∀ᶠ z in 𝓝 (γ t), HasDerivAt (f t) ((z⁻¹ • (-A)) *ᵥ f t z) z) ∧
      (f 0 = fun z ↦ NormedSpace.exp ((Complex.log z - Complex.log (ρ : ℂ)) • (-A)) *ᵥ a) ∧
      f 0 ρ = a ∧ f 1 ρ = NormedSpace.exp (-(2 * Real.pi * Complex.I) • A) *ᵥ a := by
  let Φ : ℂ → d → ℂ := fun w ↦ NormedSpace.exp ((w - Complex.log (ρ : ℂ)) • (-A)) *ᵥ a
  obtain ⟨L, hL, hL0, hL1, hExp⟩ := exists_logContinuation_with_exp hρ
  have hDiff : Differentiable ℂ Φ := by
    intro w
    have hshift : HasDerivAt (fun u : ℂ ↦ u - Complex.log (ρ : ℂ)) 1 w :=
      (hasDerivAt_id w).sub_const _
    exact ((hasDerivAt_logarithmicExponentialVec A a
      (w - Complex.log (ρ : ℂ))).scomp w hshift).differentiableAt
  have hΦ : AnalyticOnNhd ℂ Φ univ := hDiff.differentiableOn.analyticOnNhd isOpen_univ
  refine ⟨fun t z ↦ Φ (L t z), hL.analyticAt_comp (Φ := Φ) (fun t _ ↦ hΦ _ (mem_univ _)),
    ?_, ?_, ?_, ?_⟩
  · intro t
    filter_upwards [(hL.analyticAt t (mem_univ _)).eventually_analyticAt,
      (hExp t).eventuallyEq_nhds] with z hzL hzExp
    exact hasDerivAt_logarithmicHorizontalVec A a _ hzL.continuousAt hzExp
  · simp [Φ, hL0]
  · simp [Φ, hL0]
  · simp [Φ, hL1, add_sub_cancel_left, smul_neg, neg_smul]

end TauCeti
