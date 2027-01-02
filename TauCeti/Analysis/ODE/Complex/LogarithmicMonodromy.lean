/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Continuation.Log
public import TauCeti.Analysis.Normed.Operator.Exponential
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Monodromy in a constant-residue logarithmic frame

For the local logarithmic connection `d + A dz/z` with bounded-operator residue `A`, a
positive meridian acts in this frame by the operator exponential of `-(2 * π * I) • A`.
The theorem gives the continued horizontal germs in the transverse coordinate
with the initial fibre identified by the normalized logarithm.

This is the transverse calculation in the constant local frame used for
Deligne's canonical logarithmic extension. The sign follows the connection
convention in Deligne, *Équations différentielles à points singuliers réguliers*,
LNM 163 (1970), II.1.17.1 (p. 54) and II.5.5(ii) (p. 96).
-/

public section

namespace ContinuousLinearMap

open TauCeti

open Filter Metric Set unitInterval
open scoped Topology

private theorem hasDerivAt_logarithmicHorizontal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (a : E) (w₀ : ℂ)
    {q : ℂ} {L : ℂ → ℂ} (hL : ContinuousAt L q)
    (hExp : (Complex.exp ∘ L) =ᶠ[𝓝 q] id) :
    let f : ℂ → E := fun z ↦ NormedSpace.exp ((L z - w₀) • (-A)) a
    HasDerivAt f ((q⁻¹ • (-A)) (f q)) q := by
  have heq : Complex.exp (L q) = q := hExp.eq_of_nhds
  have hlog : HasDerivAt L (Complex.exp (L q))⁻¹ q :=
    HasDerivAt.of_local_left_inverse hL (Complex.hasDerivAt_exp (L q))
      (Complex.exp_ne_zero _) hExp
  rw [heq] at hlog
  refine ((-A).hasDerivAt_exp_smul_apply (L q - w₀) a).scomp q
    (hlog.sub_const w₀) |>.congr_deriv ?_
  simpa only [smul_apply] using congrArg (q⁻¹ • ·)
    ((-A).apply_exp_smul_apply (L q - w₀) a).symm

/-- In the constant logarithmic frame for the connection `d + A dz/z`, the positive
meridian continues the horizontal germ based at `ρ` to the value
`exp (-(2 * π * I) • A) a`. The initial germ is given by the principal logarithm
normalized at `ρ`. The residue is any bounded operator on a complex Banach space. -/
theorem exists_isAnalyticContinuationAlong_exp_smul_apply_circleMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (a : E)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let γ : I → ℂ := fun t ↦ circleMap 0 ρ (2 * Real.pi * t)
    ∃ f : I → ℂ → E, IsAnalyticContinuationAlong f γ univ ∧
      (∀ t, ∀ᶠ z in 𝓝 (γ t), HasDerivAt (f t) ((z⁻¹ • (-A)) (f t z)) z) ∧
      (f 0 = fun z ↦ NormedSpace.exp ((Complex.log z - Complex.log (ρ : ℂ)) • (-A)) a) ∧
      f 0 ρ = a ∧ f 1 ρ = NormedSpace.exp (-(2 * Real.pi * Complex.I) • A) a := by
  let Φ : ℂ → E := fun w ↦ NormedSpace.exp ((w - Complex.log (ρ : ℂ)) • (-A)) a
  obtain ⟨L, hL, hL0, hL1, hExp⟩ :=
    exists_isAnalyticContinuationAlong_log_circleMap hρ 1
  simp only [Int.cast_one, mul_one] at hL hL1
  have hExp' (t : I) : (Complex.exp ∘ L t) =ᶠ[𝓝 (circleMap 0 ρ (2 * Real.pi * t))] id :=
    (eventually_ne_nhds (circleMap_ne_center hρ.ne')).mono fun z hz ↦ hExp t z hz
  have hDiff : Differentiable ℂ Φ := by
    intro w
    exact (((-A).hasDerivAt_exp_smul_apply (w - Complex.log (ρ : ℂ)) a).comp_sub_const w
      (Complex.log (ρ : ℂ))).differentiableAt
  have hΦ : AnalyticOnNhd ℂ Φ univ := hDiff.differentiableOn.analyticOnNhd isOpen_univ
  refine ⟨fun t z ↦ Φ (L t z), hL.analyticAt_comp (Φ := Φ) (fun t _ ↦ hΦ _ (mem_univ _)),
    ?_, ?_, ?_, ?_⟩
  · intro t
    filter_upwards [(hL.analyticAt t (mem_univ _)).eventually_analyticAt,
      (hExp' t).eventuallyEq_nhds] with z hzL hzExp
    exact hasDerivAt_logarithmicHorizontal A a _ hzL.continuousAt hzExp
  · simp [Φ, hL0]
  · simp [Φ, hL0]
  · simp [Φ, hL1, add_sub_cancel_left, smul_neg, neg_smul]

end ContinuousLinearMap
