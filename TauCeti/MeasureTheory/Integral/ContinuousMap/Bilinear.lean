/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import TauCeti.MeasureTheory.Integral.ContinuousMap
import Mathlib.Tactic.GCongr

/-!
# Integrating a pairing of continuous sections

A bounded bilinear pairing can be integrated against a finite measure on a compact base.
For a measure of full support, one can test separation against continuous sections by
multiplying each constant test by the scalar pairing itself.
-/

public section

noncomputable section

open MeasureTheory Set

namespace ContinuousLinearMap

variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B : E →L[ℝ] F →L[ℝ] ℝ) (μ : Measure X) [IsFiniteMeasure μ]

theorem integrable_pairing (f : C(X, E)) (g : C(X, F)) :
    Integrable (fun x ↦ B (f x) (g x)) μ :=
  ((B.continuous.comp f.continuous).clm_apply g.continuous).integrable_of_compactSpace

/-- The integral pairing with the uniform topology on both spaces of sections. -/
def integralPairing : C(X, E) →L[ℝ] C(X, F) →L[ℝ] ℝ :=
  let T := LinearMap.mk₂ ℝ (fun (f : C(X, E)) (g : C(X, F)) ↦ ∫ x, B (f x) (g x) ∂μ)
    (fun f h g ↦ by
      simp only [add_apply, map_add]
      exact integral_add (B.integrable_pairing μ f g) (B.integrable_pairing μ h g))
    (fun r f g ↦ by simp only [smul_apply, map_smul, integral_smul])
    (fun f g h ↦ by
      simp only [add_apply, map_add]
      exact integral_add (B.integrable_pairing μ f g) (B.integrable_pairing μ f h))
    (fun r f g ↦ by simp only [smul_apply, map_smul, integral_smul])
  T.mkContinuous₂ (μ.real univ * ‖B‖) fun f g ↦ by
    rw [mul_assoc, mul_assoc, mul_comm (μ.real univ), ← mul_assoc]
    refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (B.le_opNorm₂ (f x) (g x)).trans (by
      gcongr
      · exact f.norm_coe_le_norm x
      · exact g.norm_coe_le_norm x)

theorem integralPairing_apply (f : C(X, E)) (g : C(X, F)) :
    B.integralPairing μ f g = ∫ x, B (f x) (g x) ∂μ :=
  (rfl)

theorem integralPairing_eq_zero_iff [μ.IsOpenPosMeasure] (f : C(X, E)) :
    B.integralPairing μ f = 0 ↔ ∀ x, B (f x) = 0 := by
  constructor
  · intro h x
    ext v
    let u : X → ℝ := fun y ↦ B (f y) v
    have hu : Continuous u := (B.continuous.comp f.continuous).clm_apply continuous_const
    let g : C(X, F) := ⟨fun y ↦ u y • v, hu.smul continuous_const⟩
    have hz : ∫ y, inner ℝ (u y) (u y) ∂μ = 0 := by
      simpa only [integralPairing_apply, g, ContinuousMap.coe_mk, map_smul, smul_eq_mul,
        u, Real.inner_apply, zero_apply] using congrArg (fun L : C(X, F) →L[ℝ] ℝ ↦ L g) h
    exact congrFun (hu.eq_zero_of_integral_inner_self_eq_zero hz) x
  · intro h
    ext g
    simp [integralPairing_apply, h]

theorem integralPairing_injective [μ.IsOpenPosMeasure] (hB : Function.Injective B) :
    Function.Injective (B.integralPairing μ) := by
  intro f g h
  have he := (B.integralPairing_eq_zero_iff μ (f - g)).mp (by rw [map_sub, h, sub_self])
  ext x
  exact sub_eq_zero.mp (hB (by rw [map_zero]; exact he x))

end ContinuousLinearMap
