/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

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

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

section Pairing

variable {𝕜 G : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G]
  (B : E →L[𝕜] F →L[𝕜] G) (μ : Measure X) [IsFiniteMeasure μ]

/-- The integral of a continuous bilinear map on a pair of continuous fields, with
the uniform topology on both inputs. -/
def integralPairing : C(X, E) →L[𝕜] C(X, F) →L[𝕜] G :=
  let T : C(X, G) →L[𝕜] G := (lsmul 𝕜 𝕜 (E := G)).flip.continuousMapIntegralCLM
    (integrable_const (μ := μ) (1 : 𝕜))
  (compL 𝕜 C(X, F) C(X, G) G T).comp
    (ContinuousMap.applyContinuousLinearMap.comp (B.compLeftContinuous 𝕜 X))

@[simp] theorem integralPairing_apply (f : C(X, E)) (g : C(X, F)) :
    B.integralPairing μ f g = ∫ x, B (f x) (g x) ∂μ := by
  simp [integralPairing, compL_apply]
  -- The additive homomorphism underlying composition on the left evaluates to B (f x).
  rfl

end Pairing

variable [NormedSpace ℝ E] [NormedSpace ℝ F]
  (B : E →L[ℝ] F →L[ℝ] ℝ) (μ : Measure X) [IsFiniteMeasure μ]

/-- With full support, a field pairs to zero against all continuous tests exactly
when its value at each point belongs to the left kernel of the pairing. -/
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
    simp [h]

/-- A left-separating pairing remains left-separating after integration against
an open-positive finite measure. -/
theorem integralPairing_injective [μ.IsOpenPosMeasure] (hB : Function.Injective B) :
    Function.Injective (B.integralPairing μ) := by
  intro f g h
  have he := (B.integralPairing_eq_zero_iff μ (f - g)).mp (by rw [map_sub, h, sub_self])
  ext x
  exact sub_eq_zero.mp (hB (by rw [map_zero]; exact he x))

end ContinuousLinearMap
