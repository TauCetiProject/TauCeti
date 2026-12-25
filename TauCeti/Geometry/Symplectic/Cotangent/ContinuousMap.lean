/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.MeasureTheory.Integral.ContinuousMap.Bilinear

/-!
# The symplectic form on continuous phase fields

The canonical form is integrated pointwise. With full support, the resulting flat map is
injective. Its range consists of covectors represented by continuous fields. A covector
given by a trace at a boundary point need not belong to that range.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap

namespace TauCeti

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Integrate a symplectic form with continuous pairing over a compact base. -/
def SymplecticForm.integral (ω : SymplecticForm E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v w, B v w = ω v w) : SymplecticForm C(X, E) :=
  have alt : (B.integralPairing μ).toLinearMap₁₂.IsAlt := by
    intro f
    have h : ∀ v, B v v = 0 := fun v ↦ (hB v v).trans (ω.isAlt v)
    simp only [toLinearMap₁₂_apply_apply_apply, integralPairing_apply, h, integral_zero]
  { toBilinForm := (B.integralPairing μ).toLinearMap₁₂
    isAlt := alt
    nondegenerate := alt.isRefl.nondegenerate_iff_separatingLeft.mpr fun f hf ↦ by
      have hz := (B.integralPairing_eq_zero_iff μ f).mp (ContinuousLinearMap.ext hf)
      ext x
      apply ω.nondegenerate.1
      intro v
      exact (hB (f x) v).symm.trans (by rw [hz, zero_apply]) }

theorem SymplecticForm.integral_apply (ω : SymplecticForm E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v w, B v w = ω v w) (f g : C(X, E)) :
    ω.integral μ B hB f g = ∫ x, ω (f x) (g x) ∂μ := by
  simp only [integral, toLinearMap₁₂_apply_apply_apply, integralPairing_apply, hB]

/-- The weak symplectic form of a configuration field paired with a continuous momentum. -/
def fieldSymplecticForm : SymplecticForm C(X, E × StrongDual ℝ E) :=
  strongDualCotangentSymplecticForm.integral μ (strongDualCotangentSymplecticFormL E)
    strongDualCotangentSymplecticFormL_apply

theorem fieldSymplecticForm_apply (v w : C(X, E × StrongDual ℝ E)) :
    fieldSymplecticForm μ v w = ∫ x, (w x).2 (v x).1 - (v x).2 (w x).1 ∂μ := by
  simp only [fieldSymplecticForm, SymplecticForm.integral_apply,
    strongDualCotangentSymplecticForm_apply]

end TauCeti
