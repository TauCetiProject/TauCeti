/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.WedgeNorm
public import TauCeti.Dynamics.Cocycle.Measure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Logarithmic volume growth along a linear cocycle

Over a nonsingular transformation, an almost everywhere strongly measurable generator gives
almost everywhere strongly measurable logarithmic exterior-power norms at every time. If the
generator is also almost everywhere invertible, these observables satisfy the subadditive
inequality used in Kingman's theorem for volume growth.

## References

* L. Barreira, *Lyapunov Exponents*, (10.6), p. 207.
-/

public section

open MeasureTheory ContinuousLinearMap TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

/-- The logarithm of the volume growth in each exterior degree is almost everywhere strongly
measurable, even for generators that can drop rank. -/
theorem MeasureTheory.AEStronglyMeasurable.log_wedgeNorm_cocycle (hA : AEStronglyMeasurable A μ)
    (hT : QuasiMeasurePreserving T μ μ) (k n : ℕ) :
    AEStronglyMeasurable (fun x ↦ Real.log (wedgeNorm k (TauCeti.cocycle A T n x))) μ := by
  have hw := (continuous_wedgeNorm k).comp_aestronglyMeasurable (hA.cocycle hT n)
  exact (Real.measurable_log.comp_aemeasurable hw.aemeasurable).aestronglyMeasurable

/-- For an almost everywhere invertible generator, logarithmic volume growth over two
consecutive orbit segments is at most the sum of their logarithmic volume growths. -/
theorem MeasureTheory.QuasiMeasurePreserving.ae_log_wedgeNorm_cocycle_add_le
    (hT : QuasiMeasurePreserving T μ μ)
    (hA : ∀ᵐ x ∂μ, IsUnit (A x)) (k m n : ℕ) :
    ∀ᵐ x ∂μ, Real.log (wedgeNorm k (cocycle A T (m + n) x)) ≤
      Real.log (wedgeNorm k (cocycle A T m x)) +
        Real.log (wedgeNorm k (cocycle A T n (T^[m] x))) := by
  by_cases hk : k ≤ Module.finrank ℝ E
  · filter_upwards [hT.ae_isUnit_cocycle hA (m + n)] with x hx
    have hpos := wedgeNorm_pos (isHomeomorph_of_isUnit hx).injective hk
    rw [cocycle_add, mul_def] at hpos ⊢
    rw [add_comm]
    exact log_wedgeNorm_comp_le hpos
  · simp [wedgeNorm_eq_zero_of_finrank_lt _ (lt_of_not_ge hk)]
