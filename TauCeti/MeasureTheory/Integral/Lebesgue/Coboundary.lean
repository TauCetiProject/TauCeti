/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Integration of a coboundary without a size bound

If T preserves a probability measure and c + f − f ∘ T is nonnegative,
the integral of this difference is c. The function f need not be integrable.
On a finite measure space, two real functions with the same distribution give equal
integrals for the positive and negative parts of their difference.
The probability formula gives the mean information of volume ratios in entropy comparisons.
-/

public section

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g : X → ℝ}

namespace AEMeasurable

/-- On a finite measure space, the positive and negative parts of the difference of two
equidistributed observables have equal integrals. Both integrals can be infinite. -/
theorem lintegral_ofReal_sub_symm (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (he : μ.map f = μ.map g) :
    ∫⁻ x, ENNReal.ofReal (f x - g x) ∂μ = ∫⁻ x, ENNReal.ofReal (g x - f x) ∂μ := by
  rw [TauCeti.lintegral_ofReal_sub_eq_lintegral_measure μ hg hf,
    TauCeti.lintegral_ofReal_sub_eq_lintegral_measure μ hf hg]
  apply lintegral_congr
  intro t
  have hlevel (u v : X → ℝ) :
      {x | v x ≤ t ∧ t < u x} = (u ⁻¹' Ioi t) \ (v ⁻¹' Ioi t) := by
    ext x
    simp [and_comm]
  rw [hlevel, hlevel]
  refine measure_sdiff_symm (hf.nullMeasurable measurableSet_Ioi)
    (hg.nullMeasurable measurableSet_Ioi) ?_ (measure_ne_top μ _)
  rw [← Measure.map_apply_of_aemeasurable hf measurableSet_Ioi, he,
    Measure.map_apply_of_aemeasurable hg measurableSet_Ioi]

/-- On a finite measure space, a constant plus the difference of two equidistributed functions
has the same integral as the constant if the sum is nonnegative almost everywhere. -/
theorem lintegral_ofReal_add_sub_eq (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (he : μ.map f = μ.map g) {c : ℝ}
    (hp : ∀ᵐ x ∂μ, 0 ≤ c + f x - g x) :
    ∫⁻ x, ENNReal.ofReal (c + f x - g x) ∂μ = ENNReal.ofReal c * μ univ := by
  by_cases hc : 0 ≤ c
  case neg =>
    rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hc), zero_mul]
    apply le_antisymm _ bot_le
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x - g x) ∂μ := by
        exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by linarith)
      _ = ∫⁻ x, ENNReal.ofReal (g x - f x) ∂μ := lintegral_ofReal_sub_symm hf hg he
      _ = 0 := by
        rw [← lintegral_zero (μ := μ)]
        apply lintegral_congr_ae
        filter_upwards [hp] with x hx using ENNReal.ofReal_of_nonpos (by linarith)
  have hfin : (∫⁻ x, ENNReal.ofReal (g x - f x) ∂μ) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _x, ENNReal.ofReal c ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hp] with x hx using ENNReal.ofReal_le_ofReal (by linarith)
      _ < ∞ := by rw [lintegral_const]; finiteness
  apply (ENNReal.add_left_inj hfin).mp
  have hgf : AEMeasurable (fun x ↦ ENNReal.ofReal (g x - f x)) μ :=
    (hg.sub hf).ennreal_ofReal
  have hfg : AEMeasurable (fun x ↦ ENNReal.ofReal (f x - g x)) μ :=
    (hf.sub hg).ennreal_ofReal
  rw [← lintegral_add_right' _ hgf, ← lintegral_const,
    ← lintegral_ofReal_sub_symm hf hg he, ← lintegral_add_right' _ hfg]
  apply lintegral_congr_ae
  filter_upwards [hp] with x hx using ENNReal.ofReal_add_sub_add_ofReal_sub hc hx

end AEMeasurable

namespace MeasureTheory.MeasurePreserving

/-- The mean of a nonnegative shifted coboundary under a probability
equals the shift. -/
theorem lintegral_coboundary {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X}
    (hT : MeasurePreserving T ν ν) (hf : AEMeasurable f ν) {c : ℝ}
    (hp : ∀ᵐ x ∂ν, 0 ≤ c + f x - f (T x)) :
    ∫⁻ x, ENNReal.ofReal (c + f x - f (T x)) ∂ν = ENNReal.ofReal c := by
  have hf' : AEMeasurable f (ν.map T) := by rwa [hT.map_eq]
  have he : ν.map f = ν.map (f ∘ T) := by
    rw [← hf'.map_map_of_aemeasurable hT.aemeasurable, hT.map_eq]
  simpa only [measure_univ, mul_one, Function.comp_apply] using
    hf.lintegral_ofReal_add_sub_eq (hf.comp_quasiMeasurePreserving hT.quasiMeasurePreserving) he hp

end MeasureTheory.MeasurePreserving
