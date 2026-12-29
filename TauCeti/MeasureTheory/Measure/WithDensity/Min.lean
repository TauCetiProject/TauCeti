/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Events and the integral of a minimum of densities

Let `p` and `q` be densities with respect to a measure `ζ`, and let `a` and `b` be weights. The
integral `∫⁻ x, min (a * p x) (b * q x) ∂ζ` is a weighted sum of the masses of an event `E` under
the first measure and of its complement under the second one, for a suitable `E`. This remains true
if a measure which is singular with respect to `ζ` is added to the first measure
(`MeasureTheory.Measure.MutuallySingular.exists_measurableSet_eq_lintegral_min`).
-/

public section

open Set

open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- For a measure `ρ` singular with respect to `ζ`, densities `p` and `q`, and weights `a` and `b`,
some event `E` splits the integral of the least weighted density into the weighted masses of `E`
under `ρ + ζ.withDensity p` and of `Eᶜ` under `ζ.withDensity q`. -/
theorem MutuallySingular.exists_measurableSet_eq_lintegral_min {ρ ζ : Measure X} (hρ : ρ ⟂ₘ ζ)
    {p q : X → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q) (a b : ℝ≥0∞) :
    ∃ E, MeasurableSet E ∧ a * (ρ + ζ.withDensity p) E + b * ζ.withDensity q Eᶜ =
      ∫⁻ x, min (a * p x) (b * q x) ∂ζ := by
  -- the event where the second weighted density is the larger one, without a `ζ`-null set that
  -- carries `ρ`
  set F := {x | a * p x ≤ b * q x}
  have hF : MeasurableSet F := measurableSet_le (hp.const_mul _) (hq.const_mul _)
  have hE : MeasurableSet (F ∩ hρ.nullSet) := hF.inter hρ.measurableSet_nullSet
  have h_ae : (F ∩ hρ.nullSet : Set X) =ᵐ[ζ] F :=
    inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hρ.measure_compl_nullSet)
  refine ⟨F ∩ hρ.nullSet, hE, ?_⟩
  have h_p : (ρ + ζ.withDensity p) (F ∩ hρ.nullSet) = ∫⁻ x in F, p x ∂ζ := by
    rw [add_apply, measure_mono_null inter_subset_right hρ.measure_nullSet, zero_add,
      withDensity_apply _ hE, setLIntegral_congr h_ae]
  have h_q : ζ.withDensity q (F ∩ hρ.nullSet)ᶜ = ∫⁻ x in Fᶜ, q x ∂ζ := by
    rw [withDensity_apply _ hE.compl, setLIntegral_congr h_ae.compl]
  rw [h_p, h_q, ← lintegral_const_mul _ hp, ← lintegral_const_mul _ hq,
    ← lintegral_add_compl (fun x ↦ min _ _) hF]
  congr 1
  · exact setLIntegral_congr_fun hF fun x hx ↦ (min_eq_left hx).symm
  · exact setLIntegral_congr_fun hF.compl fun x hx ↦ (min_eq_right (not_le.1 hx).le).symm

end MeasureTheory.Measure
