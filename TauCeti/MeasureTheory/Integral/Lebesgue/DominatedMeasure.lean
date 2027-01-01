/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Integrals against dominated measures

## Small integrals

A function with finite nonnegative integral has uniformly small integrals against measures
that are dominated by a fixed measure and have small total mass. The quantitative estimate
here splits the function into a bounded simple function and an integrable remainder.
It applies without measurability of the function, using the lower Lebesgue integral.

This estimate controls the cost of completing partial transport plans when the cost has
an integrable marginal envelope, rather than a uniform bound.

## The bathtub principle

Let `μ` be dominated by `ν` on a set `I` with `ν I < ∞`, with at least the total mass `ν I`. If
`f ≤ c` on `I` and `c ≤ f` outside `I`, then `∫⁻ x in I, f x ∂ν ≤ ∫⁻ x, f x ∂μ`
(`TauCeti.setLIntegral_le_lintegral_of_restrict_le`): among the measures dominated by `ν`, filling
the sublevel set `I` of `f` is cheapest. For `ν = M • volume` the competitors are the measures with
a density at most `M`. The comparison of `I` with another set `s`, the case `μ = ν.restrict s`, is
`TauCeti.setLIntegral_le_of_measure_le`.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS, 2001, Theorem 1.14 (bathtub principle).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ≥0∞}

/-- A finite nonnegative integral admits a uniform bound against every dominated measure:
for each positive error `η`, the integral is at most `C` times the total mass plus `η`.
Neither finiteness of the reference measure nor measurability of `f` is needed. -/
theorem exists_lintegral_le_mul_measure_add_of_ne_top
    (hf : ∫⁻ x, f x ∂μ ≠ ∞) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ C : ℝ≥0, ∀ ν ≤ μ, ∫⁻ x, f x ∂ν ≤ C * ν univ + η := by
  by_cases hzero : ∫⁻ x, f x ∂μ = 0
  · exact ⟨0, fun ν hν ↦ (lintegral_mono' hν le_rfl).trans (by simp [hzero])⟩
  -- A simple function `φ ≤ f` whose integral is within `η` of that of `f`.
  have happrox : (∫⁻ x, f x ∂μ) - η < ∫⁻ x, f x ∂μ := ENNReal.sub_lt_self hf hzero hη.ne'
  conv_rhs at happrox => rw [lintegral_eq_nnreal]
  obtain ⟨φ, hφint⟩ := lt_iSup_iff.mp happrox
  obtain ⟨hφf : ∀ x, (φ x : ℝ≥0∞) ≤ f x, hlt⟩ := lt_iSup_iff.mp hφint
  have hres : ∫⁻ x, f x - φ x ∂μ < η := by
    rw [lintegral_sub φ.measurable.coe_nnreal_ennreal
      (ne_top_of_le_ne_top hf (lintegral_mono hφf)) (ae_of_all _ hφf)]
    apply ENNReal.sub_lt_of_lt_add (lintegral_mono hφf)
    apply ENNReal.lt_add_of_sub_lt_left (.inl hf)
    simpa only [← SimpleFunc.lintegral_eq_lintegral, SimpleFunc.coe_map,
      Function.comp_apply] using hlt
  -- The bounded part `φ` contributes at most `C * ν univ`, the remainder `f - φ` less than `η`.
  obtain ⟨C, hC⟩ := φ.exists_forall_le
  refine ⟨C, fun ν hν ↦ ?_⟩
  calc
    ∫⁻ x, f x ∂ν ≤ ∫⁻ x, φ x + (f x - φ x) ∂ν := lintegral_mono fun _ ↦ le_add_tsub
    _ = (∫⁻ x, (φ x : ℝ≥0∞) ∂ν) + ∫⁻ x, f x - φ x ∂ν :=
      lintegral_add_left φ.measurable.coe_nnreal_ennreal _
    _ ≤ C * ν univ + η := by
      gcongr
      · exact (lintegral_mono fun x ↦ ENNReal.coe_le_coe.mpr (hC x)).trans_eq (lintegral_const _)
      · exact (lintegral_mono' hν le_rfl).trans hres.le

/-- **The bathtub principle for dominated measures.** If `μ ≤ ν` on the set `I`, the total mass of
`μ` is at least `ν I < ∞`, `f ≤ c` holds `ν`-almost everywhere on `I` and `c ≤ f` holds `μ`-almost
everywhere outside `I`, then `∫⁻ x in I, f x ∂ν ≤ ∫⁻ x, f x ∂μ`. Neither `f` nor `I` needs to be
measurable. -/
theorem setLIntegral_le_lintegral_of_restrict_le {ν : Measure X} {I : Set X} (hfin : ν I ≠ ∞)
    (hμν : μ.restrict I ≤ ν.restrict I) (hmass : ν I ≤ μ univ) {c : ℝ≥0∞}
    (hle : ∀ᵐ x ∂ν, x ∈ I → f x ≤ c) (hge : ∀ᵐ x ∂μ, x ∉ I → c ≤ f x) :
    ∫⁻ x in I, f x ∂ν ≤ ∫⁻ x, f x ∂μ := by
  have hμI : μ I ≠ ∞ := ne_top_of_le_ne_top hfin (by simpa using hμν univ)
  have : IsFiniteMeasure (μ.restrict I) := ⟨by simpa using hμI.lt_top⟩
  -- The measurable hull `T` of `I` carries the same part of `μ`.
  set T := toMeasurable μ I
  have hT : MeasurableSet T := measurableSet_toMeasurable μ I
  have hIT : μ.restrict T = μ.restrict I := Measure.restrict_toMeasurable hμI
  -- The mass of `ν` on `I` that `μ` leaves unused is at most the mass of `μ` outside `T`.
  set ρ := ν.restrict I - μ.restrict I
  have hρ : ρ + μ.restrict I = ν.restrict I := Measure.sub_add_cancel_of_le hμν
  have hρmass : ρ univ ≤ μ Tᶜ := by
    rw [Measure.sub_apply MeasurableSet.univ hμν, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, tsub_le_iff_left,
      ← measure_toMeasurable (μ := μ) I, measure_add_measure_compl hT]
    exact hmass
  have hρle : ∫⁻ x, f x ∂ρ ≤ c * ρ univ := by
    -- Bound a measurable minorant of `f` with the same integral.
    obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq ρ f
    have hgc : ∀ᵐ x ∂ν.restrict I, g x ≤ c :=
      (ae_restrict_iff (measurableSet_le hg measurable_const)).2
        (hle.mono fun x hx hxI ↦ (hgf x).trans (hx hxI))
    rw [hfg, ← lintegral_const]
    exact lintegral_mono_ae ((Measure.absolutelyContinuous_of_le Measure.sub_le).ae_le hgc)
  calc ∫⁻ x in I, f x ∂ν = ∫⁻ x, f x ∂ρ + ∫⁻ x in I, f x ∂μ := by
        rw [← hρ, lintegral_add_measure]
    _ ≤ c * μ Tᶜ + ∫⁻ x in T, f x ∂μ := by
        rw [hIT]
        gcongr
        exact hρle.trans (by gcongr)
    _ ≤ ∫⁻ x in Tᶜ, f x ∂μ + ∫⁻ x in T, f x ∂μ := by
        gcongr
        rw [← setLIntegral_const]
        exact lintegral_mono_ae ((ae_restrict_iff' hT.compl).2
          (hge.mono fun x hx hxT ↦ hx fun hxI ↦ hxT (subset_toMeasurable μ I hxI)))
    _ = ∫⁻ x, f x ∂μ := by rw [add_comm, lintegral_add_compl _ hT]

end TauCeti
