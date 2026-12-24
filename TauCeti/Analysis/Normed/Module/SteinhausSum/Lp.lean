/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import Mathlib.MeasureTheory.Group.Circle

/-!
# Steinhaus moments and Rademacher bounds on Bochner spaces

Rademacher bounds tested on vectors also control the corresponding diagonal action on
functions, with the same exponent in the spatial and phase variables. These estimates
allow operator-valued coefficients to be inserted into randomized Fourier estimates.
The phases may use any invariant probability measure on the unit circle.

The spatial norm of a pointwise Steinhaus moment also equals the joint spatial and phase
norm for any realization of independent uniform phases, on an arbitrary spatial measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Chapter 5 (operator-valued multiplier estimates).
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X Y S : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- A Rademacher bound controls sums with product-circle phases. -/
theorem RadBound.eLpNorm_sum_le {p : ℝ} {C : ℝ≥0} {s : Set (X →L[ℂ] Y)}
    (h : RadBound p s C) {ι : Type*} [Fintype ι] (A : ι → X →L[ℂ] Y)
    (hA : ∀ i, A i ∈ s) (x : ι → X) :
    eLpNorm (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • A i (x i)) (ENNReal.ofReal p)
      (Measure.pi fun _ ↦ ν) ≤
      C * eLpNorm (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • x i)
        (ENNReal.ofReal p) (Measure.pi fun _ ↦ ν) := by
  let e := Fintype.equivFin ι
  rw [(independentPhases_pi ν).eLpNorm_sum_smul_eq_ofReal_steinhausMoment e,
    (independentPhases_pi ν).eLpNorm_sum_smul_eq_ofReal_steinhausMoment e]
  simpa only [Function.comp_def, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
    ENNReal.ofReal_le_ofReal
      (radBound_iff.mp h _ (fun j ↦ A (e.symm j)) (fun j ↦ x (e.symm j)) (fun j ↦ hA (e.symm j)))

omit [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
private theorem aestronglyMeasurable_sum_circle_smul
    {ι : Type*} [Fintype ι] [MeasurableSpace S] {σ : Measure S}
    (g : ι → S → X) (hg : ∀ i, AEStronglyMeasurable (g i) σ) :
    AEStronglyMeasurable (fun z : S × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • g i z.1) (σ.prod (Measure.pi fun _ ↦ ν)) := by
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (by fun_prop : Continuous (fun ω : ι → Circle ↦ (ω i : ℂ)))
      |>.aestronglyMeasurable.comp_snd.smul ((hg i).comp_fst)

/-- Rademacher bounds lift to diagonal actions on Bochner functions, with the same
exponent in the spatial and independent phase variables. No integrability is required. -/
theorem RadBound.eLpNorm_sum_apply_prod_le [MeasurableSpace S] {σ : Measure S}
    {p : ℝ} {C : ℝ≥0} {s : Set (X →L[ℂ] Y)} (h : RadBound p s C) {ι : Type*} [Fintype ι]
    (A : ι → X →L[ℂ] Y) (hA : ∀ i, A i ∈ s)
    (f : ι → S → X) (hf : ∀ i, AEStronglyMeasurable (f i) σ) :
    eLpNorm (fun z : S × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • A i (f i z.1))
      (ENNReal.ofReal p) (σ.prod (Measure.pi fun _ ↦ ν)) ≤
      C * eLpNorm (fun z : S × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • f i z.1)
        (ENNReal.ofReal p) (σ.prod (Measure.pi fun _ ↦ ν)) := by
  have hleft := aestronglyMeasurable_sum_circle_smul (ν := ν) (fun i z ↦ A i (f i z))
    (fun i ↦ (A i).continuous.comp_aestronglyMeasurable (hf i))
  have hright := aestronglyMeasurable_sum_circle_smul (ν := ν) f hf
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hleft,
    eLpNorm_prod_eq_eLpNorm_eLpNorm hright, ← eLpNorm_const_mul_ennreal hright.eLpNorm_prod_right]
  exact eLpNorm_mono_eNorm_ae hleft.eLpNorm_prod_right
    (.of_forall fun x ↦ by simpa only [eNorm_eq_self] using h.eLpNorm_sum_le A hA (fun i ↦ f i x))

/-- The spatial norm of the Steinhaus moment is the joint norm with any realization of
independent uniform phases. The spatial measure need not be s-finite. -/
theorem IndependentPhases.eLpNorm_steinhausMoment_eq_prod
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {n : ℕ} {ε : Fin n → Ω → Circle}
    (hε : IndependentPhases ρ ε) [MeasurableSpace S] {σ : Measure S}
    (g : Fin n → S → X) (hg : ∀ i, AEStronglyMeasurable (g i) σ) (p : ℝ) :
    eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) (ENNReal.ofReal p) σ =
      eLpNorm (fun z : S × Ω ↦ ∑ i, (ε i z.2 : ℂ) • g i z.1)
        (ENNReal.ofReal p) (σ.prod ρ) := by
  have := hε.independent.isProbabilityMeasure
  have hm : AEStronglyMeasurable (fun z : S × Ω ↦ ∑ i, (ε i z.2 : ℂ) • g i z.1)
      (σ.prod ρ) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((hε.measurable i).subtypeVal.aestronglyMeasurable.comp_snd).smul ((hg i).comp_fst)
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hm, ← eLpNorm_ofReal _
    (.of_forall fun x ↦ steinhausMoment_nonneg (fun i ↦ g i x))]
  congr 1
  funext x
  simpa using
    (hε.eLpNorm_sum_smul_eq_ofReal_steinhausMoment (Equiv.refl _) (fun i ↦ g i x) p).symm

end TauCeti
