/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.Probability.Distributions.Steinhaus.Basic
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Rademacher bounds on Bochner spaces

Rademacher bounds tested on vectors also control the corresponding diagonal action on
functions, with the same exponent in the spatial and phase variables. These estimates
allow operator-valued coefficients to be inserted into randomized Fourier estimates.
The phases may use any invariant probability measure on the unit circle.

All finite families of independent phases have the same joint law, the normalized Haar measure of
the torus, so on every realization the `Lᵖ` norm of a phase sum is the Steinhaus moment of its
coefficients (`TauCeti.IndependentPhases.eLpNorm_sum_smul_eq_ofReal_steinhausMoment`).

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

/-- Two finite families of independent phases, possibly defined on different probability spaces,
have the same joint law, namely the normalized Haar measure of the torus `ι → Circle`. -/
private theorem IndependentPhases.map_eq_map {Ω Ω' ι : Type*} [Finite ι] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'} {r : ι → Ω → Circle}
    {s : ι → Ω' → Circle}
    (hr : IndependentPhases μ r) (hs : IndependentPhases μ' s) :
    μ.map (fun ω i => r i ω) = μ'.map (fun ω i => s i ω) := by
  have := hr.independent.isProbabilityMeasure
  have := hs.independent.isProbabilityMeasure
  have hrm : Measurable fun ω i => r i ω := Measurable.of_eval hr.measurable
  have hsm : Measurable fun ω i => s i ω := Measurable.of_eval hs.measurable
  -- Both laws are invariant probability measures on the compact group `ι → Circle`; the
  -- composite `(a * ·) ∘ _` is the coordinatewise rotation of `map_mul_eq`.
  have : (μ.map fun ω i => r i ω).IsMulLeftInvariant :=
    ⟨fun a => by rw [Measure.map_map (measurable_const_mul a) hrm]; exact hr.map_mul_eq a⟩
  have : (μ'.map fun ω i => s i ω).IsMulLeftInvariant :=
    ⟨fun a => by rw [Measure.map_map (measurable_const_mul a) hsm]; exact hs.map_mul_eq a⟩
  exact Measure.isMulLeftInvariant_eq_of_isProbabilityMeasure _ _

/-- **Moments of independent phase sums.** On every realization of a finite family of
independent phases, the `Lᵖ` norm of a phase sum is the Steinhaus moment of its coefficients,
listed along any enumeration `e` of the index type. -/
theorem IndependentPhases.eLpNorm_sum_smul_eq_ofReal_steinhausMoment {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) {n : ℕ} (e : ι ≃ Fin n) (x : ι → X) (p : ℝ) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) (ENNReal.ofReal p) μ =
      ENNReal.ofReal (steinhausMoment p (x ∘ e.symm)) := by
  -- The torus coordinates, listed along `e`, form a second realization of the same phases.
  have ht := (independentPhases_addCircle (ι := Fin n)).precomp e.injective
  have hc : Continuous fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • x i := by fun_prop
  have hlaw := hr.map_eq_map ht
  rw [← Function.comp_def (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • x i) (fun ω i ↦ r i ω),
    ← eLpNorm_map_measure hc.aestronglyMeasurable (Measurable.of_eval hr.measurable).aemeasurable,
    hlaw, eLpNorm_map_measure hc.aestronglyMeasurable
      (Measurable.of_eval ht.measurable).aemeasurable]
  have hsum : ((fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • x i) ∘
      fun (ω : Fin n → AddCircle (1 : ℝ)) i ↦ (ω (e i)).toCircle) =
      fun ω ↦ ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (x ∘ e.symm) j := by
    funext ω
    rw [Function.comp_apply, ← e.symm.sum_comp]
    simp
  have hm : MemLp (fun ω : Fin n → AddCircle (1 : ℝ) ↦
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (x ∘ e.symm) j) (ENNReal.ofReal p) volume :=
    MemLp.of_bound (by fun_prop : Continuous (fun ω : Fin n → AddCircle (1 : ℝ) ↦
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (x ∘ e.symm) j)).aestronglyMeasurable
      (∑ j, ‖(x ∘ e.symm) j‖) (.of_forall fun ω ↦
        (norm_sum_le _ _).trans_eq (by simp [norm_smul]))
  rw [hsum, steinhausMoment_def, ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne]

/-- The phase sum on the product circle has the Steinhaus moment defined using the
additive torus. -/
theorem eLpNorm_sum_circle_smul_eq_ofReal_steinhausMoment {n : ℕ} (x : Fin n → X)
    (p : ℝ) :
    eLpNorm (fun ω : Fin n → Circle ↦ ∑ i, (ω i : ℂ) • x i) (ENNReal.ofReal p)
      (Measure.pi fun _ ↦ ν) = ENNReal.ofReal (steinhausMoment p x) :=
  (independentPhases_pi ν).eLpNorm_sum_smul_eq_ofReal_steinhausMoment (Equiv.refl _) x p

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

end TauCeti
