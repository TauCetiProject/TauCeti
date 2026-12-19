/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import Mathlib.MeasureTheory.Group.Circle
import TauCeti.Probability.Distributions.Steinhaus.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Rademacher bounds on Bochner spaces

Rademacher bounds tested on vectors also control the corresponding diagonal action on
functions, with the same exponent in the spatial and phase variables. These estimates
allow operator-valued coefficients to be inserted into randomized Fourier estimates.
The phases may use any invariant probability measure on the unit circle.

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

/-- The phase sum on the product circle has the Steinhaus moment defined using the
additive torus. -/
theorem eLpNorm_sum_circle_smul_eq_ofReal_steinhausMoment {n : ℕ} (x : Fin n → X)
    (p : ℝ) :
    eLpNorm (fun ω : Fin n → Circle ↦ ∑ i, (ω i : ℂ) • x i) (ENNReal.ofReal p)
      (Measure.pi fun _ ↦ ν) = ENNReal.ofReal (steinhausMoment p x) := by
  let q : (Fin n → AddCircle (1 : ℝ)) → (Fin n → Circle) := fun ω i ↦ (ω i).toCircle
  have hq : Measurable q := by fun_prop
  let ρ := (volume : Measure (Fin n → AddCircle (1 : ℝ))).map q
  have : IsProbabilityMeasure ρ := inferInstance
  have : ρ.IsMulLeftInvariant := ⟨fun a ↦ by
    rw [Measure.map_map (measurable_const_mul a) hq]
    exact (independentPhases_addCircle (ι := Fin n)).map_mul_eq a⟩
  have : IsHaarMeasure ρ := isHaarMeasure_of_isCompact_nonempty_interior ρ univ
    isCompact_univ (by simp) (by simp) (by simp)
  have : IsHaarMeasure (Measure.pi fun _ : Fin n ↦ ν) :=
    isHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ
      (by simp) (by simp) (by simp)
  have hρ : ρ = Measure.pi fun _ : Fin n ↦ ν :=
    isHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hc : Continuous (fun ω : Fin n → Circle ↦ ∑ i, (ω i : ℂ) • x i) := by fun_prop
  rw [← hρ, eLpNorm_map_measure hc.aestronglyMeasurable hq.aemeasurable]
  simp only [Function.comp_def, q, ← AddCircle.fourier_one]
  have hm : MemLp (fun ω : Fin n → AddCircle (1 : ℝ) ↦
      ∑ i, AddCircle.fourier (1 : ℤ) (ω i) • x i) (ENNReal.ofReal p) volume :=
    MemLp.of_bound (by fun_prop : Continuous (fun ω : Fin n → AddCircle (1 : ℝ) ↦
      ∑ i, AddCircle.fourier (1 : ℤ) (ω i) • x i)).aestronglyMeasurable
      (∑ i, ‖x i‖) (.of_forall fun ω ↦
        (norm_sum_le _ _).trans_eq (by simp [norm_smul]))
  rw [steinhausMoment_def]
  exact (ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne).symm

private theorem eLpNorm_sum_circle_smul_equivFin {ι : Type*} [Fintype ι]
    (x : ι → X) (p : ℝ) :
    eLpNorm (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • x i) (ENNReal.ofReal p)
      (Measure.pi fun _ ↦ ν) =
      ENNReal.ofReal (steinhausMoment p (fun j ↦ x ((Fintype.equivFin ι).symm j))) := by
  let e := (Fintype.equivFin ι).symm
  rw [← eLpNorm_sum_circle_smul_eq_ofReal_steinhausMoment (ν := ν)]
  have hm := measurePreserving_piCongrLeft (fun _ : ι ↦ ν) e
  have hc : Continuous (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • x i) := by fun_prop
  rw [← eLpNorm_comp_measurePreserving hc.aestronglyMeasurable hm]
  congr 1
  funext ω
  simp only [Function.comp_apply]
  rw [← e.sum_comp]
  simp only [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- A Rademacher bound controls sums with product-circle phases. -/
theorem RadBound.eLpNorm_sum_le {p : ℝ} {C : ℝ≥0} {s : Set (X →L[ℂ] Y)}
    (h : RadBound p s C) {ι : Type*} [Fintype ι] (A : ι → X →L[ℂ] Y)
    (hA : ∀ i, A i ∈ s) (x : ι → X) :
    eLpNorm (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • A i (x i)) (ENNReal.ofReal p)
      (Measure.pi fun _ ↦ ν) ≤
      C * eLpNorm (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • x i)
        (ENNReal.ofReal p) (Measure.pi fun _ ↦ ν) := by
  let e := (Fintype.equivFin ι).symm
  rw [eLpNorm_sum_circle_smul_equivFin, eLpNorm_sum_circle_smul_equivFin]
  simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
    ENNReal.ofReal_le_ofReal
      (radBound_iff.mp h _ (fun j ↦ A (e j)) (fun j ↦ x (e j)) (fun j ↦ hA (e j)))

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
