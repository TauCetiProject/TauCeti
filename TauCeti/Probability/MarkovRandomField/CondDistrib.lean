/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.MarkovRandomField.FullConditional
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Kernel.Disintegration.WithDensity

/-!
# Full conditionals are versions of conditional distributions

For a finite law with density against a finite product of σ-finite reference measures,
`ae_siteNormalizer_ne_zero_and_ne_top` rules out exceptional conditioning configurations
almost surely. `condDistrib_ae_eq_withDensity_fullConditional` identifies the conditional
law of one coordinate given all the others with the pointwise prescription of Besag
(*Spatial interaction and the statistical analysis of lattice systems*, 1974, §2).

Only the coordinate whose law is requested needs to be standard Borel. The result is
almost everywhere: changing the density on a null set can change a whole conditional
at a particular configuration without affecting the conditional distribution as a version.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S] {E : S → Type*} [∀ j, MeasurableSpace (E j)]
  (ρ : ∀ j, Measure (E j)) [∀ j, SigmaFinite (ρ j)]
  {π : (∀ j, E j) → ℝ≥0} {P : Measure (∀ j, E j)}

-- Put the conditioning variables first, as required by `Measure.condKernel`.
private theorem exists_siteJointDensity (hπ : AEMeasurable π (Measure.pi ρ))
    (hP : P = (Measure.pi ρ).withDensity fun x ↦ (π x : ℝ≥0∞)) (i : S) :
    let μ := Measure.pi fun j : {j // j ≠ i} ↦ ρ j
    let X := fun (x : ∀ j, E j) (j : {j // j ≠ i}) ↦ x j
    ∃ f : ((∀ j : {j // j ≠ i}, E j) × E i) → ℝ≥0∞,
      AEMeasurable f (μ.prod (ρ i)) ∧ P.map (fun x ↦ (X x, x i)) = (μ.prod (ρ i)).withDensity f ∧
      (∀ x, siteNormalizer ρ π i x = ∫⁻ y, f (X x, y) ∂ρ i) ∧
      ∀ x y, fullConditional ρ π i x y = f (X x, y) / siteNormalizer ρ π i x := by
  intro μ X
  let e := (MeasurableEquiv.piSplitAt i E).trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e (Measure.pi ρ) (μ.prod (ρ i)) :=
    Measure.measurePreserving_swap.comp (measurePreserving_piSplitAt ρ i)
  let f (p) : ℝ≥0∞ := π (e.symm p)
  have hf : AEMeasurable f (μ.prod (ρ i)) :=
    hπ.coe_nnreal_ennreal.comp_quasiMeasurePreserving (he.symm e).quasiMeasurePreserving
  have hmap : (fun x ↦ (X x, x i)) = ⇑e := by
    funext x
    simp [e, X, MeasurableEquiv.trans_apply]
  have hfiber (x : ∀ j, E j) (y : E i) : (π (Function.update x i y) : ℝ≥0∞) = f (X x, y) := by
    have h : e (Function.update x i y) = (X x, y) := by
      rw [← hmap]
      exact Prod.ext (funext fun j ↦ Function.update_of_ne j.property _ _) (Function.update_self ..)
    simp only [f, ← h, MeasurableEquiv.symm_apply_apply]
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [hmap, hP, e.map_withDensity, he.map_eq]
  · intro x
    rw [siteNormalizer_def]
    exact lintegral_congr (hfiber x)
  · intro x y
    rw [fullConditional_def, hfiber]

variable [IsFiniteMeasure P]

/-- The site normalizer of a finite law is almost surely nonzero and finite, even if the
density vanishes on some fibres or has nonintegrable sections. -/
theorem ae_siteNormalizer_ne_zero_and_ne_top (hπ : AEMeasurable π (Measure.pi ρ))
    (hP : P = (Measure.pi ρ).withDensity fun x ↦ (π x : ℝ≥0∞)) (i : S) :
    ∀ᵐ x ∂P, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞ := by
  obtain ⟨f, hf, hjoint, hZ, -⟩ := exists_siteJointDensity ρ hπ hP i
  let X := fun (x : ∀ j, E j) (j : {j // j ≠ i}) ↦ x j
  have hX : Measurable X := by unfold X; fun_prop
  have hmarg := congrArg Measure.fst hjoint
  rw [Measure.fst_map_prodMk hX (measurable_pi_apply i), Measure.fst_prod_withDensity hf] at hmarg
  simp_rw [hZ]
  let Z (u) := ∫⁻ y, f (u, y) ∂ρ i
  refine ae_of_ae_map hX.aemeasurable (p := fun u ↦ Z u ≠ 0 ∧ Z u ≠ ∞) ?_
  have hfin : IsFiniteMeasure (P.map X) := inferInstance
  rw [hmarg] at hfin ⊢
  have hm := hf.lintegral_prod_right'
  rw [ae_withDensity_iff' hm]
  filter_upwards [ae_lt_top' hm (isFiniteMeasure_withDensity_iff.mp hfin)] with u hu h0
  exact ⟨h0, hu.ne⟩

/-- Under a finite law with density `π`, the conditional distribution at `i` given all
other sites has density `fullConditional ρ π i x` with respect to `ρ i`, almost surely.
Neither pointwise positivity nor a global assumption on the normalizers is necessary. -/
theorem condDistrib_ae_eq_withDensity_fullConditional (hπ : AEMeasurable π (Measure.pi ρ))
    (hP : P = (Measure.pi ρ).withDensity fun x ↦ (π x : ℝ≥0∞)) (i : S)
    [StandardBorelSpace (E i)] [Nonempty (E i)] :
    ∀ᵐ x ∂P, condDistrib (fun x ↦ x i) (fun x (j : {j // j ≠ i}) ↦ x j) P
        (fun j : {j // j ≠ i} ↦ x j) = (ρ i).withDensity (fullConditional ρ π i x) := by
  obtain ⟨f, hf, hjoint, hZ, hd⟩ := exists_siteJointDensity ρ hπ hP i
  let X := fun (x : ∀ j, E j) (j : {j // j ≠ i}) ↦ x j
  have hX : Measurable X := by unfold X; fun_prop
  have hY := measurable_pi_apply (X := E) i
  have hae := Measure.condKernel_ae_eq_withDensity_of_eq_prod_withDensity hjoint hf
  rw [Measure.fst_map_prodMk hX hY] at hae
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := P) hX hY
    (κ := (P.map fun x ↦ (X x, x i)).condKernel) (by
      rw [← Measure.fst_map_prodMk hX hY, Measure.disintegrate])
  filter_upwards [ae_of_ae_map hX.aemeasurable hcond,
    ae_of_ae_map hX.aemeasurable hae] with x hx hx'
  rw [hx, hx']
  congr 1
  funext y
  rw [hd, hZ]

end TauCeti
