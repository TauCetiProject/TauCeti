/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.Probability.MarkovRandomField.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.SigmaFiniteDensity
import TauCeti.MeasureTheory.Integral.Lebesgue.Support
import TauCeti.Probability.Independence.CondDistrib
import TauCeti.Probability.MarkovRandomField.CondDistrib

/-!
# The local Markov property of a Markov random field

Let `P` be a finite law on a finite product of standard Borel spaces, with a density `π` against a
product of reference measures. If `π` is a Markov random field for a graph `G`, that is, if its full
conditionals depend only on the neighbours wherever the normalizers are nonzero and finite, then
under `P` the coordinate at each site is conditionally independent of the coordinates at the other
non-neighbouring sites, given the coordinates at the neighbours. The reference measures need not be
σ-finite, because `P` is carried by a box with σ-finite sides.

The Markov property of `π` is pointwise, and changing `π` on a null set can destroy it without
changing `P`. So only this implication is stated: conditional independence under `P` does not imply
that a given version of the density is a Markov random field.

## Main statements

* `TauCeti.IsMarkovRandomField.condIndepFun`: the local Markov property, as conditional independence
  of random variables.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy. Statist.
  Soc. Ser. B* 36 (1974), 192–236, §2 and §3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S] {E : S → Type*} [∀ j, MeasurableSpace (E j)]
  [∀ j, StandardBorelSpace (E j)] {ρ : ∀ j, Measure (E j)}
  {G : SimpleGraph S} {π : (∀ j, E j) → ℝ≥0} {P : Measure (∀ j, E j)} [IsFiniteMeasure P]

/-- **The local Markov property.** If a finite law has a density with respect to a product measure
that is a Markov random field for `G`, the coordinate at `i` is conditionally independent of the
coordinates at the sites other than `i` and its neighbours, given the coordinates at the neighbours
of `i`. -/
theorem IsMarkovRandomField.condIndepFun (h : IsMarkovRandomField ρ G π)
    (hπ : AEMeasurable π (Measure.pi ρ))
    (hP : P = (Measure.pi ρ).withDensity fun x ↦ (π x : ℝ≥0∞)) (i : S) :
    (fun x ↦ x i) ⟂ᵢ[fun x (j : {j // G.Adj i j}) ↦ x j, (by fun_prop); P]
      (fun x (j : {j // j ≠ i ∧ ¬ G.Adj i j}) ↦ x j) := by
  rcases isEmpty_or_nonempty (E i) with hE | hE
  · rw [condIndepFun_iff_condExp_inter_preimage_eq_mul (by fun_prop) (by fun_prop)]
    exact fun _ _ _ _ ↦ ae_of_all _ fun x ↦ hE.elim (x i)
  -- Restrict the reference measures to sets on which they are σ-finite.
  have hfin : IsFiniteMeasure ((Measure.pi ρ).withDensity fun x ↦ (π x : ℝ≥0∞)) := by rwa [← hP]
  obtain ⟨T, -, hσ, hT, hline⟩ :=
    (ENNReal.aefinStronglyMeasurable_of_aemeasurable (isFiniteMeasure_withDensity_iff.1 hfin)
      hπ.coe_nnreal_ennreal).exists_sigmaFinite_withDensity_pi_eq
  let ρ' (j : S) : Measure (E j) := (ρ j).restrict (T j)
  have hπ' : AEMeasurable π (Measure.pi ρ') :=
    hπ.mono_measure (Measure.pi_mono fun _ ↦ Measure.restrict_le_self)
  have hline' := (withDensity_absolutelyContinuous (Measure.pi ρ) fun x ↦ (π x : ℝ≥0∞)).ae_le
    (hline i)
  rw [← hP] at hline' hT
  -- The full conditional at `i` is the conditional law of `x i` given all other coordinates, and it
  -- is determined by the neighbours of `i` where the normalizer is nonzero and finite.
  have hs := ((condDistrib_ae_eq_withDensity_fullConditional ρ' hπ' hT i).and
    (ae_siteNormalizer_ne_zero_and_ne_top ρ' hπ' hT i)).and hline'
  have hZ {x} (hx : ((fun y ↦ (π y : ℝ≥0∞)) ∘ Function.update x i) =ᵐ[(ρ i).restrict (T i)ᶜ] 0) :
      siteNormalizer ρ' π i x = siteNormalizer ρ π i x := by
    rw [siteNormalizer_def, siteNormalizer_def]
    exact setLIntegral_eq_lintegral_of_ae_compl_eq_zero (ae_imp_of_ae_restrict hx)
  have key := AEMeasurable.condIndepFun_comp_of_condDistrib_eq (μ := P) (Y := fun x ↦ x i)
    (X := fun x (j : {j // j ≠ i}) ↦ x j)
    (φ := fun (y : ∀ j : {j // j ≠ i}, E j) (j : {j // G.Adj i j}) ↦ y ⟨j, j.property.ne'⟩)
    (measurable_pi_apply i).aemeasurable (by fun_prop) (by fun_prop) hs
    fun x ⟨⟨hx, h0, htop⟩, hl⟩ x' ⟨⟨hx', h0', htop'⟩, hl'⟩ hxx' ↦ by
      have hfc : fullConditional ρ' π i x = fullConditional ρ' π i x' := by
        rw [hZ hl] at h0 htop
        rw [hZ hl'] at h0' htop'
        have := isMarkovRandomField_iff.1 h i x x' (fun j hj ↦ congrFun hxx' ⟨j, hj⟩)
          h0 htop h0' htop'
        funext y
        simpa only [fullConditional_def, hZ hl, hZ hl'] using congrFun this y
      rw [hx, hx', hfc]
  exact key.comp measurable_id
    (ψ := fun (y : ∀ j : {j // j ≠ i}, E j) (j : {j // j ≠ i ∧ ¬ G.Adj i j}) ↦
      y ⟨j, j.property.1⟩) (by fun_prop)

end TauCeti
