/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Measure.SetwiseLimit
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-!
# Compactness for locally dominated random fields

When each finite-dimensional marginal of a family of probability measures is eventually
dominated by a finite reference measure, the family has a local limit along an ultrafilter.
The marginal limits are consistent and extend to the full product by Kolmogorov's extension
theorem. In particular, probability measures with fixed finite bounds on their marginals form a
compact set for local convergence.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Proposition (4.9) and Theorem (4.22).

## Related formalization

The construction via a projective family of dominated setwise limits follows
B. Braams, [lean-MSSS at 6826ba2](https://github.com/bjbraams/lean-MSSS/blob/6826ba2/MSSS/Lattice/Gibbs/Existence.lean#L558),
`MSSS.exists_tendstoLocally_of_eventually_domination`, adapted to the local convergence topology.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {I E : Type*} [MeasurableSpace E] [StandardBorelSpace E]

/-- Probability measures on a full product have a local limit along an ultrafilter if each
finite marginal is eventually dominated by a finite measure. Every marginal of the limit
obeys its corresponding bound. -/
public theorem exists_tendsto_localConvergence_of_eventually_map_restrict_le {κ : Type*}
    (u : Ultrafilter κ) (μ : κ → ProbabilityMeasure (univ : Set (I → E)))
    (ν : ∀ D : Finset I, Measure (D → E)) [∀ D, IsFiniteMeasure (ν D)]
    (hμ : ∀ D : Finset I, ∀ᶠ k in (u : Filter κ),
      (μ k).toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D) :
    ∃ η : ProbabilityMeasure (univ : Set (I → E)),
      (∀ D : Finset I, η.toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D) ∧
      Tendsto μ (u : Filter κ) (@nhds _ (localConvergence univ) η) := by
  classical
  let μD (D : Finset I) (k : κ) := (μ k).toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val)
  have hmeas (D : Finset I) :
      Measurable (D.restrict (π := fun _ ↦ E) ∘
        (Subtype.val : ↥(univ : Set (I → E)) → I → E)) :=
    (D.measurable_restrict (X := fun _ ↦ E)).comp
      (measurable_subtypeVal (p := fun x : I → E ↦ x ∈ (univ : Set (I → E))))
  choose P hP_le hP using fun D ↦ Measure.exists_le_tendsto_apply_of_eventually_le u (μD D)
    (ν D) (hμ D)
  have (D : Finset I) : IsProbabilityMeasure (P D) := by
    refine ⟨tendsto_nhds_unique (hP D univ MeasurableSet.univ) ?_⟩
    simp [μD, Measure.map_apply (hmeas D) MeasurableSet.univ]
  have hprojective : IsProjectiveMeasureFamily (α := fun _ : I ↦ E) P := by
    intro D B hBD
    have hr := Finset.measurable_restrict₂ (X := fun _ : I ↦ E) hBD
    have hmap (k : κ) : (μD D k).map (Finset.restrict₂ (π := fun _ ↦ E) hBD) = μD B k := by
      simp only [μD, Measure.map_map hr (hmeas D), ← Function.comp_assoc,
        Finset.restrict₂_comp_restrict]
    ext A hA
    rw [Measure.map_apply hr hA]
    refine tendsto_nhds_unique (hP B A hA) ((hP D _ (hr hA)).congr fun k ↦ ?_)
    rw [← Measure.map_apply hr hA, hmap]
  -- Use a compatible Polish topology only to extend the projective family.
  let := upgradeStandardBorel E
  let Q := projectiveLimit (α := fun _ : I ↦ E) P hprojective
  let e := MeasurableEquiv.Set.univ (I → E)
  let η := Q.toProbabilityMeasure.map e.symm
  have he : (e : ↥(univ : Set (I → E)) → I → E) = Subtype.val :=
    (MeasurableEquiv.coe_toEquiv e).symm.trans (Equiv.Set.coe_univ (I → E))
  have hη (D : Finset I) : η.toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) = P D := by
    have hcomp : (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ∘ e.symm =
        D.restrict (π := fun _ ↦ E) := by
      rw [← he, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
      Measure.map_map (hmeas D) e.symm.measurable, hcomp]
    exact (isProjectiveLimit_projectiveLimit hprojective) D
  refine ⟨η, fun D ↦ (hη D).trans_le (hP_le D), tendsto_localConvergence_iff.2 fun C hC ↦ ?_⟩
  obtain ⟨D, A, hA, rfl⟩ := (mem_measurableCylinders C).1 hC
  have hmass (m : ProbabilityMeasure (univ : Set (I → E))) :
      (m (Subtype.val ⁻¹' cylinder D A) : ℝ≥0∞) =
        m.toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) A := by
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, Measure.map_apply (hmeas D) hA,
      cylinder, preimage_comp]
  apply ENNReal.tendsto_coe.1
  simpa only [hmass, hη] using hP D A hA

/-- The probability measures on the full product whose finite-dimensional marginals are bounded
by prescribed finite measures form a compact set for local convergence. -/
public theorem isCompact_localConvergence_setOf_map_restrict_le
    (ν : ∀ D : Finset I, Measure (D → E)) [∀ D, IsFiniteMeasure (ν D)] :
    @IsCompact _ (localConvergence univ)
      {μ : ProbabilityMeasure (univ : Set (I → E)) |
        ∀ D : Finset I, μ.toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D} := by
  let := localConvergence (univ : Set (I → E))
  apply isCompact_iff_ultrafilter_le_nhds'.2
  intro u hu
  obtain ⟨η, hη, hlim⟩ :=
    exists_tendsto_localConvergence_of_eventually_map_restrict_le u id ν fun D ↦
      Filter.Eventually.mono (Ultrafilter.mem_coe.2 hu) fun _ h ↦ h D
  exact ⟨η, hη, tendsto_id'.1 hlim⟩

end TauCeti
