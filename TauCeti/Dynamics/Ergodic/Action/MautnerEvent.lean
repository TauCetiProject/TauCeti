/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.Preimage

/-!
# The Mautner phenomenon for events

An event that is invariant under a subgroup up to a null set is also invariant
under a symmetry that the subgroup contracts. It suffices that the conjugates
converge to the identity almost everywhere on the space.
-/

public section

open Filter MeasureTheory Set
open scoped Topology symmDiff

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] {μ : Measure X} [IsFiniteMeasure μ] {A : Subgroup G}
  {u : G} {s : Set X}

/-- Suppose `A` preserves the measure and a sequence in `A` conjugates
the action of `u` to maps that converge to the identity almost everywhere. Then `u`
preserves each almost invariant event for `A` up to a null set. -/
theorem preimage_smul_ae_eq_of_tendsto_conj (a : ℕ → A)
    (hA : ∀ b : A, MeasurePreserving (b • ·) μ μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((a n : G) * u * (a n : G)⁻¹) • x) atTop (𝓝 x))
    (hu : MeasurePreserving (u • ·) μ μ) (hs : MeasurableSet[aeSMulInvariants A μ] s) :
    (u • ·) ⁻¹' s =ᵐ[μ] s := by
  obtain ⟨hs, hi⟩ := measurableSet_aeSMulInvariants.mp hs
  let F (n : ℕ) (x : X) := ((a n : G) * u * (a n : G)⁻¹) • x
  have hmp (n : ℕ) : MeasurePreserving (F n) μ μ := by
    simp only [F, mul_smul]
    exact (hA (a n)).comp (hu.comp (hA (a n)⁻¹))
  have ht := tendsto_measure_symmDiff_preimage_of_ae_tendsto hmp (MeasurePreserving.id μ) h hs
  rw [← measure_symmDiff_eq_zero_iff]
  refine tendsto_nhds_unique tendsto_const_nhds (ht.congr fun n ↦ ?_)
  change μ ((F n ⁻¹' s) ∆ s) = μ (((u • ·) ⁻¹' s) ∆ s)
  rw [← (hA (a n)).measure_preimage
    ((hs.preimage (hmp n).measurable).symmDiff hs).nullMeasurableSet, preimage_symmDiff]
  have he : (a n • ·) ⁻¹' (F n ⁻¹' s) = (u • ·) ⁻¹' ((a n • ·) ⁻¹' s) := by
    ext x
    change ((a n : G) * u * (a n : G)⁻¹) • ((a n : G) • x) ∈ s ↔ (a n : G) • u • x ∈ s
    rw [mul_smul, inv_smul_smul, mul_smul]
  rw [he]
  exact measure_congr (ae_eq_set_symmDiff (hu.quasiMeasurePreserving.preimage_ae_eq (hi _)) (hi _))

end TauCeti
