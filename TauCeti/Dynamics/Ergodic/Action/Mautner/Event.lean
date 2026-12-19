/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.MulAction
import TauCeti.MeasureTheory.Measure.Preimage

/-!
# The Mautner phenomenon for events

Let a subgroup `A` and an element `u` preserve the same finite measure.
If conjugates of `u` by elements of `A` converge almost everywhere to the
identity, then `u` preserves every almost invariant event for `A` up to a null set.

If conjugation by sequences in `A` contracts each element of a subgroup `U`,
`aeSMulInvariants_le_of_tendsto_conj` gives `aeSMulInvariants A μ ≤ aeSMulInvariants U μ`.

See G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent
groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994),
§10, pp. 386–387.
-/

public section

open Filter MeasureTheory Set
open scoped Topology symmDiff

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] {μ : Measure X} [IsFiniteMeasure μ] {A : Subgroup G}
  {u : G} {s : Set X}

/-- Suppose `A` and `u` preserve a finite measure and a sequence in `A` conjugates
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
  simp only [preimage_id] at ht
  rw [← measure_symmDiff_eq_zero_iff]
  refine tendsto_nhds_unique tendsto_const_nhds (ht.congr fun n ↦ ?_)
  rw [← (hA (a n)).measure_preimage
    ((hs.preimage (hmp n).measurable).symmDiff hs).nullMeasurableSet, preimage_symmDiff]
  have he : (a n • ·) ⁻¹' (F n ⁻¹' s) = (u • ·) ⁻¹' ((a n • ·) ⁻¹' s) := by
    ext x
    simp only [mem_preimage, F, Subgroup.smul_def, mul_smul, inv_smul_smul]
  rw [he]
  exact measure_congr (ae_eq_set_symmDiff (hu.quasiMeasurePreserving.preimage_ae_eq (hi _)) (hi _))

variable [SMulInvariantMeasure A X μ] [TopologicalSpace G] [ContinuousSMul G X]

/-- If each element of `U` contracts under conjugation by a sequence in `A`, every
almost invariant event for `A` is almost invariant for `U`. The sequence may depend
on the element. -/
theorem aeSMulInvariants_le_of_tendsto_conj {U : Subgroup G} [SMulInvariantMeasure U X μ]
    (h : ∀ u : U, ∃ a : ℕ → A,
      Tendsto (fun n ↦ (a n : G) * (u : G) * (a n : G)⁻¹) atTop (𝓝 1)) :
    aeSMulInvariants A μ ≤ aeSMulInvariants U μ := by
  intro s hs
  refine measurableSet_aeSMulInvariants.mpr ⟨(measurableSet_aeSMulInvariants.mp hs).1, ?_⟩
  intro u
  obtain ⟨a, ha⟩ := h u
  -- The action of u on X is the action of its value in G by Subgroup.smul_def.
  exact preimage_smul_ae_eq_of_tendsto_conj (u := (u : G)) a
    (fun b ↦ measurePreserving_smul b μ)
    (Eventually.of_forall fun x ↦ by simpa only [one_smul] using ha.smul_const x)
    (measurePreserving_smul u μ) hs

end TauCeti
