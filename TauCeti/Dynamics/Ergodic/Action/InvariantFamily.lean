/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Topology.Bases

/-!
# Invariant families of sets

In the proof of measure classification, the Lie algebras of the stabilizers
of component measures form a family of closed sets. Suppose the family is invariant
almost everywhere under each scalar. For each open set `U`, assume that the event
that `D x` meets `U` is null measurable. With a countable basis in the target,
ergodicity then makes `closure (D x)` constant almost everywhere. For closed sets
this gives constancy of `D x` itself. See `exists_ae_closure_eq_of_forall_ae_smul_eq`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.
-/

public section

open MeasureTheory Set Filter TopologicalSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Let `D` be an invariant family of sets in a second-countable space over an ergodic
action. If the event that `D x` meets `U` is null measurable for every open `U`, then
the closure of `D x` is constant almost everywhere. -/
theorem MeasureTheory.exists_ae_closure_eq_of_forall_ae_smul_eq (R : Type*) [SMul R X]
    [ErgodicSMul R X μ] {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    {D : X → Set Y} (hm : ∀ U, IsOpen U → NullMeasurableSet {x | (U ∩ D x).Nonempty} μ)
    (he : ∀ r : R, ∀ᵐ x ∂μ, D (r • x) = D x) :
    ∃ C : Set Y, ∀ᵐ x ∂μ, closure (D x) = C := by
  obtain ⟨B, hb, _, hB⟩ := exists_countable_basis Y
  let H := {U : Set Y | ∀ᵐ x ∂μ, (U ∩ D x).Nonempty}
  have ha : ∀ᵐ x ∂μ, ∀ U ∈ B, (U ∩ D x).Nonempty ↔ U ∈ H := by
    refine (ae_ball_iff hb).mpr fun U hu ↦ ?_
    have hc := MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq R (hm U (hB.isOpen hu))
      (fun r ↦ by
        filter_upwards [he r] with x hx
        simp [hx])
    by_cases h : U ∈ H
    · exact Eventually.mono (show ∀ᵐ x ∂μ, (U ∩ D x).Nonempty from h)
        fun _ hx ↦ iff_of_true hx h
    have hn := (eventuallyEmptyOrUniv_iff.mp hc).resolve_left h
    exact hn.mono fun _ hx ↦ iff_of_false hx h
  refine ⟨{v | ∀ U ∈ B, v ∈ U → U ∈ H}, ha.mono fun x hx ↦ ?_⟩
  ext v
  rw [hB.mem_closure_iff, mem_ofPred_eq]
  exact forall_congr' fun U ↦ forall_congr' fun hu ↦ forall_congr' fun _ ↦ hx U hu
