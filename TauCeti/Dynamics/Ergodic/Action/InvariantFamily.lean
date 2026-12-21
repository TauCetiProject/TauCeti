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

First extend invariance from the generators to the group. For an ergodic action,
the closure of the set is then constant almost everywhere. A countable basis
gives enough tests to determine each closure on one set of full measure.
-/

public section

open MeasureTheory Set Filter TopologicalSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Invariance almost everywhere under each generator extends to the generated group.
The exceptional set can depend on the group element. -/
theorem MeasureTheory.ae_smul_eq_of_mem_closure {G Y : Type*} [Group G] [MulAction G X]
    {S : Set G} [SMulInvariantMeasure (Subgroup.closure S) X μ] {D : X → Y}
    (h : ∀ g ∈ S, ∀ᵐ x ∂μ, D (g • x) = D x) {g : G} (hg : g ∈ Subgroup.closure S) :
    ∀ᵐ x ∂μ, D (g • x) = D x := by
  have ht (a : G) (ha : a ∈ Subgroup.closure S) : Tendsto (a • ·) (ae μ) (ae μ) :=
    tendsto_smul_ae μ (⟨a, ha⟩ : Subgroup.closure S)
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => simp
  | mul a b _ hb ha' hb' =>
    filter_upwards [(ht b hb).eventually ha', hb'] with x hx hy
    rw [mul_smul, hx, hy]
  | inv a ha h' =>
    filter_upwards [(ht _ (Subgroup.inv_mem _ ha)).eventually h'] with x hx
    rwa [smul_inv_smul, eq_comm] at hx

/-- If an invariant family meets each open set on a null measurable event,
the closures of its members agree almost everywhere under an ergodic action. -/
theorem ErgodicSMul.exists_ae_eq_closure_of_forall_ae_eq_smul (R : Type*) [SMul R X]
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
