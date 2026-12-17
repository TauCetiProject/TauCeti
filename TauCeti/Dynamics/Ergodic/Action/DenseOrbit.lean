/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import TauCeti.MeasureTheory.Group.Action

/-!
# Dense orbits of ergodic actions

For an ergodic action, almost every orbit meets each open set of positive measure.
A countable basis then gives a single conull set of points whose orbits are dense
in the support.
-/

public section

open Filter Set MeasureTheory MulAction
open scoped Topology

variable {G X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

variable [Group G] [MulAction G X]

omit [TopologicalSpace X] in
/-- An almost invariant event of positive measure has full measure for an ergodic action. -/
@[to_additive
  /-- An almost invariant event of positive measure
has full measure for an ergodic additive action. -/]
theorem MeasureTheory.ae_mem_of_forall_preimage_smul_ae_eq_of_measure_ne_zero
    {M : Type*} [SMul M X]
    [ErgodicSMul M X μ] {s : Set X} (hs : NullMeasurableSet s μ)
    (hi : ∀ g : M, (g • ·) ⁻¹' s =ᵐ[μ] s) (hμ : μ s ≠ 0) : ∀ᵐ x ∂μ, x ∈ s :=
  (eventuallyEmptyOrUniv_iff.mp
    (MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq M hs hi)).resolve_right
    fun h ↦ hμ (measure_eq_zero_iff_ae_notMem.mpr h)

section DenseOrbit

variable (G) [OpensMeasurableSpace X] [ContinuousConstSMul G X] [ErgodicSMul G X μ]

/-- For an ergodic action, almost every orbit meets a given open set of positive measure. -/
@[to_additive
  /-- For an ergodic additive action, almost every orbit meets an open set of positive measure. -/]
theorem MeasureTheory.ae_exists_smul_mem_of_isOpen {s : Set X} (hs : IsOpen s)
    (hμs : μ s ≠ 0) : ∀ᵐ x ∂μ, ∃ g : G, g • x ∈ s := by
  let A := {x : X | ∃ g : G, g • x ∈ s}
  have ho : IsOpen A := by
    have : A = ⋃ g : G, (g • ·) ⁻¹' s := by ext; simp [A]
    rw [this]
    exact isOpen_iUnion fun g ↦ hs.preimage (continuous_const_smul g)
  have hi (g : G) : (g • ·) ⁻¹' A =ᵐ[μ] A := by
    refine ae_of_all μ fun x ↦ ?_
    simp only [mem_preimage, A, mem_ofPred_eq]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, by rwa [mul_smul]⟩,
      fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
  refine MeasureTheory.ae_mem_of_forall_preimage_smul_ae_eq_of_measure_ne_zero
      (s := A) ho.measurableSet.nullMeasurableSet hi ?_
  intro hA
  apply hμs
  apply measure_mono_null _ hA
  exact fun x hx ↦ ⟨1, by rwa [one_smul]⟩

open TopologicalSpace in
/-- For an ergodic action with continuous translations on a second-countable space,
almost every orbit has closure equal to the support.
The acting group need not be countable. -/
@[to_additive ae_closure_addOrbit_eq_support
  /-- For an ergodic additive action with continuous translations on a second-countable space,
almost every orbit has closure equal to the support. -/]
theorem MeasureTheory.ae_closure_orbit_eq_support [SecondCountableTopology X] :
    ∀ᵐ x ∂μ, closure (orbit G x) = μ.support := by
  have hb := isBasis_countableBasis X
  have h : ∀ᵐ x ∂μ, ∀ s ∈ countableBasis X, μ s ≠ 0 → ∃ g : G, g • x ∈ s := by
    rw [ae_ball_iff (countable_countableBasis X)]
    intro s hs
    by_cases hμs : μ s = 0
    · simp [hμs]
    exact (ae_exists_smul_mem_of_isOpen G (hb.isOpen hs) hμs).mono fun _ hx _ ↦ hx
  filter_upwards [h, Measure.support_mem_ae (μ := μ)] with x hx hxs
  refine Subset.antisymm
    (closure_minimal (Measure.orbit_subset_support hxs) Measure.isClosed_support) ?_
  intro y hy
  refine hb.mem_closure_iff.mpr fun t ht hyt ↦ ?_
  have hμt := hb.nhds_hasBasis.mem_measureSupport.mp hy t ⟨ht, hyt⟩
  obtain ⟨g, hg⟩ := hx t ht hμt.ne'
  exact ⟨g • x, hg, g, rfl⟩

end DenseOrbit
