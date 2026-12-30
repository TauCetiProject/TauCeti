/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.WithDensity
import TauCeti.MeasureTheory.Measure.GiryMonad

/-!
# Pointwise finite kernels

A kernel whose measures are individually finite is s-finite, even when their total masses have no
uniform bound. More generally, it suffices that the measures are finite on each set of a fixed
countable measurable cover (`ProbabilityTheory.Kernel.isSFiniteKernel_of_iUnion_eq_univ`).
Normalizing by one plus the total mass gives a bounded kernel, from which a pointwise finite kernel
is recovered by a finite measurable density. `Kernel.normalize` also applies to arbitrary kernels,
sending infinite-mass slices to zero, so it can be used with families that are only almost
everywhere finite. An almost everywhere measurable family of measures whose total masses are almost
everywhere finite agrees almost everywhere with a kernel of finite measures
(`TauCeti.ProbabilityTheory.Kernel.exists_isFiniteMeasure_ae_eq`), and one that is almost everywhere
finite on each set of a countable measurable cover agrees almost everywhere with an s-finite kernel
(`TauCeti.ProbabilityTheory.Kernel.exists_isSFiniteKernel_ae_eq`). This allows the parametric
integration API to apply to random finite and σ-finite measures without artificial deterministic
bounds.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- Rescale each slice by one plus its total mass to obtain a kernel of mass at most one.
Infinite-mass slices become zero; this is not normalization to a probability kernel. -/
noncomputable def normalize (κ : Kernel α β) : Kernel α β where
  toFun a := (1 + κ a Set.univ)⁻¹ • κ a
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [smul_apply, smul_eq_mul]
    exact (measurable_const.add (κ.measurable_coe .univ)).inv.mul (κ.measurable_coe hs)

/-- The slices of the normalized kernel. -/
@[simp]
theorem normalize_apply (κ : Kernel α β) (a : α) :
    κ.normalize a = (1 + κ a Set.univ)⁻¹ • κ a := (rfl)

instance (κ : Kernel α β) : IsFiniteKernel κ.normalize := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun a ↦ ?_⟩⟩
  rw [normalize_apply, smul_apply, smul_eq_mul]
  rcases eq_or_ne (κ a Set.univ) ∞ with h | h
  · simp [h]
  rw [ENNReal.inv_mul_le_iff (by simp) (by simp [h]), mul_one]
  exact le_add_self

/-- Recover a pointwise finite kernel from its normalization by a measurable density. -/
@[simp]
theorem withDensity_normalize (κ : Kernel α β) [∀ a, IsFiniteMeasure (κ a)] :
    κ.normalize.withDensity (fun a _ ↦ 1 + κ a Set.univ) = κ := by
  have hd : Measurable (Function.uncurry fun a (_ : β) ↦ 1 + κ a Set.univ) :=
    (measurable_const.add (κ.measurable_coe .univ)).comp measurable_fst
  ext a s _
  rw [Kernel.withDensity_apply' _ hd, MeasureTheory.lintegral_const,
    Measure.restrict_apply_univ, normalize_apply, smul_apply, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp [measure_ne_top]), one_mul]

/-- A pointwise finite kernel is s-finite. Uniform boundedness of the masses is unnecessary. -/
theorem isSFiniteKernel_of_isFiniteMeasure (κ : Kernel α β) [∀ a, IsFiniteMeasure (κ a)] :
    IsSFiniteKernel κ := by
  have h := isSFiniteKernel_withDensity_of_isFiniteKernel κ.normalize
    (f := fun a _ ↦ 1 + κ a Set.univ) (fun a _ ↦ by simp [measure_ne_top])
  rwa [withDensity_normalize] at h

/-- A kernel whose measures are all finite on each set of a fixed countable measurable cover is
s-finite. The masses of the sets need not be bounded uniformly in the parameter. -/
theorem isSFiniteKernel_of_iUnion_eq_univ (κ : Kernel α β) {s : ℕ → Set β}
    (hs : ∀ n, MeasurableSet (s n)) (hs_univ : ⋃ n, s n = Set.univ)
    (hκ : ∀ a n, κ a (s n) ≠ ∞) : IsSFiniteKernel κ := by
  have hd (n : ℕ) : MeasurableSet (disjointed s n) := .disjointed hs n
  have h_sum : κ = Kernel.sum fun n ↦ κ.restrict (hd n) := by
    ext1 a
    simp_rw [Kernel.sum_apply, Kernel.restrict_apply]
    rw [← Measure.restrict_iUnion (disjoint_disjointed s) hd, iUnion_disjointed, hs_univ,
      Measure.restrict_univ]
  have (n : ℕ) : IsSFiniteKernel (κ.restrict (hd n)) := by
    have (a : α) : IsFiniteMeasure (κ.restrict (hd n) a) := by
      rw [Kernel.restrict_apply, isFiniteMeasure_restrict]
      exact measure_ne_top_of_subset (disjointed_subset s n) (hκ a n)
    exact isSFiniteKernel_of_isFiniteMeasure _
  rw [h_sum]
  infer_instance

/-! ### Truncating measures that are infinite on a spanning set -/

section Truncation

variable {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]

/-- The measures on `S` that are finite on each of the sets `spanningSets ν n`. -/
@[expose] def windowFinite : Set (Measure S) := {μ | ∀ n, μ (spanningSets ν n) < ∞}

/-- Finiteness on the spanning sets is a measurable condition. -/
theorem measurableSet_windowFinite : MeasurableSet (windowFinite ν) := by
  simp only [windowFinite, Set.ofPred_forall]
  exact .iInter fun n ↦ measurableSet_lt
    (Measure.measurable_coe (measurableSet_spanningSets ν n)) measurable_const

open scoped Classical in
/-- The identity kernel on the measures finite on each set `spanningSets ν n`, extended by zero to
all measures. It is s-finite, which the identity kernel need not be. -/
noncomputable def truncKernel : Kernel (Measure S) S :=
  Kernel.piecewise (measurableSet_windowFinite ν) ⟨id, measurable_id⟩ 0

variable {ν}

/-- Truncation preserves measures finite on every spanning set. -/
theorem truncKernel_apply {μ : Measure S} (h : μ ∈ windowFinite ν) :
    truncKernel ν μ = μ := by
  classical
  simp [truncKernel, Kernel.piecewise_apply, h]

/-- Truncation sends all other measures to zero. -/
theorem truncKernel_apply_of_notMem {μ : Measure S} (h : μ ∉ windowFinite ν) :
    truncKernel ν μ = 0 := by
  classical
  simp [truncKernel, Kernel.piecewise_apply, h]

/-- Each truncated measure is finite on every spanning set. -/
theorem truncKernel_apply_lt_top (μ : Measure S) (n : ℕ) :
    truncKernel ν μ (spanningSets ν n) < ∞ := by
  by_cases h : μ ∈ windowFinite ν
  · rw [truncKernel_apply h]
    exact h n
  · simp [truncKernel_apply_of_notMem h]

instance : IsSFiniteKernel (truncKernel ν) :=
  Kernel.isSFiniteKernel_of_iUnion_eq_univ _ (measurableSet_spanningSets ν)
    (iUnion_spanningSets ν) fun μ n ↦ (truncKernel_apply_lt_top μ n).ne

instance (μ : Measure S) : SigmaFinite (truncKernel ν μ) :=
  ⟨⟨⟨spanningSets ν, fun _ ↦ trivial, truncKernel_apply_lt_top μ, iUnion_spanningSets ν⟩⟩⟩

/-- A random measure whose intensity is finite on the sets `spanningSets ν n` is almost surely
finite on them. -/
theorem ae_mem_windowFinite {α : Type*} [MeasurableSpace α] {Q : Measure α}
    {Z : α → Measure S} (hZ : AEMeasurable Z Q) (h : Q.bind Z = ν) :
    ∀ᵐ a ∂Q, Z a ∈ windowFinite ν := by
  exact Measure.ae_forall_measure_lt_top_of_bind hZ (s := spanningSets ν)
    (fun n ↦ by rw [h]; exact measure_spanningSets_lt_top ν n)

end Truncation

end ProbabilityTheory.Kernel

namespace TauCeti.ProbabilityTheory.Kernel

open _root_.ProbabilityTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}

/-- An almost everywhere measurable family `κ` of measures whose total masses are `μ`-almost
everywhere finite agrees `μ`-almost everywhere with a kernel of finite measures. -/
theorem exists_isFiniteMeasure_ae_eq {κ : α → Measure β} (hκ : AEMeasurable κ μ)
    (hfin : ∀ᵐ a ∂μ, κ a Set.univ < ∞) :
    ∃ η : Kernel α β, (∀ a, IsFiniteMeasure (η a)) ∧ ∀ᵐ a ∂μ, η a = κ a := by
  obtain ⟨κ', hκ', hmem, hae⟩ :=
    hκ.exists_ae_eq_range_subset (t := {m | m Set.univ < ∞}) hfin ⟨0, by simp⟩
  refine ⟨⟨κ', hκ'⟩, fun a ↦ ?_, ?_⟩
  · rw [Kernel.coe_mk]
    exact ⟨hmem (Set.mem_range_self a)⟩
  · filter_upwards [hae] with a ha
    rw [Kernel.coe_mk, ha]

/-- An almost everywhere measurable family `κ` of measures that is `μ`-almost everywhere finite on
each set of a fixed countable measurable cover agrees `μ`-almost everywhere with an s-finite
kernel. -/
theorem exists_isSFiniteKernel_ae_eq {κ : α → Measure β} (hκ : AEMeasurable κ μ) {s : ℕ → Set β}
    (hs : ∀ n, MeasurableSet (s n)) (hs_univ : ⋃ n, s n = Set.univ)
    (hfin : ∀ᵐ a ∂μ, ∀ n, κ a (s n) ≠ ∞) :
    ∃ η : Kernel α β, IsSFiniteKernel η ∧ ∀ᵐ a ∂μ, η a = κ a := by
  obtain ⟨κ', hκ', hmem, hae⟩ :=
    hκ.exists_ae_eq_range_subset (t := {m | ∀ n, m (s n) ≠ ∞}) hfin ⟨0, by simp⟩
  refine ⟨⟨κ', hκ'⟩, Kernel.isSFiniteKernel_of_iUnion_eq_univ _ hs hs_univ fun a ↦ ?_, ?_⟩
  · rw [Kernel.coe_mk]
    exact hmem (Set.mem_range_self a)
  · filter_upwards [hae] with a ha
    rw [Kernel.coe_mk, ha]

end TauCeti.ProbabilityTheory.Kernel
