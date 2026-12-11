/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Order.Monovary
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Map
public import TauCeti.Analysis.FunctionalEquations.Monovary
public import TauCeti.MeasureTheory.Measure.Support
import Mathlib.Tactic.FunProp

/-!
# Almost everywhere monovariance and support

A closed comparison holding almost everywhere extends to the topological support. For two
continuous real observables this converts almost everywhere monovariance of their compositions
with a measurable map into pointwise monovariance on the support of its law. This lets
functional equations for pointwise comparisons apply to random variables without choosing
simultaneous representatives at every sample size.
-/

public section

open MeasureTheory

/-- Continuous real observables whose compositions with `T` vary together almost everywhere
vary together on the support of the law of `T`. Neither the source nor its measure needs a
topology, finiteness or a countability assumption. -/
theorem MeasureTheory.Measure.monovaryOn_support_map {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure X) {T : X → Y} (hT : AEMeasurable T μ) {f g : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      0 ≤ (f (T y) - f (T x)) * (g (T y) - g (T x))) :
    MonovaryOn f g (μ.map T).support := by
  have hinner : ∀ᵐ x ∂μ, ∀ y ∈ (μ.map T).support,
      0 ≤ (f y - f (T x)) * (g y - g (T x)) := by
    filter_upwards [h] with x hx
    have hc : IsClosed {y | 0 ≤ (f y - f (T x)) * (g y - g (T x))} :=
      isClosed_le continuous_const (by fun_prop)
    exact Measure.support_subset_of_isClosed hc ((ae_map_iff hT hc.measurableSet).mpr hx)
  apply monovaryOn_iff_forall_mul_nonneg.mpr
  intro x hx y hy
  have hc : IsClosed {x | 0 ≤ (f y - f x) * (g y - g x)} :=
    isClosed_le continuous_const (by fun_prop)
  exact Measure.support_subset_of_isClosed hc
    ((ae_map_iff hT hc.measurableSet).mpr (hinner.mono fun _ h ↦ h y hy)) hx

namespace TauCeti

open Finset

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g : X → ℝ}

private theorem monovary_sum_support_map (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {n : ℕ} (h : ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ),
      ∀ᵐ y ∂Measure.pi (fun _ : Fin n ↦ μ),
        0 ≤ ((∑ i, f (y i)) - ∑ i, f (x i)) * ((∑ i, g (y i)) - ∑ i, g (x i))) :
    Monovary (fun x : Fin n → (μ.map (fun x ↦ (f x, g x))).support ↦ ∑ i, (x i).val.1)
      (fun x : Fin n → (μ.map (fun x ↦ (f x, g x))).support ↦ ∑ i, (x i).val.2) := by
  have hpair := hf.prodMk hg
  have hmap := Measure.pi_map_pi (fun _ : Fin n ↦ hpair)
  have hsample : AEMeasurable (fun x : Fin n → X ↦ fun i ↦ (f (x i), g (x i)))
      (Measure.pi fun _ : Fin n ↦ μ) :=
    .of_eval fun i ↦ hpair.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have hs := (Measure.pi fun _ : Fin n ↦ μ).monovaryOn_support_map hsample
    (f := fun x ↦ ∑ i, (x i).1) (g := fun x ↦ ∑ i, (x i).2)
    (by fun_prop) (by fun_prop) h
  rw [hmap, Measure.support_pi] at hs
  intro x y hxy
  exact hs (i := fun i ↦ (x i).val) (fun i _ ↦ (x i).property)
    (j := fun i ↦ (y i).val) (fun i _ ↦ (y i).property) hxy

/-- If two real observables have almost everywhere monovarying sums for infinitely many sample
sizes, and the first is not almost surely constant, the second is almost surely a nonnegative
affine function of the first. No moment assumptions are required. -/
theorem exists_ae_eq_mul_add_of_monovary_sum (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hnc : ¬ ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c) {N : Set ℕ} (hN : N.Infinite)
    (h : ∀ n ∈ N, ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ),
      ∀ᵐ y ∂Measure.pi (fun _ : Fin n ↦ μ),
        0 ≤ ((∑ i, f (y i)) - ∑ i, f (x i)) * ((∑ i, g (y i)) - ∑ i, g (x i))) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ s : ℝ, g =ᵐ[μ] fun x ↦ r * f x + s := by
  let ν := μ.map (fun x ↦ (f x, g x))
  have hS : ∀ᵐ x ∂μ, (f x, g x) ∈ ν.support :=
    ae_of_ae_map (hf.prodMk hg) Measure.support_mem_ae
  have hnon : ∃ a b : ν.support, a.val.1 ≠ b.val.1 := by
    by_contra! hc
    have hμ : μ ≠ 0 := by
      intro hμ
      exact hnc ⟨0, by simp [hμ, Filter.EventuallyEq]⟩
    have : NeZero μ := ⟨hμ⟩
    obtain ⟨x, hx⟩ := hS.exists
    exact hnc ⟨f x, hS.mono fun y hy ↦ hc ⟨_, hy⟩ ⟨_, hx⟩⟩
  obtain ⟨r, hr, s, hrs⟩ := exists_mul_add_of_monovary_sum_of_infinite
    (g := fun x : ν.support ↦ x.val.2) hN hnon
    (fun n hn ↦ monovary_sum_support_map hf hg (h n hn))
  exact ⟨r, hr, s, hS.mono fun x hx ↦ hrs ⟨_, hx⟩⟩

end TauCeti
