/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.FunctionalEquations.Monovary
public import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.PiWithDensity
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Almost everywhere monovarying sample sums

Two real observables whose sums vary together almost everywhere, for independent samples of
infinitely many sizes, are almost everywhere affinely related. The almost everywhere comparison
is transferred to a pointwise comparison on the support of the joint law of the two observables
(`MeasureTheory.Measure.monovaryOn_support_map`). There the functional equation for monovarying
sample sums applies without choosing simultaneous representatives at every sample size.
-/

public section

open MeasureTheory Finset

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

/-- Almost everywhere monovariance of the sums of two real observables over samples of size `n`
gives pointwise monovariance of the sums of the two coordinates over samples of size `n` from the
support of their joint law. -/
theorem monovary_sum_support_map [IsFiniteMeasure μ] (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {n : ℕ} (h : ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ),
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
    (f := fun x ↦ ∑ i, (x i).1) (g := fun x ↦ ∑ i, (x i).2) (by fun_prop) (by fun_prop)
    (h.mono fun _ hx ↦ hx.mono fun _ hy hlt ↦
      sub_nonneg.mp (nonneg_of_mul_nonneg_left hy (sub_pos.mpr hlt)))
  rw [hmap, Measure.support_pi] at hs
  exact (monovaryOn_iff_monovary.mp hs).comp_right (Equiv.Set.univPi _).symm

/-- If two real observables have almost everywhere monovarying sums for infinitely many sample
sizes, and the first is not almost everywhere constant, the second is almost everywhere an affine
function of the first with nonnegative slope. No moment assumptions are required. -/
theorem exists_ae_eq_mul_add_of_monovary_sum [SigmaFinite μ] (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hnc : ¬ ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c) {N : Set ℕ} (hN : N.Infinite)
    (h : ∀ n ∈ N, ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ),
      ∀ᵐ y ∂Measure.pi (fun _ : Fin n ↦ μ),
        0 ≤ ((∑ i, f (y i)) - ∑ i, f (x i)) * ((∑ i, g (y i)) - ∑ i, g (x i))) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ s : ℝ, g =ᵐ[μ] fun x ↦ r * f x + s := by
  -- replace `μ` by a finite measure with the same null sets
  let μ' := μ.toFinite
  have hae : ae μ' = ae μ := ae_toFinite
  have hpi (n : ℕ) : Measure.pi (fun _ : Fin n ↦ μ') ≪ Measure.pi (fun _ : Fin n ↦ μ) :=
    Measure.AbsolutelyContinuous.pi fun _ ↦ toFinite_absolutelyContinuous μ
  have hf' : AEMeasurable f μ' := hf.mono_ac (toFinite_absolutelyContinuous μ)
  have hg' : AEMeasurable g μ' := hg.mono_ac (toFinite_absolutelyContinuous μ)
  let ν := μ'.map (fun x ↦ (f x, g x))
  have hS : ∀ᵐ x ∂μ, (f x, g x) ∈ ν.support :=
    hae ▸ ae_of_ae_map (hf'.prodMk hg') Measure.support_mem_ae
  have hnon : ∃ a b : ν.support, a.val.1 ≠ b.val.1 := by
    by_contra! hc
    have hμ : μ ≠ 0 := by
      intro hμ
      exact hnc ⟨0, by simp [hμ, Filter.EventuallyEq]⟩
    have : NeZero μ := ⟨hμ⟩
    obtain ⟨x, hx⟩ := hS.exists
    exact hnc ⟨f x, hS.mono fun y hy ↦ hc ⟨_, hy⟩ ⟨_, hx⟩⟩
  obtain ⟨r, hr, s, hrs⟩ := exists_mul_add_of_monovary_sum_of_infinite
    (g := fun x : ν.support ↦ x.val.2) hN hnon fun n hn ↦ monovary_sum_support_map hf' hg'
      ((hpi n).ae_le ((h n hn).mono fun _ hx ↦ (hpi n).ae_le hx))
  exact ⟨r, hr, s, hS.mono fun x hx ↦ hrs ⟨_, hx⟩⟩

end TauCeti
