/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth compact perturbations of a reference section

On a trivial bundle the admissible sections are smooth maps equal to the
reference outside a compact set. Every compactly supported smooth direction
gives an entire line of such sections, and every fibre value is attained.
The reference itself need not have compact support.
-/

public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace TauCeti.OrderZero

section

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b s v : S → E}

/-- The domain of integration for a fixed background. -/
@[expose] def sections (b : S → E) : Set (S → E) :=
  {s | ContDiff ℝ ∞ s ∧ s =ᶠ[coclosedCompact S] b}

theorem mem_sections_iff :
    s ∈ sections b ↔ ContDiff ℝ ∞ s ∧ HasCompactSupport (s - b) := by
  rw [hasCompactSupport_iff_eventuallyEq]
  simp only [sections, mem_ofPred, EventuallyEq, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]

theorem reference_mem (hb : ContDiff ℝ ∞ b) : b ∈ sections b :=
  ⟨hb, .rfl⟩

theorem sections_eq_of_eventuallyEq {c : S → E} (h : b =ᶠ[coclosedCompact S] c) :
    sections b = sections c := by
  ext t
  exact ⟨fun ht ↦ ⟨ht.1, ht.2.trans h⟩, fun ht ↦ ⟨ht.1, ht.2.trans h.symm⟩⟩

theorem sections_eq_iff {c : S → E} (h : (sections b).Nonempty) :
    sections b = sections c ↔ b =ᶠ[coclosedCompact S] c := by
  refine ⟨fun he ↦ ?_, sections_eq_of_eventuallyEq⟩
  obtain ⟨t, ht⟩ := h
  have ht' : t ∈ sections c := he ▸ ht
  exact ht.2.symm.trans ht'.2

theorem add_smul_mem (hs : s ∈ sections b) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (t : ℝ) : s + t • v ∈ sections b := by
  refine ⟨hs.1.add (contDiff_const.smul hv), ?_⟩
  filter_upwards [hs.2, hasCompactSupport_iff_eventuallyEq.mp hc] with x h₁ h₂
  simp only [Pi.add_apply, Pi.smul_apply, h₁, h₂, Pi.zero_apply, smul_zero, add_zero]

/-- Every zero-jet can be realized by a compact perturbation localized in a prescribed
neighbourhood. The given section can itself be a perturbation. -/
theorem exists_section_eq [FiniteDimensional ℝ S] (hs : s ∈ sections b)
    {x : S} {U : Set S} (hU : U ∈ 𝓝 x) (y : E) :
    ∃ t ∈ sections b, t x = y ∧ tsupport (t - s) ⊆ U := by
  obtain ⟨φ, hu, hc, hφ, _, hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  let v : S → E := fun a ↦ φ a • (y - s x)
  have hd : ContDiff ℝ ∞ v := hφ.smul contDiff_const
  have hsub : Function.support v ⊆ Function.support φ := by
    intro a ha
    exact fun he ↦ ha (by simp [v, he])
  have hv := hc.mono hsub
  have ht := add_smul_mem hs hd hv 1
  rw [one_smul] at ht
  refine ⟨s + v, ht, ?_, ?_⟩
  · simp [v, hx]
  · rw [add_sub_cancel_left]
    exact (closure_mono hsub).trans hu

end

variable {S E G : Type*} [TopologicalSpace S] [Zero G] {s b : S → E} {A : S → E → G}

/-- A pointwise quantity vanishes off a compact set on a perturbed section iff it
does so on the reference. No spatial regularity of the quantity is required. -/
theorem hasCompactSupport_eval_iff (hs : s =ᶠ[coclosedCompact S] b) :
    HasCompactSupport (fun x ↦ A x (s x)) ↔ HasCompactSupport (fun x ↦ A x (b x)) := by
  rw [hasCompactSupport_iff_eventuallyEq, hasCompactSupport_iff_eventuallyEq]
  have h : (fun x ↦ A x (s x)) =ᶠ[coclosedCompact S] fun x ↦ A x (b x) :=
    hs.mono fun x hx ↦ congrArg (A x) hx
  exact ⟨h.symm.trans, h.trans⟩

end TauCeti.OrderZero
