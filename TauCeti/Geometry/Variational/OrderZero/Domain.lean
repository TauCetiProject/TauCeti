/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Topology.Algebra.Support.Evaluation
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth compact perturbations of a reference section

On a trivial bundle the admissible sections are smooth maps equal to the
reference outside a compact set. Every compactly supported smooth direction
through a given section gives an entire line in this set. If the base is
finite-dimensional and the domain is nonempty, every fibre value is attained.
-/

public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace TauCeti.OrderZero

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b s v : S → E}

/-- Smooth maps agreeing with the reference `b` outside a compact set.
The reference need not be smooth, so this set may be empty. -/
def sections (b : S → E) : Set (S → E) :=
  {s | ContDiff ℝ ∞ s ∧ s =ᶠ[coclosedCompact S] b}

theorem mem_sections :
    s ∈ sections b ↔ ContDiff ℝ ∞ s ∧ s =ᶠ[coclosedCompact S] b :=
  Iff.rfl

theorem mem_sections_iff :
    s ∈ sections b ↔ ContDiff ℝ ∞ s ∧ HasCompactSupport (s - b) := by
  rw [hasCompactSupport_iff_eventuallyEq]
  simp only [mem_sections, EventuallyEq, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]

theorem reference_mem (hb : ContDiff ℝ ∞ b) : b ∈ sections b :=
  mem_sections.mpr ⟨hb, .rfl⟩

theorem sections_eq_of_eventuallyEq {c : S → E} (h : b =ᶠ[coclosedCompact S] c) :
    sections b = sections c := by
  ext t
  rw [mem_sections, mem_sections]
  exact ⟨fun ht ↦ ⟨ht.1, ht.2.trans h⟩, fun ht ↦ ⟨ht.1, ht.2.trans h.symm⟩⟩

theorem sections_eq_iff {c : S → E} (h : (sections b).Nonempty) :
    sections b = sections c ↔ b =ᶠ[coclosedCompact S] c := by
  refine ⟨fun he ↦ ?_, sections_eq_of_eventuallyEq⟩
  obtain ⟨t, ht⟩ := h
  have ht' : t ∈ sections c := he ▸ ht
  exact (mem_sections.mp ht).2.symm.trans (mem_sections.mp ht').2

theorem add_smul_mem (hs : s ∈ sections b) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (t : ℝ) : s + t • v ∈ sections b := by
  rw [mem_sections] at hs ⊢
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
  have hv : HasCompactSupport v := hc.smul_right (f' := fun _ ↦ y - s x)
  have ht := add_smul_mem hs hd hv 1
  rw [one_smul] at ht
  refine ⟨s + v, ht, ?_, ?_⟩
  · simp [v, hx]
  · rw [add_sub_cancel_left]
    exact (tsupport_smul_subset_left φ (fun _ ↦ y - s x)).trans hu

end TauCeti.OrderZero
