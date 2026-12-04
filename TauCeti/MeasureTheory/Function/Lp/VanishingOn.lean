/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# `Lᵖ` sections vanishing on a set

The sections of `Lᵖ(μ, F)` vanishing almost everywhere on a set `s` form a submodule
`MeasureTheory.Lp.vanishingOn 𝕜 F p μ s` (`MeasureTheory.Lp.mem_vanishingOn_iff`), which shrinks
as `s` grows (`MeasureTheory.Lp.vanishingOn_anti`).

For a decreasing family of sets `s i`, the submodules `vanishingOn 𝕜 F p μ (s i)` increase, and a
finitely generated submodule below their supremum lies below one of them. So if every section of a
finitely generated space of `Lᵖ` sections vanishes on some `s i`, they all vanish on one common
`s i` (`Submodule.FG.exists_forall_ae_eq_zero_of_antitone`). Linear gluing uses this to give
finite-dimensional stabilizers of Fredholm operators a common bounded support.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Lp

variable {𝕜 F α : Type*} [NormedRing 𝕜] [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  [MeasurableSpace α]

variable (𝕜 F) in
/-- The submodule of `Lᵖ(μ, F)` of the sections vanishing almost everywhere on a set `s`. -/
def vanishingOn (p : ℝ≥0∞) (μ : Measure α) (s : Set α) : Submodule 𝕜 (Lp F p μ) where
  carrier := {η | ∀ᵐ x ∂μ, x ∈ s → η x = 0}
  zero_mem' := by filter_upwards [Lp.coeFn_zero F p μ] with x hx _ using hx
  add_mem' := fun {η η'} (hη : ∀ᵐ x ∂μ, _) (hη' : ∀ᵐ x ∂μ, _) ↦ by
    filter_upwards [Lp.coeFn_add η η', hη, hη'] with x hx h h' hxs
    rw [hx, Pi.add_apply, h hxs, h' hxs, add_zero]
  smul_mem' := fun c η (hη : ∀ᵐ x ∂μ, _) ↦ by
    filter_upwards [Lp.coeFn_smul c η, hη] with x hx h hxs
    rw [hx, Pi.smul_apply, h hxs, smul_zero]

variable {p : ℝ≥0∞} {μ : Measure α}

/-- A section lies in `vanishingOn 𝕜 F p μ s` when it vanishes almost everywhere on `s`. -/
@[simp]
theorem mem_vanishingOn_iff {s : Set α} {η : Lp F p μ} :
    η ∈ vanishingOn 𝕜 F p μ s ↔ ∀ᵐ x ∂μ, x ∈ s → η x = 0 :=
  Iff.rfl

/-- Sections vanishing on a set vanish on its subsets. -/
theorem vanishingOn_anti : Antitone (vanishingOn 𝕜 F p μ) := fun _ _ hst _ hη ↦
  mem_vanishingOn_iff.2 <| (mem_vanishingOn_iff.1 hη).mono fun _ hx hxs ↦ hx (hst hxs)

end MeasureTheory.Lp

/-- **Common vanishing set of finitely many sections.** Let `s i` be a decreasing family of sets.
If every section of a finitely generated space `S` of `Lᵖ` sections vanishes almost everywhere on
some `s i`, they all vanish almost everywhere on one common `s i`. -/
theorem Submodule.FG.exists_forall_ae_eq_zero_of_antitone {𝕜 F α ι : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] {s : ι → Set α}
    {S : Submodule 𝕜 (Lp F p μ)} (hS : S.FG) (hanti : Antitone s)
    (h : ∀ η ∈ S, ∃ i, ∀ᵐ x ∂μ, x ∈ s i → η x = 0) :
    ∃ i, ∀ η ∈ S, ∀ᵐ x ∂μ, x ∈ s i → η x = 0 := by
  -- The sections vanishing on `s i` form an increasing family of submodules.
  have hV : Monotone fun i ↦ Lp.vanishingOn 𝕜 F p μ (s i) :=
    Lp.vanishingOn_anti.comp hanti
  obtain ⟨i, hi⟩ := hS.exists_le_of_le_iSup hV.directed_le fun η hη ↦
    have ⟨i, hi⟩ := h η hη
    Submodule.mem_iSup_of_mem i (Lp.mem_vanishingOn_iff.2 hi)
  exact ⟨i, fun η hη ↦ Lp.mem_vanishingOn_iff.1 (hi hη)⟩
