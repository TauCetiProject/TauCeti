/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# `Lᵖ` sections vanishing on a set

The sections of `Lᵖ(μ, F)` vanishing almost everywhere on a set `s` form a submodule
`MeasureTheory.Lp.vanishingOn 𝕜 F p μ s` (`MeasureTheory.Lp.mem_vanishingOn_iff`), which shrinks
as `s` grows (`MeasureTheory.Lp.vanishingOn_anti`), is everything for `s = ∅`
(`MeasureTheory.Lp.vanishingOn_empty`) and turns unions into intersections
(`MeasureTheory.Lp.vanishingOn_union`). Splitting along a null measurable set `t` decomposes it
as `vanishingOn (s ∪ t) ⊔ vanishingOn (s ∪ tᶜ)`
(`MeasureTheory.Lp.vanishingOn_union_sup_vanishingOn_union_compl`), so if the sections vanishing
off `s` have infinite rank, so do those vanishing off `s \ t` or off `s ∩ t`
(`MeasureTheory.Lp.not_finite_vanishingOn_compl_diff_or_inter`). It is the kernel of the
cut-off to `s` (`MeasureTheory.Lp.mem_vanishingOn_iff_indicatorMultiplication_eq_zero`), and the
cut-off to the complement of `s` lands in it
(`MeasureTheory.Lp.indicatorMultiplication_compl_mem_vanishingOn`). For `p = 2`, sections
vanishing on two sets that cover the space are orthogonal
(`MeasureTheory.Lp.inner_eq_zero_of_mem_vanishingOn`).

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

/-- Every section vanishes on the empty set. -/
@[simp]
theorem vanishingOn_empty : vanishingOn 𝕜 F p μ ∅ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_vanishingOn_iff.2 <| Eventually.of_forall fun _ hx ↦ hx.elim

/-- A section vanishes on `s ∪ t` exactly when it vanishes on `s` and on `t`. -/
theorem vanishingOn_union (s t : Set α) :
    vanishingOn 𝕜 F p μ (s ∪ t) = vanishingOn 𝕜 F p μ s ⊓ vanishingOn 𝕜 F p μ t := by
  ext η
  simp only [Submodule.mem_inf, mem_vanishingOn_iff, mem_union, or_imp, eventually_and]

/-- `L²` sections vanishing on two sets that cover the space are orthogonal: their pointwise inner
product vanishes. -/
theorem inner_eq_zero_of_mem_vanishingOn {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {s t : Set α} (hst : s ∪ t = univ) {f g : Lp E 2 μ}
    (hf : f ∈ vanishingOn 𝕜 E 2 μ s) (hg : g ∈ vanishingOn 𝕜 E 2 μ t) : inner 𝕜 f g = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.mem_vanishingOn_iff.1 hf, Lp.mem_vanishingOn_iff.1 hg] with x hfx hgx
  rcases (hst ▸ mem_univ x : x ∈ s ∪ t) with hx | hx
  · simp [hfx hx]
  · simp [hgx hx]

/-- **Splitting along a null measurable set.** A section vanishing on `s` is the sum of its
cut-offs to `tᶜ` and to `t`, which vanish on `s ∪ t` and on `s ∪ tᶜ`. -/
theorem vanishingOn_union_sup_vanishingOn_union_compl {s t : Set α} (ht : NullMeasurableSet t μ) :
    vanishingOn 𝕜 F p μ (s ∪ t) ⊔ vanishingOn 𝕜 F p μ (s ∪ tᶜ) = vanishingOn 𝕜 F p μ s := by
  refine le_antisymm (sup_le (vanishingOn_anti subset_union_left)
    (vanishingOn_anti subset_union_left)) fun f hf ↦ ?_
  have h₁ := (Lp.memLp f).indicator ht.compl
  have h₂ := (Lp.memLp f).indicator ht
  have hf₁ : h₁.toLp _ ∈ vanishingOn 𝕜 F p μ (s ∪ t) := by
    filter_upwards [h₁.coeFn_toLp, mem_vanishingOn_iff.1 hf] with x hx hfx hxs
    rcases hxs with hxs | hxt
    · rw [hx, indicator_apply_eq_zero]
      exact fun _ ↦ hfx hxs
    · rw [hx, indicator_of_notMem (notMem_compl_iff.2 hxt)]
  have hf₂ : h₂.toLp _ ∈ vanishingOn 𝕜 F p μ (s ∪ tᶜ) := by
    filter_upwards [h₂.coeFn_toLp, mem_vanishingOn_iff.1 hf] with x hx hfx hxs
    rcases hxs with hxs | hxt
    · rw [hx, indicator_apply_eq_zero]
      exact fun _ ↦ hfx hxs
    · rw [hx, indicator_of_notMem hxt]
  convert Submodule.add_mem_sup hf₁ hf₂
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (h₁.toLp _) (h₂.toLp _), h₁.coeFn_toLp, h₂.coeFn_toLp]
    with x hx hx₁ hx₂
  rw [hx, Pi.add_apply, hx₁, hx₂, add_comm, indicator_self_add_compl_apply]

/-- **Infinite rank survives a split.** If the sections vanishing off `s` do not form a finite
module, then for a null measurable set `t` the sections vanishing off `s \ t`, or those vanishing
off `s ∩ t`, do not form a finite module: the first module is the sum of the other two. -/
theorem not_finite_vanishingOn_compl_diff_or_inter {s t : Set α} (ht : NullMeasurableSet t μ)
    (h : ¬ Module.Finite 𝕜 (vanishingOn 𝕜 F p μ sᶜ)) :
    ¬ Module.Finite 𝕜 (vanishingOn 𝕜 F p μ (s \ t)ᶜ) ∨
      ¬ Module.Finite 𝕜 (vanishingOn 𝕜 F p μ (s ∩ t)ᶜ) := by
  by_contra! hfin
  obtain ⟨_, _⟩ := hfin
  have hsplit : vanishingOn 𝕜 F p μ sᶜ =
      vanishingOn 𝕜 F p μ (s \ t)ᶜ ⊔ vanishingOn 𝕜 F p μ (s ∩ t)ᶜ := by
    rw [sdiff_eq, compl_inter, compl_inter, compl_compl]
    exact (vanishingOn_union_sup_vanishingOn_union_compl ht).symm
  exact h (hsplit ▸ inferInstance)

section Indicator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [Fact (1 ≤ p)] {s : Set α}

/-- A section vanishes almost everywhere on a measurable set `s` exactly when its cut-off to `s`
is zero: `vanishingOn 𝕜 F p μ s` is the kernel of `indicatorMultiplication 𝕜 p hs`. -/
theorem mem_vanishingOn_iff_indicatorMultiplication_eq_zero (hs : MeasurableSet s)
    {η : Lp F p μ} : η ∈ vanishingOn 𝕜 F p μ s ↔ indicatorMultiplication 𝕜 p hs η = 0 := by
  rw [mem_vanishingOn_iff, Lp.eq_zero_iff_ae_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, indicatorMultiplication_ae (𝕜 := 𝕜) hs η] with x hx hi
    by_cases hxs : x ∈ s <;> simp [hi, hxs, hx]
  · filter_upwards [h, indicatorMultiplication_ae (𝕜 := 𝕜) hs η] with x hx hi hxs
    simpa [hi, hxs] using hx

/-- Cutting a section off to the complement of a measurable set `s` gives a section vanishing
on `s`. -/
theorem indicatorMultiplication_compl_mem_vanishingOn (hs : MeasurableSet s) (f : Lp F p μ) :
    indicatorMultiplication 𝕜 p hs.compl f ∈ vanishingOn 𝕜 F p μ s := by
  filter_upwards [indicatorMultiplication_ae (𝕜 := 𝕜) hs.compl f] with x hx hxs
  rw [hx, indicator_of_notMem (notMem_compl_iff.2 hxs)]

end Indicator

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
