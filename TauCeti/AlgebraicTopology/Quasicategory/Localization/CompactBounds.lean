/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.FilteredColimit

/-!
# Uniform compactness bounds for a small family of tests

A small collection of test edges, each with compact endpoints at a
possibly different cardinal, has a common regular bound. The same holds
for a small union of markings with individual bounds.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

variable {C : SSet.{u}} {W : Set (C _⦋1⦌)} {κ : Cardinal.{w}}

/-- Test compactness of the endpoints directly on one-simplices. -/
theorem hasCompactEndpoints_iff :
    HasCompactEndpoints W κ ↔
      ∀ s ∈ W, IsCardinalCompact (C.δ 1 s) κ ∧ IsCardinalCompact (C.δ 0 s) κ := by
  refine ⟨fun h s hs ↦ h (Edge.mk' s) hs, fun h x y e he ↦ ?_⟩
  simpa only [e.src_eq, e.tgt_eq] using h _ he

namespace HasCompactEndpoints

/-- Any subset inherits the same bound. -/
theorem mono {V : Set (C _⦋1⦌)} (h : HasCompactEndpoints W κ) (hV : V ⊆ W) :
    HasCompactEndpoints V κ :=
  fun _ _ e he ↦ h e (hV he)

/-- A small union admits a common regular bound above any prescribed cardinal. -/
theorem exists_iUnion {ι : Type*} [Small.{w} ι] (V : ι → Set (C _⦋1⦌))
    (h : ∀ i, ∃ ν : Cardinal.{w}, HasCompactEndpoints (V i) ν) (μ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, μ < κ ∧ κ.IsRegular ∧ HasCompactEndpoints (⋃ i, V i) κ := by
  choose k hk using h
  obtain ⟨ν, hν⟩ := Cardinal.bddAbove_of_small (s := Set.range k)
  let ρ := μ ⊔ ν ⊔ Cardinal.aleph0
  refine ⟨Order.succ ρ, Order.lt_succ_of_le (le_sup_left.trans le_sup_left),
    Cardinal.isRegular_succ le_sup_right, ?_⟩
  intro x y e he
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 he
  have hle : k i ≤ Order.succ ρ :=
    (hν (Set.mem_range_self i)).trans ((le_sup_right.trans le_sup_left).trans (Order.le_succ ρ))
  exact ((hk i).of_le hle) e hi

/-- Compactness at individual cardinals gives a uniform regular bound for a
small marking. -/
theorem exists_of_small [Small.{w} W]
    (h : ∀ s ∈ W, (∃ κ₁ : Cardinal.{w}, IsCardinalCompact (C.δ 1 s) κ₁) ∧
      ∃ κ₂ : Cardinal.{w}, IsCardinalCompact (C.δ 0 s) κ₂) (μ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, μ < κ ∧ κ.IsRegular ∧ HasCompactEndpoints W κ := by
  have hs (s : W) : ∃ ν : Cardinal.{w}, HasCompactEndpoints ({s.val} : Set (C _⦋1⦌)) ν := by
    obtain ⟨⟨κ₁, h₁⟩, ⟨κ₂, h₂⟩⟩ := h _ s.property
    refine ⟨κ₁ ⊔ κ₂, hasCompactEndpoints_iff.2 ?_⟩
    rintro _ rfl
    exact ⟨IsCardinalCompact.of_le _ le_sup_left, IsCardinalCompact.of_le _ le_sup_right⟩
  obtain ⟨κ, hκ, hr, hU⟩ := exists_iUnion (fun s : W ↦ {s.val}) hs μ
  exact ⟨κ, hκ, hr, hU.mono fun s hs ↦ Set.mem_iUnion.2 ⟨⟨s, hs⟩, rfl⟩⟩

/-- A small set of maps between objects of varying compactness ranks
defines an accessible inclusion if the ambient quasicategory has filtered
colimits above some bound. -/
theorem isAccessibleFunctor_of_small [C.Quasicategory] [Small.{w} W]
    (h : ∀ s ∈ W, (∃ κ₁ : Cardinal.{w}, IsCardinalCompact (C.δ 1 s) κ₁) ∧
      ∃ κ₂ : Cardinal.{w}, IsCardinalCompact (C.δ 0 s) κ₂)
    (μ : Cardinal.{w}) [HasCardinalFilteredColimits C μ] :
    IsAccessibleFunctor.{w} (localObjects W).ι := by
  obtain ⟨κ, hκ, -, hW⟩ := exists_of_small h μ
  have := HasCardinalFilteredColimits.of_le C hκ.le
  exact hW.isAccessibleFunctor

end HasCompactEndpoints

end SSet
