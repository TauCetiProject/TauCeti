/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.LevyHierarchy.Elementary

/-!
# Examples: `Σ_0`- and `Σ_1`-elementary maps

The class `{∅}` is transitive, so its inclusion in the universe of sets is `Σ_0`-elementary. It is
not `Σ_1`-elementary: the sentence `∃ x, ∃ y, x ∈ y` holds in the universe and fails in `{∅}`. So
the hypothesis that the map is cofinal cannot be dropped from
`FirstOrder.Language.IsSigmaElementary.one_of_cofinal`.
-/

public section

universe u

namespace TauCeti.LevyHierarchyExample

open FirstOrder Language BoundedFormula

/-- The sentence `∃ x, ∃ y, x ∈ y`, with no free variables. -/
private def existsMem : Language.set.Formula (Fin 0) :=
  (mem.boundedFormula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) :
    Language.set.BoundedFormula (Fin 0) 2).exs

/-- The sentence `∃ x, ∃ y, x ∈ y` is `Σ_1`. -/
private theorem isLevySigma_existsMem : IsLevySigma 1 existsMem :=
  isLevySigma_succ_iff_exists_exs.2
    ⟨_, _, isLevyPi_zero_iff.2 (isDeltaZero_mem_boundedFormula₂ _ _), rfl⟩

/-- The class `{∅}` is transitive. -/
private theorem isTransitive_singleton_empty : ZFClass.IsTransitive ({∅} : Set ZFSet.{u}) :=
  ZFClass.isTransitive_iff_coe_subset.2 fun x hx y hy ↦ by
    rw [Set.mem_singleton_iff.1 hx] at hy
    exact absurd hy (ZFSet.notMem_empty y)

/-- The inclusion of `{∅}` in the universe is `Σ_0`-elementary. -/
theorem isSigmaElementary_zero_val_singleton_empty :
    IsSigmaElementary 0 (Subtype.val : ({∅} : Set ZFSet.{u}) → ZFSet.{u}) :=
  isTransitive_singleton_empty.isSigmaElementary_zero_val

/-- The inclusion of `{∅}` in the universe is not `Σ_1`-elementary. -/
theorem not_isSigmaElementary_one_val_singleton_empty :
    ¬IsSigmaElementary 1 (Subtype.val : ({∅} : Set ZFSet.{u}) → ZFSet.{u}) := by
  intro h
  have := (h.realize_iff isLevySigma_existsMem (v := Fin.elim0)).1
    (realize_exs.2 ⟨![∅, {∅}], by simp⟩)
  obtain ⟨a, ha⟩ := realize_exs.1 this
  have h₁ : (a 1 : ZFSet.{u}) = ∅ := Set.mem_singleton_iff.1 (a 1).property
  simp [h₁] at ha

end TauCeti.LevyHierarchyExample
