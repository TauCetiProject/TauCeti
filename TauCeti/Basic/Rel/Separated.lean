/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Rel.Separated

import Mathlib.Order.TeichmullerTukey

/-!
# Maximal separated subsets

Being an `R`-separated subset of `s` is a property of finite character, so by the
Teichmüller–Tukey lemma every `R`-separated subset of `s` extends to a maximal one. No finiteness
is assumed. Combined with `SetRel.IsCover.of_maximal_isSeparated`, this produces covers of
arbitrary sets by separated subsets.
-/

public section

namespace SetRel

variable {X : Type*} {R : SetRel X X} {s t : Set X}

/-- Every `R`-separated subset `t` of `s` is contained in a maximal `R`-separated subset of `s`. -/
theorem IsSeparated.exists_le_maximal (hts : t ⊆ s) (ht : R.IsSeparated t) :
    ∃ N, t ⊆ N ∧ Maximal (fun N ↦ N ⊆ s ∧ R.IsSeparated N) N := by
  have hA : Order.IsOfFiniteCharacter {N | N ⊆ s ∧ R.IsSeparated N} := by
    refine fun N ↦ ⟨fun hN u huN _ ↦ ⟨huN.trans hN.1, hN.2.mono_right huN⟩, fun hN ↦ ?_⟩
    refine ⟨fun x hx ↦ (hN {x} (Set.singleton_subset_iff.mpr hx) (Set.finite_singleton x)).1
      (Set.mem_singleton x), fun x hx y hy hxy ↦ ?_⟩
    exact (hN {x, y} (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
      ((Set.finite_singleton y).insert x)).2 (by simp) (by simp) hxy
  exact hA.exists_maximal ⟨hts, ht⟩

end SetRel
