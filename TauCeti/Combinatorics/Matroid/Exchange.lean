/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Combinatorics.Matroid.Basic

/-!
# Basis exchange with one forbidden set

Removing one set from the family of all sets of a fixed finite size preserves basis exchange.
This gives a way to construct matroids from an almost complete list of bases.
-/

open Set

namespace TauCeti

/-- The sets of size `n` other than `S` satisfy the basis exchange axiom. -/
public theorem exchangeProperty_encard_eq_and_ne {α : Type*} {n : ℕ} {S : Set α} :
    Matroid.ExchangeProperty (fun B ↦ B.encard = n ∧ B ≠ S) := by
  rintro X Y ⟨hX, -⟩ ⟨hY, hYS⟩ a ⟨haX, haY⟩
  have outside {Z : Set α} (hZ : Z.encard = n) (hne : Y ≠ Z) : ∃ b ∈ Y, b ∉ Z :=
    not_subset.mp fun h ↦ hne <|
      (finite_of_encard_eq_coe hY).eq_of_subset_of_encard_le h (hZ.trans hY.symm).le
  obtain ⟨b, hbY, hbX⟩ := outside hX (fun h ↦ haY (h.symm.subset haX))
  have hb := (encard_exchange hbX haX).trans hX
  by_cases h : insert b (X \ {a}) = S
  · -- The forbidden exchange contains all of X except a. Any element of Y outside it works.
    subst S
    obtain ⟨c, hcY, hc⟩ := outside hb hYS
    have hcX : c ∉ X := fun h ↦ hc (mem_insert_of_mem _ ⟨h, ne_of_mem_of_not_mem hcY haY⟩)
    exact ⟨c, ⟨hcY, hcX⟩, (encard_exchange hcX haX).trans hX,
      fun he ↦ hc (he.subset (mem_insert c _))⟩
  exact ⟨b, ⟨hbY, hbX⟩, hb, h⟩

end TauCeti
