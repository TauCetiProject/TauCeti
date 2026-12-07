/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Hall matchings for linearly independent families

`LinearIndependent.exists_injective_mem_support` uses Hall's marriage theorem to choose
distinct support elements of a linearly independent family of finitely supported vectors.
-/

public section

/-- A linearly independent family of finitely supported vectors has a system of distinct
representatives for its supports. -/
theorem LinearIndependent.exists_injective_mem_support {R ι α : Type*}
    [Semiring R] [StrongRankCondition R] {v : ι → α →₀ R} (hv : LinearIndependent R v) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ (v i).support := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective _).1
  intro s
  let t := s.biUnion fun i ↦ (v i).support
  let w : s → Finsupp.supported R R (t : Set α) := fun i ↦
    ⟨v i, (Finsupp.mem_supported _ _).2 fun _ hx ↦ Finset.mem_biUnion.mpr ⟨i, i.property, hx⟩⟩
  have hw : LinearIndependent R w :=
    (hv.comp _ Subtype.val_injective).of_comp (Finsupp.supported R R (t : Set α)).subtype
  let e := Finsupp.supportedEquivFinsupp (M := R) (R := R) (t : Set α)
  have hc : Fintype.card s ≤ Module.finrank R (t →₀ R) :=
    (hw.map_injOn e.toLinearMap e.injective.injOn).fintype_card_le_finrank
  simpa only [Module.finrank_finsupp_self, Fintype.card_coe] using hc
