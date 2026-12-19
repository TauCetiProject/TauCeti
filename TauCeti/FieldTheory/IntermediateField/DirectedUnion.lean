/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite subextensions of a directed union

Let `E` be a finite-dimensional intermediate field of a field extension `L/K`. Let `F` be a
directed family of intermediate fields, indexed by a nonempty type. If `E` lies in the supremum
of the family, then `E` lies in one member of the family.

## Main definitions

None.

## Main results

* `IntermediateField.exists_le_of_le_iSup_of_directed`: a finite-dimensional intermediate field
  inside the supremum of a directed family lies in one member of the family.

## References

None. The statement is elementary field theory.
-/

public section

/-- A finite-dimensional intermediate field `E` in the supremum of a directed family `F` lies in
one member `F i`. The index type must be nonempty, since the empty supremum is `⊥`. -/
theorem IntermediateField.exists_le_of_le_iSup_of_directed {K L ι : Type*} [Field K] [Field L]
    [Algebra K L] [Nonempty ι] (E : IntermediateField K L) [FiniteDimensional K E]
    (F : ι → IntermediateField K L) (hF : Directed (· ≤ ·) F) (hE : E ≤ ⨆ i, F i) :
    ∃ i, E ≤ F i := by
  let b := Module.finBasis K E
  -- Each basis vector lies in one member of the family, by the union formula for directed sets.
  have hmem : ∀ k, ∃ i, (b k : L) ∈ F i := by
    intro k
    have hx : (b k : L) ∈ ⨆ i, F i := hE (b k).property
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hF, Set.mem_iUnion] at hx
    exact hx
  choose g hg using hmem
  -- The finitely many indices `g k` have a common upper bound `z` in the directed family.
  obtain ⟨z, hz⟩ := Directed.finite_set_le hF (Set.finite_range g)
  have hbz : ∀ k, (b k : L) ∈ F z := fun k =>
    (hz (g k) (Set.mem_range_self k) : F (g k) ≤ F z) (hg k)
  refine ⟨z, fun x hx => ?_⟩
  -- The coordinates of `x` in the basis `b` give a finite K-linear combination of basis vectors.
  have hx_eq : x = ∑ k, b.repr ⟨x, hx⟩ k • (b k : L) := by
    have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [IntermediateField.coe_sum] at h
    -- The coercion to `L` maps the scalar action of `K` on `E` to the action on `L` by definition.
    exact h.symm
  rw [hx_eq]
  exact sum_mem fun k _ => IntermediateField.smul_mem (F z) (hbz k)
