/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Nonzero fibers and covers by lines

A fiber of a linear map over a nonzero value meets each line through the origin in at most one
point. A set in such a fiber is therefore finite if it is covered by finitely many subspaces of
dimension at most one. In a plane this converts a finite proper-subspace cover into finiteness
of solutions of an equation such as `x + y = 1`.
-/

public section

namespace LinearMap

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- On a subspace of dimension at most one, a linear map takes a nonzero value at most once. -/
theorem subsingleton_setOf_mem_and_apply_eq_of_rank_le_one (f : V →ₗ[K] W)
    {L : Submodule K V} (hL : Module.rank K L ≤ 1) {b : W} (hb : b ≠ 0) :
    {x : V | x ∈ L ∧ f x = b}.Subsingleton := by
  obtain ⟨v, hv⟩ := (rank_submodule_le_one_iff' L).mp hL
  rintro x ⟨hx, hfx⟩ y ⟨hy, hfy⟩
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (hv hx)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hv hy)
  rw [map_smul] at hfx hfy
  have hv₀ : f v ≠ 0 := by
    intro h
    exact hb (by simpa [h] using hfx.symm)
  exact congrArg (· • v) (smul_left_injective K hv₀ (hfx.trans hfy.symm))

/-- A subset of a nonzero fiber covered by finitely many subspaces of dimension at most one
is finite. -/
theorem finite_of_submodule_cover_of_apply_eq (f : V →ₗ[K] W) {b : W} (hb : b ≠ 0)
    {A : Set V} (hA : ∀ x ∈ A, f x = b) {T : Set (Submodule K V)} (hT : T.Finite)
    (hrank : ∀ L ∈ T, Module.rank K L ≤ 1) (hcover : ∀ x ∈ A, ∃ L ∈ T, x ∈ L) :
    A.Finite := by
  have hfinite : (⋃ L ∈ T, {x : V | x ∈ L ∧ f x = b}).Finite :=
    hT.biUnion fun L hL ↦
      (f.subsingleton_setOf_mem_and_apply_eq_of_rank_le_one (hrank L hL) hb).finite
  refine hfinite.subset fun x hx ↦ ?_
  obtain ⟨L, hL, hxL⟩ := hcover x hx
  exact Set.mem_iUnion₂.mpr ⟨L, hL, hxL, hA x hx⟩

end LinearMap
