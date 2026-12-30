/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.RegularCharacter

/-!
# Stabilization of upper-unitriangular matrices

The stabilization `u ↦ diag(u, 1)` embeds `Uₘ(R)` in `Uₙ(R)` for `m ≤ n`. This file proves this, and
computes the restriction to `Uₘ(R)` of the characters of `Uₙ(R)` attached to an additive character
of `R`.

## Main results

* `TauCeti.stabilizeGL_mem_upperUnitriangularGroup`: stabilization preserves upper-unitriangular
  matrices.
* `TauCeti.UpperUnitriangularGroup.adjacentChar_stabilizeGL`: the restriction of a character along
  the embedding `u ↦ diag(u, 1)` of `Uₘ₊₁(R)` in `Uₙ₊₁(R)`.
-/

public section

open Matrix

namespace TauCeti

/-- Stabilization sends upper-unitriangular matrices to upper-unitriangular matrices. -/
theorem stabilizeGL_mem_upperUnitriangularGroup {A : Type*} [Ring A] {m n : ℕ} (h : m ≤ n)
    {u : GL (Fin m) A} (hu : u ∈ upperUnitriangularGroup (Fin m) A) :
    stabilizeGL A h u ∈ upperUnitriangularGroup (Fin n) A := by
  rw [UpperUnitriangularGroup.mem_iff, isUpperUnitriangular_iff] at hu ⊢
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩ <;> rw [coe_stabilizeGL_apply]
  · split_ifs with h
    · exact hu.1 (Fin.mk_lt_mk.2 (Fin.lt_def.1 hij))
    · exact one_apply_ne hij.ne'
  · split_ifs with h
    · exact hu.2 _
    · exact one_apply_eq i

namespace UpperUnitriangularGroup

variable {R : Type*} [Ring R] {n : ℕ} {M : Type*} [Monoid M]

/-- The character of `Uₙ₊₁(R)` with coefficients `a₀, …, aₙ₋₁` restricts to the character of
`Uₘ₊₁(R)`, embedded by `u ↦ diag(u, 1)`, with coefficients `a₀, …, aₘ₋₁`. -/
theorem adjacentChar_stabilizeGL {m : ℕ} (h : m + 1 ≤ n + 1) (ψ : AddChar R M) (a : Fin n → R)
    (u : upperUnitriangularGroup (Fin (m + 1)) R) :
    adjacentChar ψ a ⟨stabilizeGL R h u, stabilizeGL_mem_upperUnitriangularGroup h u.property⟩ =
      adjacentChar ψ (a ∘ Fin.castLE (Nat.le_of_succ_le_succ h)) u := by
  rw [adjacentChar_apply, adjacentChar_apply]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Fin.castLEEmb (Nat.le_of_succ_le_succ h))))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.castLEEmb_apply, coe_stabilizeGL_apply, dite_eq_left (by simp)]
    congr 2
  · intro i _ hi
    have hi' : ¬ (i : ℕ) < m := fun hlt ↦ hi (by simpa using ⟨⟨i, hlt⟩, rfl⟩)
    simp [coe_stabilizeGL_apply, hi', one_apply_ne, i.castSucc_lt_succ.ne]

end UpperUnitriangularGroup

end TauCeti
