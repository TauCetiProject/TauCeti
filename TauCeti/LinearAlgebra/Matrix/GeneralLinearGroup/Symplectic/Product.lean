/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.GroupTheory.NormalSubgroup.Perfect.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Simple

/-!
# Normal subgroups of products of symplectic matrix groups

A finite tuple of symplectic spaces can have different ranks in different factors.
For perfect symplectic groups in positive rank, the simple central quotient detects a
surjective normal projection. A rank-zero factor contributes the trivial group.
-/

public section

namespace TauCeti.GLSymplecticFin

/-- A normal subgroup of a finite product of symplectic groups is the whole product if
each positive-rank factor is perfect and its projection contains a noncentral matrix. -/
theorem eq_top_of_forall_not_map_eval_le_center
    {K : Type*} [Field K] {ι : Type*} [Finite ι] {m : ι → ℕ}
    (hp : ∀ i, m i ≠ 0 → commutator (GLSymplecticFin (m i) K) = ⊤)
    (H : Subgroup (∀ i, GLSymplecticFin (m i) K)) [H.Normal]
    (hn : ∀ i, m i ≠ 0 →
      ¬ H.map (Pi.evalMonoidHom _ i) ≤ Subgroup.center (GLSymplecticFin (m i) K)) :
    H = ⊤ := by
  have hzero (i : ι) (hi : m i = 0) : Subsingleton (GLSymplecticFin (m i) K) := by
    rw [hi]
    exact subsingleton_zero K
  let : ∀ i, Group.IsPerfect (GLSymplecticFin (m i) K) := by
    intro i
    by_cases hi : m i = 0
    · have := hzero i hi
      infer_instance
    exact ⟨hp i hi⟩
  apply Subgroup.Normal.eq_top_of_map_eval_eq_top H
  intro i
  by_cases hi : m i = 0
  · have := hzero i hi
    exact Subsingleton.elim _ _
  · have : (H.map (Pi.evalMonoidHom (fun j ↦ GLSymplecticFin (m j) K) i)).Normal :=
      Subgroup.Normal.map inferInstance _ (Function.surjective_eval i)
    by_contra h
    exact hn i hi (le_center_of_normal_of_ne_top (hp i hi) _ h)

end TauCeti.GLSymplecticFin
