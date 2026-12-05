/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.GroupTheory.NormalSubgroup.Perfect
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Simple

/-!
# Normal subgroups of products of symplectic matrix groups

A finite tuple of symplectic spaces can have different ranks in different factors.
For perfect symplectic groups in positive rank, the simple central quotient detects a
surjective normal projection. A rank-zero factor contributes the trivial group.
-/

public section

namespace TauCeti.GLSymplecticFin

/-- A normal subgroup of a finite product of perfect symplectic groups is the whole product
if its projection to each positive-rank factor contains a noncentral matrix. -/
theorem eq_top_of_forall_not_map_eval_le_center
    {K : Type*} [Field K] {ι : Type*} [Finite ι] {m : ι → ℕ}
    (hp : ∀ i, commutator (GLSymplecticFin (m i) K) = ⊤)
    (H : Subgroup (∀ i, GLSymplecticFin (m i) K)) [H.Normal]
    (hn : ∀ i, m i ≠ 0 →
      ¬ H.map (Pi.evalMonoidHom _ i) ≤ Subgroup.center (GLSymplecticFin (m i) K)) :
    H = ⊤ := by
  let : ∀ i, Group.IsPerfect (GLSymplecticFin (m i) K) := fun i ↦ ⟨hp i⟩
  apply Subgroup.Normal.eq_top_of_map_eval_eq_top H
  intro i
  by_cases hi : m i = 0
  · have : Subsingleton (GLSymplecticFin (m i) K) := by
      rw [hi]
      have : Subsingleton (Matrix.GeneralLinearGroup (Fin 0) K) := Units.val_injective.subsingleton
      exact Subtype.val_injective.subsingleton (α := GLSymplecticFin 0 K)
    exact Subsingleton.elim _ _
  · have : NeZero (m i) := ⟨hi⟩
    have := isSimpleGroup_quotient_center (hp i)
    have : (H.map (Pi.evalMonoidHom (fun j ↦ GLSymplecticFin (m j) K) i)).Normal :=
      Subgroup.Normal.map inferInstance _ (Function.surjective_eval i)
    exact Subgroup.Normal.eq_top_of_not_le_center _ (hn i hi)

end TauCeti.GLSymplecticFin
