/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Faces of standard simplices under simplex operators

A simplex operator `f : ⦋n⦌ ⟶ ⦋m⦌` induces a map of standard simplices `Δ[n] ⟶ Δ[m]`. This map
carries the face spanned by a set of vertices onto the face spanned by the image of that set
(`SSet.stdSimplex.face_image_map`), and it is a monomorphism when `f` is one
(`SSet.stdSimplex.preservesMonomorphisms`).
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.stdSimplex

/-- The standard simplex functor `SimplexCategory ⥤ SSet` preserves monomorphisms: injective
simplex operators induce monomorphisms of standard simplices. -/
instance preservesMonomorphisms : stdSimplex.{u}.PreservesMonomorphisms :=
  inferInstanceAs uliftYoneda.{u}.PreservesMonomorphisms

/-- A map of standard simplices carries the face spanned by `S` onto the face spanned by the
image of `S`. -/
@[simp]
lemma face_image_map {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (S : Finset (Fin (n + 1))) :
    (face.{u} S).image (stdSimplex.map f) = face (S.image f) := by
  classical
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ k
  simp only [Subcomplex.image_obj, Set.mem_image, mem_face_iff, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨y i, hy i, rfl⟩
  · intro hx
    -- Lift each vertex of `x` to the least vertex of `S` above it; this lift is monotone.
    have hne (i : Fin (k + 1)) : (S.filter (fun a ↦ f a = x i)).Nonempty := by
      obtain ⟨a, ha, h⟩ := hx i
      exact ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩
    let y (i : Fin (k + 1)) : Fin (n + 1) := (S.filter (fun a ↦ f a = x i)).min' (hne i)
    have hy (i : Fin (k + 1)) : y i ∈ S ∧ f (y i) = x i :=
      Finset.mem_filter.1 (Finset.min'_mem _ _)
    refine ⟨objMk ⟨y, fun i j hij ↦ ?_⟩, fun i ↦ (hy i).1, ?_⟩
    · by_contra h
      have hle : x j ≤ x i := by
        rw [← (hy i).2, ← (hy j).2]
        exact f.toOrderHom.monotone (not_le.1 h).le
      have heq : x i = x j := le_antisymm ((objEquiv x).toOrderHom.monotone hij) hle
      exact h (le_of_eq (by simp only [y, heq]))
    · apply stdSimplex.ext
      intro i
      exact (hy i).2

end SSet.stdSimplex
