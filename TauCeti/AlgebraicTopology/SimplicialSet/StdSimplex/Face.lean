/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Faces of standard simplices under simplex operators

A simplex operator `f : ⦋n⦌ ⟶ ⦋m⦌` induces a map of standard simplices `Δ[n] ⟶ Δ[m]`. This map
carries the face spanned by a set of vertices onto the face spanned by the image of that set
(`SSet.stdSimplex.image_face`).
-/

public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet.stdSimplex

/-- A map of standard simplices carries the face spanned by `S` onto the face spanned by the
image of `S`. -/
@[simp]
lemma image_face {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (S : Finset (Fin (n + 1))) :
    (face.{u} S).image (stdSimplex.map f) = face (S.image f) := by
  classical
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ k
  have hf (y : Δ[n] _⦋k⦌) (i : Fin (k + 1)) :
      (stdSimplex.map f).app (op ⦋k⦌) y i = f (y i) := by
    rw [hom_app_apply, yonedaEquiv_map_apply]
    -- The coercion of `f` to a function is `f.toOrderHom` by definition.
    rfl
  simp only [Subcomplex.image_obj, Set.mem_image, mem_face_iff, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨y i, hy i, (hf y i).symm⟩
  · intro hx
    -- Lift the vertices of `x` along a section of `f` over the image of `S`, which is monotone.
    have hx' (i : Fin (k + 1)) : x i ∈ f '' ↑S := (hx i).imp fun _ h ↦ h
    let s := Function.invFunOn f ↑S
    have hfs : Set.RightInvOn s f (f '' ↑S) := (Set.surjOn_image f ↑S).rightInvOn_invFunOn
    have hs : Set.MapsTo s (f '' ↑S) ↑S := (Set.surjOn_image f ↑S).mapsTo_invFunOn
    have hsm : MonotoneOn s (f '' ↑S) :=
      Function.monotoneOn_of_rightInvOn_of_mapsTo (f.toOrderHom.monotone.monotoneOn _) hfs hs
    refine ⟨objMk ⟨fun i ↦ s (x i), fun i j hij ↦
        hsm (hx' i) (hx' j) ((objEquiv x).toOrderHom.monotone hij)⟩,
      fun i ↦ hs (hx' i), stdSimplex.ext _ _ fun i ↦ ?_⟩
    rw [hf, objMk_apply]
    exact hfs (hx' i)

end SSet.stdSimplex
