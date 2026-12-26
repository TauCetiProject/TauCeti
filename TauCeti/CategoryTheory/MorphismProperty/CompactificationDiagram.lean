/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.CompactificationGrid

/-!
# Compactifying a chain by an interval diagram

The diagram of a triangular compactification restricts to the original chain on the
diagonal. A comparison of compactifications fixes this chain. Its components are
in the vertical class, as are the column maps of each compactification.
-/

@[expose] public section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory

/-- The diagonal inclusion of a finite chain into the poset of its intervals. -/
def UpperTriangularGrid.diagonal (n : ℕ) :
    Fin (n + 1) ⥤ {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} :=
  (show Monotone (fun i : Fin (n + 1) ↦
    (⟨(i, i), le_rfl⟩ : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2})) from
    fun _ _ h ↦ ⟨h, h⟩).functor

namespace MorphismProperty.triangularCompactification

open CompactificationRow UpperTriangularGrid

variable {C : Type u} [Category.{v} C] (E₂ E₁ : MorphismProperty C)
  {n : ℕ} (F : ComposableArrows C n)

/-- The interval diagram of a triangular compactification, functorial in comparisons. -/
def diagram : triangularCompactification E₂ E₁ F ⥤
    {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ⥤ C :=
  (initial F).diagram E₂ E₁

variable (d : triangularCompactification E₂ E₁ F)

/-- Restriction to the diagonal recovers the given chain on the nose. -/
@[simp]
theorem diagonal_diagram : UpperTriangularGrid.diagonal n ⋙ (diagram E₂ E₁ F).obj d = F := by
  refine ComposableArrows.ext (fun i ↦ ?_) ?_
  · exact (initial F).diagram_obj_slot E₂ E₁ d 0 i (by omega)
  · intro i hi
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp
      ((initial F).diagram_map_diag E₂ E₁ d i hi)
    exact h

/-- On the diagonal a comparison of compactifications is the identity. -/
lemma diagram_map_diag {a b : triangularCompactification E₂ E₁ F} (f : a ⟶ b)
    (i : Fin (n + 1)) :
    Arrow.mk (((diagram E₂ E₁ F).map f).app ((UpperTriangularGrid.diagonal n).obj i)) =
      Arrow.mk (𝟙 (F.obj i)) :=
  (initial F).diagram_map_slot E₂ E₁ f 0 i (by omega)

end MorphismProperty.triangularCompactification

end CategoryTheory
