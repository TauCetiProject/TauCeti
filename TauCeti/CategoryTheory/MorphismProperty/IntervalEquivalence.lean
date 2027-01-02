/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.IntervalCompactification
import TauCeti.CategoryTheory.MorphismProperty.CompactificationLifting
import TauCeti.CategoryTheory.MorphismProperty.CompactificationRealization
import TauCeti.CategoryTheory.MorphismProperty.IntervalExt

/-!
# Equivalence between successive factorizations and interval compactifications

The functor from successive factorizations to interval diagrams is surjective on
objects. Its maps are bijections on morphisms because a comparison lifts uniquely
once it is given on the diagonal. Hence cofilteredness of the recursive construction
gives cofilteredness for the category of interval diagrams.
-/

open CategoryTheory.UpperTriangularGrid CategoryTheory.Limits

universe u v

namespace CategoryTheory.MorphismProperty.IntervalCompactification

open CompactificationRow

variable {C : Type u} [Category.{v} C] {E₂ E₁ : MorphismProperty C}
  {n : ℕ} {F : ComposableArrows C n}

private def grid (A : IntervalCompactification E₂ E₁ F) : GapGrid E₂ E₁ n where
  obj k i h := A.diagram.obj (slot k i h)
  horiz k i h := A.diagram.map (acrossStep k i h)
  vert k i h := A.diagram.map (downStep k i h)
  comm k i h := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact A.diagram.congr_map (Subsingleton.elim _ _)
  horiz_mem k i h := A.horiz _ rfl
  vert_mem k i h := A.vert (downStep k i h) (by
    apply Fin.ext
    change i + (k + 1) = i + 1 + k
    omega)

private lemma grid_diag (A : IntervalCompactification E₂ E₁ F) (i : Fin n) :
    Arrow.mk (F.map (homOfLE i.castSucc_le_succ)) =
      Arrow.mk (A.grid.horiz 0 i i.isLt ≫ A.grid.vert 0 i i.isLt) := by
  refine (congrArg (fun H : ComposableArrows C n ↦
    Arrow.mk (H.map (homOfLE i.castSucc_le_succ))) A.diag.symm).trans ?_
  exact congrArg Arrow.mk (A.diagram.map_comp (acrossStep 0 i i.isLt) (downStep 0 i i.isLt))

/-- Each interval diagram is obtained by successive factorizations of the adjacent maps. -/
public theorem exists_triangle (A : IntervalCompactification E₂ E₁ F) :
    ∃ d, (triangularCompactification.diagram E₂ E₁ F).obj d = A.diagram := by
  let R := initial F
  obtain ⟨d, _, he, hh, hv⟩ := R.exists_realization A.grid (Discrete.mk PUnit.unit)
    (fun i ↦ (A.obj_diag i).symm) A.grid_diag
  refine ⟨d, interval_ext ?_ ?_ ?_⟩
  · exact fun k i h ↦ (R.diagram_obj_slot E₂ E₁ d k i h).trans (he k i h)
  · exact fun k i h ↦ (R.diagram_map_acrossStep E₂ E₁ d k i h).trans (hh k i h)
  · exact fun k i h ↦ (R.diagram_map_downStep E₂ E₁ d k i h).trans (hv k i h)

section

variable (E₂ E₁ F) [E₂.ContainsIdentities] [E₁.ContainsIdentities]
  [E₂.IsStableUnderComposition] [E₁.IsStableUnderComposition]

/-- Realization is surjective on objects, even before passing to isomorphism classes. -/
public theorem surjective_ofTriangle : Function.Surjective (ofTriangle E₂ E₁ F).obj := by
  intro A
  obtain ⟨d, hd⟩ := A.exists_triangle
  exact ⟨d, IntervalCompactification.ext hd⟩

public theorem bijective_ofTriangle_map (A B : triangularCompactification E₂ E₁ F) :
    Function.Bijective ((ofTriangle E₂ E₁ F).map (X := A) (Y := B)) := by
  refine (Function.bijective_iff_existsUnique _).mpr ?_
  intro η
  let R := initial F
  let s : (R.projection E₂ E₁).obj A ⟶ (R.projection E₂ E₁).obj B :=
    Discrete.eqToHom (Subsingleton.elim _ _)
  obtain ⟨f, ⟨_, hf⟩, hu⟩ := R.existsUnique_lift E₂ E₁ (A := A) (B := B) s
    ((forget E₂ E₁ F).map η) (forget_map_diag E₂ E₁ F η)
  refine ⟨f, (forget E₂ E₁ F).map_injective hf, fun g hg ↦ hu g ⟨Discrete.hom_eq, ?_⟩⟩
  exact (forget E₂ E₁ F).congr_map hg

/-- The recursive description presents precisely the category of interval diagrams. -/
public instance : (ofTriangle E₂ E₁ F).IsEquivalence where
  faithful := ⟨fun {_ _} ↦ (bijective_ofTriangle_map E₂ E₁ F _ _).injective⟩
  full := ⟨fun {_ _} ↦ (bijective_ofTriangle_map E₂ E₁ F _ _).surjective⟩
  essSurj := ⟨fun A ↦ by
    obtain ⟨d, hd⟩ := surjective_ofTriangle E₂ E₁ F A
    exact ⟨d, ⟨eqToIso hd⟩⟩⟩

end

variable [HasPullbacks C] [E₁.IsStableUnderBaseChange]
  (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
  (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)

include h₁ hfac in
/-- The category of all interval diagrams compactifying a chain is cofiltered.
The horizontal class only needs identities and closure under composition. -/
public theorem isCofiltered [E₂.ContainsIdentities] [E₂.IsStableUnderComposition]
    (F : ComposableArrows C n) : IsCofiltered (IntervalCompactification E₂ E₁ F) := by
  have : E₁.ContainsIdentities := by
    constructor
    intro X
    obtain ⟨Z, q, p, _, hp, _⟩ := hfac (𝟙 X)
    have hid : E₁ (𝟙 Z) := (h₁ _ _ hp).mp (by simpa using hp)
    exact E₁.of_isPullback (IsPullback.id_vert q) hid
  have : E₁.IsStableUnderComposition := ⟨fun f g hf hg ↦ (h₁ f g hg).mpr hf⟩
  have := isCofiltered_triangularCompactification h₁ hfac F
  exact IsCofiltered.of_equivalence (ofTriangle E₂ E₁ F).asEquivalence

end CategoryTheory.MorphismProperty.IntervalCompactification
