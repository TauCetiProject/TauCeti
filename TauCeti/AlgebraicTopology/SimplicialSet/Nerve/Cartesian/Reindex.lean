/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian

/-!
# Reindexing cartesian grids of monomorphisms

For a grid with monomorphisms along each row, one can reindex the columns differently
in different rows. The condition on the column indices is that in every rectangle the
top left index is the minimum of the top right and bottom left indices. In that case the
reindexed rectangle is obtained by pasting an original rectangle with a pullback square
inside the lower row.
-/

public section

open CategoryTheory

universe u v w w' w''

namespace TauCeti

variable {I : Type w} {J : Type w'} {K : Type w''} [Preorder I] [Preorder J] [LinearOrder K]
  {C : Type u} [Category.{v} C] {E : MorphismProperty C} {F : I × K ⥤ C}

/-- Reindex the columns of a grid by maps depending on the row. The minimum condition
already implies monotonicity in both arguments. -/
@[expose]
def cartesianGridReindex (k : I → J → K)
    (hmin : ∀ ⦃i i' : I⦄ ⦃j j' : J⦄, i ≤ i' → j ≤ j' → k i j = min (k i j') (k i' j)) :
    I × J ⥤ I × K where
  obj p := (p.1, k p.1 p.2)
  map {p q} f := (f.1, homOfLE ((le_min_iff.mp (hmin f.1.le f.2.le).le).2.trans
    (le_min_iff.mp (hmin (le_refl q.1) f.2.le).le).1))

namespace IsCartesianGrid

/-- The minimum of two indices in a row of monomorphisms exhibits the pullback of
their maps to any common upper index. -/
private lemma isPullback_row_of_min (i : I) {a b c d : K} (h : a = min b c)
    (hbd : b ≤ d) (hcd : c ≤ d)
    (hb : Mono (F.map ((𝟙 i, homOfLE hbd) : ((i, b) : I × K) ⟶ (i, d))))
    (hc : Mono (F.map ((𝟙 i, homOfLE hcd) : ((i, c) : I × K) ⟶ (i, d)))) :
    IsPullback (F.map ((𝟙 i, homOfLE (le_min_iff.mp h.le).1) : ((i, a) : I × K) ⟶ (i, b)))
      (F.map ((𝟙 i, homOfLE (le_min_iff.mp h.le).2) : ((i, a) : I × K) ⟶ (i, c)))
      (F.map ((𝟙 i, homOfLE hbd) : ((i, b) : I × K) ⟶ (i, d)))
      (F.map ((𝟙 i, homOfLE hcd) : ((i, c) : I × K) ⟶ (i, d))) := by
  obtain rfl | rfl : a = b ∨ a = c := h ▸ min_choice b c
  · refine IsPullback.of_horiz_isIso_mono (fst := F.map (𝟙 (i, _))) ⟨?_⟩
    rw [← F.map_comp, ← F.map_comp]
    rfl
  · refine IsPullback.of_vert_isIso_mono (snd := F.map (𝟙 (i, _))) ⟨?_⟩
    rw [← F.map_comp, ← F.map_comp]
    rfl

/-- Reindexing a cartesian grid along row-dependent column maps preserves the pullback
condition when the rows are monomorphisms and the column indices satisfy the minimum
condition. The new vertical arrows need not be vertical arrows of the original grid. -/
theorem reindex_of_min (hF : IsCartesianGrid ⊤ E F)
    (hE : E ≤ MorphismProperty.monomorphisms C) (k : I → J → K)
    (hmin : ∀ ⦃i i' : I⦄ ⦃j j' : J⦄, i ≤ i' → j ≤ j' → k i j = min (k i j') (k i' j)) :
    IsCartesianGrid ⊤ E (cartesianGridReindex k hmin ⋙ F) where
  fst_mem _ _ _ _ := trivial
  snd_mem i _ _ hj := hF.snd_mem i (le_min_iff.mp (hmin (le_refl i) hj).le).1
  isPullback i i' j j' hi hj := by
    have hab := (le_min_iff.mp (hmin hi hj).le).1
    have hbd := (le_min_iff.mp (hmin hi (le_refl j')).le).2
    have hcd := (le_min_iff.mp (hmin (le_refl i') hj).le).1
    have h := (hF.isPullback hi hab).paste_vert
      (isPullback_row_of_min (F := F) i' (hmin hi hj) hbd hcd
        (hE _ (hF.snd_mem i' hbd)) (hE _ (hF.snd_mem i' hcd)))
    rw [← F.map_comp, ← F.map_comp] at h
    exact h

end IsCartesianGrid

end TauCeti
