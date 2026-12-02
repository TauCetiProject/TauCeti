/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Finset.NAry

/-!
# Counting scalar translates of general linear group tuples

A componentwise scalar translate of a tuple of invertible matrices is determined by
that tuple and one scalar per component. This bounds the number of translates without
requiring the scalar tuples to give distinct translates.

This estimate corresponds to `New.Filling.card_inScalarCoset_le` in
`grh/src/New/Spanning/Unfolding/MomentBounds.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open Matrix

namespace TauCeti

/-- If each element of `s` is a componentwise scalar translate of an element of `t`, the
cardinality of `s` is bounded by the number of scalar tuples times `t.card`. -/
theorem card_le_prod_card_mul_card_of_forall_exists_scalar_smul
    {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {R : ι → Type*} [∀ i, Semiring (R i)] [∀ i, Fintype (R i)]
    {s t : Finset (∀ i, GL n (R i))}
    (h : ∀ g ∈ s, ∃ u : ∀ i, R i, ∃ a ∈ t,
      ∀ i, (↑(g i) : Matrix n n (R i)) = u i • (↑(a i) : Matrix n n (R i))) :
    s.card ≤ (∏ i, Fintype.card (R i)) * t.card := by
  classical
  let e : (∀ i, GL n (R i)) ↪ (∀ i, Matrix n n (R i)) :=
    ⟨fun g i ↦ g i, fun _ _ heq ↦ funext fun i ↦ Units.ext (congrFun heq i)⟩
  let f (u : ∀ i, R i) (a : ∀ i, GL n (R i)) (i : ι) :=
    u i • (↑(a i) : Matrix n n (R i))
  have hs : s.map e ⊆ Finset.image₂ f Finset.univ t := by
    intro X hX
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hX
    obtain ⟨u, a, ha, heq⟩ := h g hg
    exact Finset.mem_image₂.mpr ⟨u, Finset.mem_univ _, a, ha, (funext heq).symm⟩
  rw [← Finset.card_map e]
  exact (Finset.card_le_card hs).trans (by simpa using Finset.card_image₂_le f Finset.univ t)

end TauCeti
