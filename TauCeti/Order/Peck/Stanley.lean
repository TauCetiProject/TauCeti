/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade.DisjointChains
public import TauCeti.Order.Peck.DisjointChains

/-!
# Stanley's criterion for Peck orders

Let all grades of a finite graded preorder be at most `R`. Over a nontrivial commutative
ring, a raising operator whose powers give bijections between opposite grade spans makes
the preorder Peck with rank bound `R`. Surjectivity gives disjoint chains ending at
every vertex of the upper grade. Injectivity gives a matching in the other direction,
so these chains exhaust the lower grade too and `TauCeti.isPeck_of_disjoint_chains` applies.

## References

* R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner property*,
  SIAM J. Algebraic Discrete Methods 1 (1980), 168–184, Lemma 1.1 for the strong Sperner argument.
-/

open TauCeti

/-- **Stanley's criterion.** Let a finite graded preorder have grades at most `R` and an
order-raising operator `U` over a nontrivial commutative ring. The preorder is Peck if
`U ^ (R - 2 * i)` maps the span of grade `i` bijectively onto the span of grade `R - i`
whenever `2 * i ≤ R`. -/
public theorem Module.End.IsOrderRaising.isPeck_of_bijOn
    {α K : Type*} [Preorder α] [DecidableEq α] [GradeOrder ℕ α] [Fintype α]
    [CommRing K] [Nontrivial K] {U : Module.End K (α → K)} {R : ℕ}
    (hU : U.IsOrderRaising) (hR : ∀ x : α, grade ℕ x ≤ R)
    (h : ∀ {i : ℕ}, 2 * i ≤ R →
      Set.BijOn (U ^ (R - 2 * i)) (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) i : Set (α → K))
        (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) (R - i))) : IsPeck α R := by
  refine isPeck_of_disjoint_chains hR ?_
  intro i n hn
  have hpow := h (i := i) (by omega)
  have he : R - 2 * i = n := by omega
  have hi : R - i = i + n := by omega
  rw [he, hi] at hpow
  obtain ⟨p, -, hg, hp⟩ := hU.exists_disjoint_chains_of_surjOn hpow.surjOn
  refine ⟨p, Finset.eq_of_subset_of_card_le ?_ ?_, hp⟩
  · simpa [Finset.subset_iff] using hg 0 (by omega)
  · obtain ⟨q, -, hq, -⟩ := hU.exists_disjoint_chains_of_injOn hpow.injOn
    have hsub : Finset.univ.map (q n) ⊆ ({x : α | grade ℕ x = i + n} : Finset α) := by
      simpa [Finset.subset_iff] using hq n le_rfl
    simpa [Fintype.card_subtype] using Finset.card_le_card hsub
