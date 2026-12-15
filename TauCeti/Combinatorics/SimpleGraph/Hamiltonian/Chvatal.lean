/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Closure

/-!
# Chvátal's and Pósa's degree conditions

Chvátal's condition guarantees a Hamilton cycle in graphs on at least three vertices.
It is expressed by counting low and high values, so no sorting of the vertices is needed.
The condition is preserved when degrees increase and does not depend on the labelling of the
vertices. A degree-closed graph on at least three vertices satisfying it must be complete;
applying this to the Bondy–Chvátal closure proves Chvátal's theorem. Pósa's low-degree bounds
imply Chvátal's condition, with a separate bound at the index `i` satisfying `2 * i + 1 = n` when
the order `n` is odd.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Theorem 4.5, pp. 57–58.
* R. Diestel, *Graph Theory*, sixth edition, Theorem 10.2.1 and Chapter 10, Exercise 9.
* V. Chvátal, *On Hamilton's ideals*, Journal of Combinatorial Theory, Series B 12 (1972),
  163–168.
* L. Pósa, *A theorem concerning Hamilton lines*, Magyar Tud. Akad. Mat. Kutató Int. Közl.
  7 (1962), 225–226.
-/

public section

namespace TauCeti

variable {V : Type*} [Fintype V]

/-- Chvátal's condition on a degree function on `n` vertices: whenever at least `i` values
are at most `i`, at least `i + 1` values are at least `n - i`, for `1 ≤ i` and `2 * i < n`.
For a nondecreasing listing this is `dᵢ ≤ i → n ≤ dₙ₋ᵢ + i`. -/
def ChvatalCondition (d : V → ℕ) : Prop :=
  ∀ i, 1 ≤ i → 2 * i < Fintype.card V →
    i ≤ (Finset.univ.filter fun v => d v ≤ i).card →
      i + 1 ≤ (Finset.univ.filter fun v => Fintype.card V ≤ d v + i).card

/-- The counting characterization of Chvátal's condition. -/
theorem chvatalCondition_iff {d : V → ℕ} : ChvatalCondition d ↔
    ∀ i, 1 ≤ i → 2 * i < Fintype.card V →
      i ≤ (Finset.univ.filter fun v => d v ≤ i).card →
        i + 1 ≤ (Finset.univ.filter fun v => Fintype.card V ≤ d v + i).card := Iff.rfl

/-- Failure of Chvátal's condition is witnessed by a positive index below half the order,
with at least `i` low values and at most `i` high values. -/
theorem not_chvatalCondition_iff {d : V → ℕ} : ¬ ChvatalCondition d ↔
    ∃ i, 1 ≤ i ∧ 2 * i < Fintype.card V ∧
      i ≤ (Finset.univ.filter fun v => d v ≤ i).card ∧
        (Finset.univ.filter fun v => Fintype.card V ≤ d v + i).card ≤ i := by
  classical
  simp only [chvatalCondition_iff, not_forall, exists_prop, Nat.not_le, Nat.lt_add_one_iff]

/-- Increasing every value preserves Chvátal's condition. -/
theorem ChvatalCondition.mono {d e : V → ℕ} (hd : ChvatalCondition d) (hde : d ≤ e) :
    ChvatalCondition e := by
  intro i hi hni hlo
  have hl : (Finset.univ.filter fun v => e v ≤ i) ⊆
      (Finset.univ.filter fun v => d v ≤ i) :=
    Finset.monotone_filter_right _ (fun v _ hv => (hde v).trans hv)
  have hh : (Finset.univ.filter fun v => Fintype.card V ≤ d v + i) ⊆
      (Finset.univ.filter fun v => Fintype.card V ≤ e v + i) :=
    Finset.monotone_filter_right _ (fun v _ hv => hv.trans (Nat.add_le_add_right (hde v) i))
  exact (hd i hi hni (hlo.trans (Finset.card_le_card hl))).trans (Finset.card_le_card hh)

/-- Chvátal's condition does not depend on the labelling of the vertices. -/
theorem chvatalCondition_comp_equiv {W : Type*} [Fintype W] (e : V ≃ W) {d : W → ℕ} :
    ChvatalCondition (d ∘ e) ↔ ChvatalCondition d := by
  have h₁ (i : ℕ) : (Finset.univ.filter fun v => d (e v) ≤ i).card =
      (Finset.univ.filter fun w => d w ≤ i).card := Finset.card_equiv e (by simp)
  have h₂ (i : ℕ) : (Finset.univ.filter fun v => Fintype.card W ≤ d (e v) + i).card =
      (Finset.univ.filter fun w => Fintype.card W ≤ d w + i).card :=
    Finset.card_equiv e (by simp)
  simp only [chvatalCondition_iff, Function.comp_apply, Fintype.card_congr e, h₁, h₂]

/-- Pósa's low-value bounds imply Chvátal's condition on `n` values: for `1 ≤ i`, fewer than
`i` values may be at most `i` when `2 * i + 1 < n`, and at most `i` when `2 * i + 1 = n`. -/
theorem chvatalCondition_of_posa {d : V → ℕ}
    (hsmall : ∀ i, 1 ≤ i → 2 * i + 1 < Fintype.card V →
      (Finset.univ.filter fun v => d v ≤ i).card < i)
    (hmiddle : ∀ i, 1 ≤ i → Fintype.card V = 2 * i + 1 →
      (Finset.univ.filter fun v => d v ≤ i).card ≤ i) : ChvatalCondition d := by
  intro i hi hni hlo
  by_cases hlt : 2 * i + 1 < Fintype.card V
  · have := hsmall i hi hlt
    omega
  · have hn : Fintype.card V = 2 * i + 1 := by omega
    have hm := hmiddle i hi hn
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v => d v ≤ i)
    have heq : (Finset.univ.filter fun v => ¬d v ≤ i) =
        (Finset.univ.filter fun v => Fintype.card V ≤ d v + i) :=
      Finset.filter_congr (fun v _ => by omega)
    rw [heq, Finset.card_univ] at hsum
    omega

end TauCeti

namespace SimpleGraph

open TauCeti

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a degree-closed graph, for a nonadjacent pair of maximum degree sum, the nonneighbors
of one vertex supply the corresponding low-degree count in Chvátal's condition. -/
private theorem card_low_degree_ge_of_max_nonadj {u v : V} (huv : u ≠ v)
    (hna : ¬G.Adj u v) (hclosed : IsDegreeClosed G)
    (hmax : ∀ x y, x ≠ y → ¬G.Adj x y → G.degree x + G.degree y ≤ G.degree u + G.degree v) :
    G.degree u ≤ (Finset.univ.filter fun x => G.degree x ≤ G.degree u).card := by
  classical
  have hsub : Gᶜ.neighborFinset v ⊆
      (Finset.univ.filter fun x => G.degree x ≤ G.degree u) := by
    intro x hx
    have hx' : x ≠ v ∧ ¬G.Adj x v := by
      simpa only [mem_neighborFinset, compl_adj, ne_comm, adj_comm] using hx
    have h := hmax x v hx'.1 hx'.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard := Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree, degree_compl] at hcard
  have := (isDegreeClosed_iff.1 hclosed) u v huv hna
  omega

/-- For vertices whose degree sum is maximal among nonadjacent pairs and strictly below the
order, every vertex of degree at least the order minus the smaller degree is adjacent to
the vertex of smaller degree. -/
private theorem card_high_degree_le_of_max_nonadj {u v : V}
    (hlt : G.degree u + G.degree v < Fintype.card V) (hduv : G.degree u ≤ G.degree v)
    (hmax : ∀ x y, x ≠ y → ¬G.Adj x y → G.degree x + G.degree y ≤ G.degree u + G.degree v) :
    (Finset.univ.filter fun x => Fintype.card V ≤ G.degree x + G.degree u).card ≤ G.degree u := by
  classical
  rw [← card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro x hx
  have hx' : Fintype.card V ≤ G.degree x + G.degree u := (Finset.mem_filter.1 hx).2
  rw [mem_neighborFinset]
  by_contra hna
  have hxu : x ≠ u := by rintro rfl; omega
  have := hmax x u hxu (fun h => hna h.symm)
  omega

/-- A degree-closed graph on at least three vertices satisfying Chvátal's condition is complete. -/
theorem IsDegreeClosed.eq_top_of_chvatalCondition (hclosed : IsDegreeClosed G)
    (hn : 3 ≤ Fintype.card V) (hcond : ChvatalCondition (fun v => G.degree v)) : G = ⊤ := by
  classical
  by_contra htop
  obtain ⟨a, b, hab, hnab⟩ := ne_top_iff_exists_not_adj.mp htop
  let S := (Finset.univ : Finset (V × V)).filter fun p => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := S.exists_max_image
    (fun p => G.degree p.1 + G.degree p.2) ⟨(a, b), by simp [S, hab, hnab]⟩
  have hpair : u ≠ v ∧ ¬G.Adj u v := by simpa [S] using huv
  have hm : ∀ x y, x ≠ y → ¬G.Adj x y →
      G.degree x + G.degree y ≤ G.degree u + G.degree v := by
    intro x y hxy hna
    exact hmax (x, y) (by simp [S, hxy, hna])
  wlog hduv : G.degree u ≤ G.degree v generalizing u v
  · exact this v u (by simpa [S, ne_comm, adj_comm] using huv)
      (by simpa [add_comm] using hmax) ⟨hpair.1.symm, fun h => hpair.2 h.symm⟩
      (by simpa [add_comm] using hm) (by omega)
  have hlt := (isDegreeClosed_iff.1 hclosed) u v hpair.1 hpair.2
  by_cases hzero : G.degree u = 0
  · have hlo : 1 ≤ (Finset.univ.filter fun x => G.degree x ≤ 1).card := by
      exact Finset.one_le_card.2 ⟨u, by simp [hzero]⟩
    have hhi := hcond 1 (by omega) (by omega) hlo
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hcount : (Finset.univ.filter fun x => Fintype.card V ≤ G.degree x + 1).card = 0 := by
      apply Finset.card_filter_eq_zero_iff.mpr
      intro x _
      have hdeg := (G.degree_lt_card_sub_one x).2
        (((G.degree_eq_zero u).1 hzero).not_isUniversal x)
      omega
    dsimp only at hhi
    omega
  · have hlo := card_low_degree_ge_of_max_nonadj hpair.1 hpair.2 hclosed hm
    have hhi := hcond (G.degree u) (by omega) (by omega) hlo
    have hbound := card_high_degree_le_of_max_nonadj hlt hduv hm
    dsimp only at hhi
    omega

/-- **Chvátal's theorem.** A graph on at least three vertices whose degrees satisfy
Chvátal's condition has a Hamilton cycle. -/
theorem isHamiltonian_of_chvatalCondition {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (hn : 3 ≤ Fintype.card V) (hcond : ChvatalCondition (fun v => G.degree v)) :
    G.IsHamiltonian := by
  classical
  apply isHamiltonian_of_degreeClosure_eq_top hn
  apply (isDegreeClosed_degreeClosure G).eq_top_of_chvatalCondition hn
  exact hcond.mono fun _ => degree_le_of_le (le_degreeClosure G)

/-- **Pósa's theorem.** A graph on `n ≥ 3` vertices is Hamiltonian if fewer than `i` vertices
have degree at most `i` whenever `1 ≤ i` and `2 * i + 1 < n`, and at most `i` have degree at
most `i` when `n = 2 * i + 1`. This is a counting formulation of Pósa's criterion from
*A theorem concerning Hamilton lines* (1962). The English theorem there bounds the number
of vertices of degree exactly `(n - 1) / 2` at odd order; the hypothesis here bounds the
number of vertices of degree at most that value. -/
theorem isHamiltonian_of_posa {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V)
    (hsmall : ∀ i, 1 ≤ i → 2 * i + 1 < Fintype.card V →
      (Finset.univ.filter fun v => G.degree v ≤ i).card < i)
    (hmiddle : ∀ i, 1 ≤ i → Fintype.card V = 2 * i + 1 →
      (Finset.univ.filter fun v => G.degree v ≤ i).card ≤ i) : G.IsHamiltonian :=
  isHamiltonian_of_chvatalCondition hn (chvatalCondition_of_posa hsmall hmiddle)

end SimpleGraph
