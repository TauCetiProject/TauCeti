/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.InformationTheory.Hamming
import TauCeti.InformationTheory.Hamming
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Defs

/-!
# Hamming graphs and the hypercube

The Hamming graph `H(d, |Q|)` has as vertices the words `Fin d → Q` of length `d` over an
alphabet `Q`, two words being adjacent when they differ in exactly one coordinate. The hypercube
`Q_d` is `H(d, 2)`, on the words over `Bool`.

## Main definitions

* `SimpleGraph.hammingGraph d Q`: the Hamming graph `H(d, |Q|)`.
* `SimpleGraph.hypercube d`: the hypercube `Q_d = H(d, 2)`.
* `SimpleGraph.hammingGraphSuccIso d Q`: the isomorphism `H(d + 1, q) ≃g H(d, q) □ K_q` splitting
  off the first coordinate.

## Main results

* `SimpleGraph.hammingGraph_isRegularOfDegree`: `H(d, q)` is regular of degree `d (q - 1)`.
* `SimpleGraph.hammingGraph_connected`: `H(d, q)` is connected for a nonempty alphabet.
* `SimpleGraph.hammingGraph_dist`: the graph distance of `H(d, q)` is the Hamming distance.
* `SimpleGraph.hammingGraph_diam`: `H(d, q)` has diameter `d` for `q ≥ 2`.
* `SimpleGraph.card_hammingGraph_adj_hammingDist_eq_add_one`,
  `SimpleGraph.ncard_hammingGraph_adj_hammingDist_eq_sub_one`: for words `x`, `y` at Hamming
  distance `i`, `y` has `(d - i)(q - 1)` neighbours at distance `i + 1` from `x` and `i` neighbours
  at distance `i - 1`.
* `SimpleGraph.nonempty_iso_hammingGraph_succ`: `H(d + 1, q) ≅ H(d, q) □ K_q`.
* `SimpleGraph.hypercube_isBipartite`: the hypercube is bipartite.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Springer (2012), §12.4.1, p. 178.

The definitions, statements and proofs are adapted from lean-ASGT,
<https://github.com/bjbraams/lean-ASGT>, files `ASGT/GraphSpectra/Basic.lean` (`hammingGraph`,
`hypercube`) and `ASGT/GraphSpectra/Families.lean` (`hammingGraph_isRegularOfDegree`,
`hammingGraphSuccIso`, `hammingGraph_connected`, `hammingGraph_dist`, `hypercube_isBipartite`);
`hammingGraph_diam` is adapted from B. Braams, `lean-ASGT`, file
`ASGT/AssociationSchemesAndDistanceRegularGraphs/DistanceRegular.lean` (`diam_hammingGraph`).
-/

public section

open Finset

namespace SimpleGraph

/-- The **Hamming graph** `H(d, |Q|)`: the words of length `d` over `Q`, adjacent when they differ
in exactly one coordinate. -/
def hammingGraph (d : ℕ) (Q : Type*) [DecidableEq Q] : SimpleGraph (Fin d → Q) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h ↦ by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

/-- The `d`-dimensional **hypercube** `Q_d = H(d, 2)`, on the words of length `d` over `Bool`. -/
abbrev hypercube (d : ℕ) : SimpleGraph (Fin d → Bool) := hammingGraph d Bool

variable {d : ℕ} {Q : Type*} [DecidableEq Q]

/-- Two words are adjacent in the Hamming graph when their Hamming distance is `1`. -/
@[simp]
theorem hammingGraph_adj {x y : Fin d → Q} : (hammingGraph d Q).Adj x y ↔ hammingDist x y = 1 :=
  Iff.rfl

instance : DecidableRel (hammingGraph d Q).Adj :=
  fun _ _ ↦ decidable_of_iff _ hammingGraph_adj.symm

/-- The isomorphism `H(d + 1, q) ≃g H(d, q) □ K_q` that splits off the first coordinate. -/
def hammingGraphSuccIso (d : ℕ) (Q : Type*) [DecidableEq Q] :
    hammingGraph (d + 1) Q ≃g hammingGraph d Q □ (⊤ : SimpleGraph Q) where
  toEquiv := (Fin.consEquiv fun _ ↦ Q).symm.trans (Equiv.prodComm _ _)
  map_rel_iff' {x y} := by
    -- `Fin.consEquiv` splits a word into its first letter and its tail.
    have hz (z : Fin (d + 1) → Q) :
        ((Fin.consEquiv fun _ ↦ Q).symm z).swap = (Fin.tail z, z 0) := rfl
    simp only [Equiv.trans_apply, Equiv.prodComm_apply, hz, boxProd_adj, hammingGraph_adj,
      top_adj, TauCeti.hammingDist_eq_hammingDist_tail_add]
    by_cases h : x 0 = y 0 <;> simp [h]

/-- The isomorphism `H(d + 1, q) ≃g H(d, q) □ K_q` sends a word to its tail and its first
letter. -/
@[simp]
theorem hammingGraphSuccIso_apply (d : ℕ) (Q : Type*) [DecidableEq Q] (x : Fin (d + 1) → Q) :
    hammingGraphSuccIso d Q x = (Fin.tail x, x 0) := (rfl)

/-- The inverse successor isomorphism prepends the second component to the first component. -/
@[simp]
theorem hammingGraphSuccIso_symm_apply (d : ℕ) (Q : Type*) [DecidableEq Q]
    (p : (Fin d → Q) × Q) :
    (hammingGraphSuccIso d Q).symm p = Fin.cons p.2 p.1 := (rfl)

/-- **`H(d + 1, q) ≅ H(d, q) □ K_q`.** -/
theorem nonempty_iso_hammingGraph_succ (d : ℕ) (Q : Type*) [DecidableEq Q] :
    Nonempty (hammingGraph (d + 1) Q ≃g hammingGraph d Q □ (⊤ : SimpleGraph Q)) :=
  ⟨hammingGraphSuccIso d Q⟩

/-- Genuine changes of a coordinate of `y` are in bijection with its Hamming-graph neighbours. -/
noncomputable def hammingGraphNeighborEquiv (y : Fin d → Q) :
    (Σ j : Fin d, {c : Q // c ≠ y j}) ≃ (hammingGraph d Q).neighborSet y :=
  Equiv.ofBijective
    (fun p ↦ ⟨Function.update y p.1 p.2,
      TauCeti.hammingDist_update_eq_one y p.1 p.2.property.symm⟩) (by
    constructor
    · rintro ⟨j, c, hc⟩ ⟨k, e, he⟩ h
      rcases Function.update_eq_update_iff.1 (congrArg Subtype.val h) with ⟨rfl, rfl⟩ | h
      · rfl
      · exact (hc h.1).elim
    · rintro ⟨z, hz⟩
      obtain ⟨j, hj, hzj⟩ := TauCeti.hammingDist_eq_one_iff.1 hz
      exact ⟨⟨j, z j, hj.symm⟩, Subtype.ext hzj.symm⟩)

/-- The neighbour associated to a genuine coordinate change is the updated word. -/
@[simp]
theorem hammingGraphNeighborEquiv_apply (y : Fin d → Q)
    (p : Σ j : Fin d, {c : Q // c ≠ y j}) :
    (hammingGraphNeighborEquiv y p : Fin d → Q) = Function.update y p.1 p.2 := (rfl)

/-- **`H(d, q)` is connected** for a nonempty alphabet. -/
theorem hammingGraph_connected (d : ℕ) (Q : Type*) [Nonempty Q] [DecidableEq Q] :
    (hammingGraph d Q).Connected := by
  induction d with
  | zero => exact ⟨fun x y ↦ by rw [Subsingleton.elim x y]⟩
  | succ d ih => exact (hammingGraphSuccIso d Q).connected_iff.2 (ih.boxProd connected_top)

/-- The extended graph distance of `H(d, q)` is the Hamming distance. -/
theorem hammingGraph_edist (x y : Fin d → Q) :
    (hammingGraph d Q).edist x y = hammingDist x y := by
  induction d with
  | zero => simp [Subsingleton.elim x y]
  | succ d ih =>
    rw [← (hammingGraphSuccIso d Q).edist_eq x y, hammingGraphSuccIso_apply,
      hammingGraphSuccIso_apply, edist_boxProd, ih, edist_top,
      TauCeti.hammingDist_eq_hammingDist_tail_add]
    by_cases h : x 0 = y 0 <;> simp [h]

/-- **The graph distance of `H(d, q)` is the Hamming distance.** -/
theorem hammingGraph_dist (x y : Fin d → Q) :
    (hammingGraph d Q).dist x y = hammingDist x y := by
  rw [SimpleGraph.dist, hammingGraph_edist, ENat.toNat_natCast]

/-- **`H(d, q)` has diameter `d`** for an alphabet with at least two letters: two words that
differ everywhere are at distance `d`. -/
@[simp]
theorem hammingGraph_diam [Nontrivial Q] : (hammingGraph d Q).diam = d := by
  have hD : (hammingGraph d Q).ediam ≤ (d : ℕ∞) := ediam_le_iff.2 fun x y ↦ by
    rw [hammingGraph_edist]
    exact_mod_cast hammingDist_le_card_fintype.trans_eq (Fintype.card_fin d)
  refine le_antisymm ?_ ?_
  · simpa only [SimpleGraph.diam, ENat.toNat_natCast] using
      ENat.toNat_le_toNat hD (ENat.natCast_ne_top d)
  obtain ⟨a, b, hab⟩ := exists_pair_ne Q
  have h := (hammingGraph d Q).dist_le_diam (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hD)
    (u := fun _ ↦ a) (v := fun _ ↦ b)
  rw [hammingGraph_dist] at h
  simpa [hammingDist, hab] using h

/-- **Neighbours one step farther.** For a finite alphabet of size `q`, if `x` and `y` are at
Hamming distance `i`, then `y` has `(d - i)(q - 1)` neighbours at Hamming distance `i + 1` from `x`:
they change one of the `d - i` agreeing coordinates to one of the `q - 1` other letters. -/
theorem card_hammingGraph_adj_hammingDist_eq_add_one [Fintype Q] (x y : Fin d → Q) :
    #{z | (hammingGraph d Q).Adj y z ∧ hammingDist x z = hammingDist x y + 1} =
      (d - hammingDist x y) * (Fintype.card Q - 1) := by
  have hagree : #{j | x j = y j} = d - hammingDist x y := by
    have := TauCeti.card_filter_eq_add_hammingDist x y
    simp only [Fintype.card_fin] at this
    omega
  let e := (hammingGraphNeighborEquiv y).subtypeEquiv
    (p := fun p : Σ j : Fin d, {c : Q // c ≠ y j} ↦ x p.1 = y p.1)
    (q := fun z : (hammingGraph d Q).neighborSet y ↦ hammingDist x z = hammingDist x y + 1)
    (fun p ↦ by
      have h := TauCeti.hammingDist_update_right_add x y p.1 p.2
      have hc := p.2.property
      rw [hammingGraphNeighborEquiv_apply]
      by_cases hj : x p.1 = y p.1
      · simp only [hj, Ne.symm hc, ↓reduceIte, add_zero] at h
        exact iff_of_true hj h
      · simp only [hj, ↓reduceIte] at h
        exact iff_of_false hj (by split_ifs at h <;> omega))
  have hcard := Fintype.card_congr
    (((Equiv.subtypeSigmaEquiv (fun j ↦ {c : Q // c ≠ y j}) (fun j ↦ x j = y j)).symm.trans
      e).trans (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun z ↦ (hammingGraph d Q).Adj y z) (fun z ↦ hammingDist x z = hammingDist x y + 1)))
  have hq (j : Fin d) : Fintype.card {c : Q // c ≠ y j} = Fintype.card Q - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simpa only [Fintype.card_sigma, hq, sum_const, card_univ, smul_eq_mul,
    Fintype.card_subtype, hagree] using hcard.symm

/-- **`H(d, q)` is regular of degree `d (q - 1)`.** The neighbours of a word change one of its `d`
letters to one of the `q - 1` other letters. -/
theorem hammingGraph_isRegularOfDegree (d : ℕ) (Q : Type*) [Fintype Q] [DecidableEq Q] :
    (hammingGraph d Q).IsRegularOfDegree (d * (Fintype.card Q - 1)) := by
  intro y
  rw [← card_neighborFinset_eq_degree]
  have h := card_hammingGraph_adj_hammingDist_eq_add_one y y
  simpa only [hammingDist_self, zero_add, Nat.sub_zero, ← hammingGraph_adj, and_self,
    neighborFinset_eq_filter] using h

/-- **Neighbours one step closer.** Over any alphabet, if `x` and `y` are at Hamming distance
`i`, then `y` has `i` neighbours at Hamming distance `i - 1` from `x`: they copy one of the `i`
coordinates where the words differ. For `i = 0` there are none. -/
theorem ncard_hammingGraph_adj_hammingDist_eq_sub_one (x y : Fin d → Q) :
    {z | (hammingGraph d Q).Adj y z ∧ hammingDist x z = hammingDist x y - 1}.ncard =
      hammingDist x y := by
  let e := (hammingGraphNeighborEquiv y).subtypeEquiv
    (p := fun p : Σ j : Fin d, {c : Q // c ≠ y j} ↦ x p.1 = p.2)
    (q := fun z : (hammingGraph d Q).neighborSet y ↦ hammingDist x z = hammingDist x y - 1)
    (fun p ↦ by
      have h := TauCeti.hammingDist_update_right_add x y p.1 p.2
      have hc := p.2.property
      rw [hammingGraphNeighborEquiv_apply]
      by_cases hj : x p.1 = y p.1
      · have hx : x p.1 ≠ p.2 := by simpa [hj] using hc.symm
        simp only [hj, Ne.symm hc, ↓reduceIte, add_zero] at h
        exact iff_of_false hx (by omega)
      · have hp : 0 < hammingDist x y :=
          hammingDist_pos.2 fun he ↦ hj (congrFun he p.1)
        by_cases hx : x p.1 = p.2
        · simp only [hx, hc, ↓reduceIte, add_zero] at h
          exact iff_of_true hx (by omega)
        · simp only [hj, hx, ↓reduceIte] at h
          exact iff_of_false hx (by omega))
  let f : {j : Fin d // x j ≠ y j} ≃
      {p : Σ j : Fin d, {c : Q // c ≠ y j} // x p.1 = p.2} :=
    { toFun := fun j ↦ ⟨⟨j, x j, j.property⟩, rfl⟩
      invFun := fun p ↦ ⟨p.val.1, p.property ▸ p.val.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨j, c, hc⟩, h⟩ ↦ by dsimp at h; subst c; rfl }
  have hcard := Nat.card_congr
    ((f.trans e).trans (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun z ↦ (hammingGraph d Q).Adj y z) (fun z ↦ hammingDist x z = hammingDist x y - 1)))
  have hidx : Nat.card {j : Fin d // x j ≠ y j} = hammingDist x y := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hammingDist]
  rw [← Nat.card_coe_set_eq]
  exact hcard.symm.trans hidx

/-- **The hypercube is bipartite**: colour a word by the parity of its number of letters `true`. -/
theorem hypercube_isBipartite (d : ℕ) : (hypercube d).IsBipartite := by
  let f : (Fin d → Bool) → ZMod 2 := fun x ↦ ∑ i, if x i then 1 else 0
  -- The colours of two words add up to their Hamming distance modulo `2`.
  have key (x y : Fin d → Bool) : f x + f y = hammingDist x y := by
    simp only [f, hammingDist, card_filter, ← sum_add_distrib]
    push_cast
    refine sum_congr rfl fun i _ ↦ ?_
    cases x i <;> cases y i <;> decide
  have hc : (hypercube d).Coloring (ZMod 2) := Coloring.mk f fun {x y} h hxy ↦ by
    have hk := key x y
    rw [hxy, CharTwo.add_self_eq_zero, hammingGraph_adj.1 h] at hk
    exact absurd hk (by decide)
  simpa using hc.colorable

end SimpleGraph
