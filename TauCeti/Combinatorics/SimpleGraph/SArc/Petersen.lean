/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.SArc
import Mathlib.Data.Fin.VecNotation

/-!
# The Petersen graph is `3`-arc-transitive

The Petersen graph `KG(5, 2)` has as vertices the `2`-subsets of `Fin 5`, two of them adjacent
when they are disjoint. Its automorphism group contains the automorphisms `σ.kneserGraphIso 2`
induced by the permutations `σ` of `Fin 5`, and already these act transitively on its `3`-arcs.

A `3`-arc `A, B, C, D` is determined by an ordering of the five points: `A ∪ B` misses one point
`x`, `C` is disjoint from `B` and different from `A`, so `C = {a, x}` for a point `a ∈ A`, and
`D` is disjoint from `C` and different from `B`, so `D = {a', b}` for the other point `a'` of `A`
and a point `b ∈ B`. Every `3`-arc is therefore the image of the `3`-arc
`{0, 1}, {2, 3}, {1, 4}, {0, 3}` under a permutation of `Fin 5`.

## Main results

* `TauCeti.isSArcTransitive_petersenGraph_three`: the Petersen graph is `3`-arc-transitive.

## Implementation notes

Arc-transitivity of Kneser graphs (`TauCeti.exists_kneserGraphIso_apply_eq_and_apply_eq`) first
moves `A, B` to `{0, 1}, {2, 3}`. The four remaining choices of `C, D` are then matched by the
four permutations of `Fin 5` preserving `{0, 1}` and `{2, 3}`, a check over the `100` pairs of
vertices done by `decide`.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Chapter 4, Exercise 5, p. 75.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, p. 133.
-/

public section

open SimpleGraph

namespace TauCeti

/-- The four permutations of `Fin 5` used below preserve `{0, 1}` and `{2, 3}`. -/
private theorem map_eq_of_mem {σ : Equiv.Perm (Fin 5)}
    (hσ : σ ∈ [1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3]) :
    ({0, 1} : Finset (Fin 5)).map σ.toEmbedding = {0, 1} ∧
      ({2, 3} : Finset (Fin 5)).map σ.toEmbedding = {2, 3} := by
  revert σ
  decide

/-- Once its first two vertices are `{0, 1}` and `{2, 3}`, a `3`-arc `{0, 1}, {2, 3}, C, D` of
the Petersen graph is the image of the `3`-arc `{0, 1}, {2, 3}, {1, 4}, {0, 3}` under one of the
four permutations of `Fin 5` preserving `{0, 1}` and `{2, 3}`. -/
-- Stated with `Finset.map` rather than `Equiv.kneserGraphIso`, whose body is not exposed to
-- this module, so that `decide` can evaluate it.
private theorem exists_map_eq_of_adj
    (C D : {s : Finset (Fin 5) | s.card = 2}) (hC : petersenGraph.Adj ⟨{2, 3}, rfl⟩ C)
    (hC' : C ≠ ⟨{0, 1}, rfl⟩) (hD : petersenGraph.Adj C D) (hD' : D ≠ ⟨{2, 3}, rfl⟩) :
    ∃ σ ∈ ([1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3] :
        List (Equiv.Perm (Fin 5))),
      ({1, 4} : Finset (Fin 5)).map σ.toEmbedding = C ∧
        ({0, 3} : Finset (Fin 5)).map σ.toEmbedding = D := by
  revert C D
  decide

/-- Every `3`-arc of the Petersen graph is the image of the `3`-arc
`{0, 1}, {2, 3}, {1, 4}, {0, 3}` under the automorphism induced by a permutation of `Fin 5`. -/
private theorem exists_kneserGraphIso_comp_eq {a : Fin 4 → {s : Finset (Fin 5) | s.card = 2}}
    (ha : petersenGraph.IsSArc 3 a) :
    ∃ σ : Equiv.Perm (Fin 5), ⇑(σ.kneserGraphIso 2) ∘
      ![⟨{0, 1}, rfl⟩, ⟨{2, 3}, rfl⟩, ⟨{1, 4}, rfl⟩, ⟨{0, 3}, rfl⟩] = a := by
  -- move the first two vertices to `{0, 1}` and `{2, 3}`
  obtain ⟨σ, hσ0, hσ1⟩ := exists_kneserGraphIso_apply_eq_and_apply_eq (k := 2)
    (A := ⟨{0, 1}, rfl⟩) (B := ⟨{2, 3}, rfl⟩) (by decide) (kneserGraph_adj.1 (ha.adj 0)).2
  set b := ⇑(σ.kneserGraphIso 2).symm ∘ a
  have hb : petersenGraph.IsSArc 3 b := (Iso.isSArc_comp_iff _).2 ha
  have hb0 : b 0 = ⟨{0, 1}, rfl⟩ := (RelIso.symm_apply_eq _).2 hσ0.symm
  have hb1 : b 1 = ⟨{2, 3}, rfl⟩ := (RelIso.symm_apply_eq _).2 hσ1.symm
  -- match the last two vertices by a permutation preserving `{0, 1}` and `{2, 3}`
  obtain ⟨τ, hτ, hτ2, hτ3⟩ := exists_map_eq_of_adj (b 2) (b 3)
    (hb1 ▸ hb.adj 1) (hb0 ▸ (hb.ne (i := 0) (j := 2) rfl).symm) (hb.adj 2)
    (hb1 ▸ (hb.ne (i := 1) (j := 3) rfl).symm)
  obtain ⟨hτ0, hτ1⟩ := map_eq_of_mem hτ
  refine ⟨σ * τ, funext fun i => ?_⟩
  rw [Equiv.kneserGraphIso_mul, Function.comp_apply, RelIso.mul_apply, ← RelIso.eq_symm_apply]
  refine Subtype.ext ?_
  rw [Equiv.kneserGraphIso_apply, Equiv.val_finsetCardCongr_apply]
  fin_cases i
  exacts [hτ0.trans (congrArg Subtype.val hb0).symm, hτ1.trans (congrArg Subtype.val hb1).symm,
    hτ2, hτ3]

/-- **The Petersen graph is `3`-arc-transitive** (Godsil–Royle, Chapter 4, Exercise 5; Biggs,
p. 133): its automorphism group acts transitively on its `3`-arcs. -/
theorem isSArcTransitive_petersenGraph_three : IsSArcTransitive petersenGraph 3 := by
  refine isSArcTransitive_iff.2 fun a b ha hb => ?_
  obtain ⟨σ, rfl⟩ := exists_kneserGraphIso_comp_eq ha
  obtain ⟨τ, rfl⟩ := exists_kneserGraphIso_comp_eq hb
  refine ⟨τ.kneserGraphIso 2 * (σ.kneserGraphIso 2)⁻¹, ?_⟩
  ext i : 1
  simp only [Function.comp_apply, RelIso.mul_apply, RelIso.inv_apply_self]

end TauCeti
