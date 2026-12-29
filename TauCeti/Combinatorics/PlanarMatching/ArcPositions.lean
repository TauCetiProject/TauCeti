/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.InsertArc
import TauCeti.Combinatorics.PlanarMatching.Through

/-!
# Planar matchings from sequences of arc positions

Every planar matching of `n + n` points, that is, every diagram on `n` strands, is built from the
empty matching by inserting arcs, for `k = 0, …, n - 1` in turn, at a position `s k ≤ k`
(`TauCeti.PlanarMatching.ofArcPositions`, `TauCeti.PlanarMatching.ofArcPositions_surjective`). Read
backwards, `s` lists the positions at which arcs are removed from the diagram until nothing is
left. A diagram can have several such sequences.

The bound `s k ≤ k` is possible because the first point that is joined to the next one lies in the
first half of the points (`TauCeti.PlanarMatching.exists_fin_val_apply_eq_add_one`).

## Main definitions

* `TauCeti.PlanarMatching.ofArcPositions n s`: the matching built by inserting arcs at `s`.

## Main results

* `TauCeti.PlanarMatching.ofArcPositions_succ_eq_iff`: removing the last arc.
* `TauCeti.PlanarMatching.ofArcPositions_surjective`: every matching is built in this way.

## References

* S. Morrison, *A formula for the Jones–Wenzl projections*, arXiv:1503.00384, §5.
-/

public section

namespace TauCeti

namespace PlanarMatching

/-- The planar matching of `n + n` points built from the empty matching by inserting, for
`k = 0, …, n - 1` in turn, an arc at the position `s k ≤ k`. -/
def ofArcPositions : (n : ℕ) → ((k : Fin n) → Fin (k + 1)) → PlanarMatching (n + n)
  | 0, _ => nested 0
  | n + 1, s =>
    ((ofArcPositions n fun k => s k.castSucc).insertArc ⟨s (Fin.last n), by
      have := (s (Fin.last n)).isLt; simp only [Fin.val_last] at this; omega⟩).cast
      (Nat.add_add_add_comm n n 1 1)

@[simp]
theorem ofArcPositions_zero (s : (k : Fin 0) → Fin (k + 1)) :
    ofArcPositions 0 s = nested 0 := (rfl)

/-- The last arc of `ofArcPositions (n + 1) s` is inserted at the position `s (Fin.last n)`. -/
theorem ofArcPositions_succ {n : ℕ} (s : (k : Fin (n + 1)) → Fin (k + 1)) :
    ofArcPositions (n + 1) s =
      ((ofArcPositions n fun k => s k.castSucc).insertArc ⟨s (Fin.last n), by
        have := (s (Fin.last n)).isLt; simp only [Fin.val_last] at this; omega⟩).cast
        (Nat.add_add_add_comm n n 1 1) := (rfl)

/-- **Removing the last arc**: `y` is built from the positions `s` exactly when it joins the points
`i` and `i + 1` for the last position `i`, and removing that arc leaves the matching built from
the other positions. -/
theorem ofArcPositions_succ_eq_iff {n : ℕ} {s : (k : Fin (n + 1)) → Fin (k + 1)}
    {y : PlanarMatching (n + 1 + (n + 1))} :
    ofArcPositions (n + 1) s = y ↔
      (y.val.val ⟨s (Fin.last n), by omega⟩ : ℕ) = s (Fin.last n) + 1 ∧
        ofArcPositions n (fun k => s k.castSucc) =
          (y.cast (Nat.add_add_add_comm n 1 n 1)).contract ⟨s (Fin.last n), by
            have := (s (Fin.last n)).isLt; simp only [Fin.val_last] at this; omega⟩ := by
  rw [ofArcPositions_succ, ← Equiv.eq_symm_apply, cast_symm, insertArc_eq_iff, Fin.ext_iff,
    Fin.castSucc_mk, coe_cast_val_apply_mk, Fin.val_succ, eq_comm (b := ofArcPositions n _)]

/-- **Every planar matching is built by inserting arcs**, at positions `s k ≤ k`. -/
theorem ofArcPositions_surjective (n : ℕ) : Function.Surjective (ofArcPositions n) := by
  induction n with
  | zero => exact fun x ↦ ⟨fun k ↦ k.elim0, PlanarMatching.ext fun i ↦ i.elim0⟩
  | succ n ih =>
    intro y
    obtain ⟨i, hi⟩ := exists_fin_val_apply_eq_add_one y
    obtain ⟨s, hs⟩ := ih ((y.cast (Nat.add_add_add_comm n 1 n 1)).contract ⟨i, by omega⟩)
    refine ⟨Fin.snoc (α := fun k : Fin (n + 1) ↦ Fin (k + 1)) s i,
      ofArcPositions_succ_eq_iff.2 ?_⟩
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨hi, hs⟩

end PlanarMatching

end TauCeti
