/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.Generator
import TauCeti.Combinatorics.PlanarMatching.CornerDrag

/-!
# Inserting a small arc into a planar matching

For a planar matching `x` of `k` points and a position `i ≤ k`, the matching
`TauCeti.PlanarMatching.insertArc x i` of `k + 2` points has a new arc joining the points `i` and
`i + 1`, and the arcs of `x` on the other points. It is the case of a single arc of
`TauCeti.PlanarMatching.insertBlock`, with the position an element of `Fin (k + 1)` as in
`TauCeti.PlanarMatching.contract`, which removes the arc again.

Read in Temperley–Lieb diagrams, a generator moves such an arc by one position:
`TauCeti.TLDiagram.e_comp_insertArc` says that the generator at the bottom points `i` and `i + 1`,
followed by the diagram with an arc inserted at `i + 1`, is the diagram with the arc inserted at
`i`, and no circle is closed.

## Main definitions

* `TauCeti.PlanarMatching.insertArc x i`: the matching `x` with an arc inserted at `i`, `i + 1`.

## Main results

* `TauCeti.PlanarMatching.insertArc_val_castSucc`, `TauCeti.PlanarMatching.insertArc_val_succ`,
  `TauCeti.PlanarMatching.insertArc_val_skipPair`: the partner of every point of `insertArc x i`.
* `TauCeti.PlanarMatching.contract_insertArc`, `TauCeti.PlanarMatching.insertArc_eq_iff`: the
  matchings of the form `insertArc x i` are those joining `i` and `i + 1`, and contraction recovers
  `x`.
* `TauCeti.TLDiagram.e_comp_insertArc`: a generator moves an inserted arc by one position.

## References

* S. Morrison, *A formula for the Jones–Wenzl projections*, arXiv:1503.00384, §4.
-/

public section

namespace TauCeti

namespace PlanarMatching

variable {k k' : ℕ}

/-- **Inserting an arc**: the planar matching `x` of `k` points with a new arc joining the points
`i` and `i + 1` of the resulting `k + 2` points. The points of `x` from the `i`-th on are shifted
by two. -/
def insertArc (x : PlanarMatching k) (i : Fin (k + 1)) : PlanarMatching (k + 2) :=
  cast (by omega) ((cast (show k = i + (k - i) by omega) x).insertBlock (nested 1))

/-- Inserting an arc after the first `a` of `a + b` points is inserting the block of one arc. -/
theorem insertArc_eq_cast_insertBlock {a b : ℕ} (h : k = a + b) (x : PlanarMatching k) :
    x.insertArc ⟨a, by omega⟩ = cast (by omega) ((cast h x).insertBlock (nested 1)) := by
  obtain rfl : b = k - a := by omega
  rw [insertArc]

/-- Inserting an arc commutes with relabelling the number of points. -/
theorem cast_insertArc (h : k + 2 = k' + 2) (x : PlanarMatching k) (i : Fin (k + 1)) :
    cast h (x.insertArc i) =
      (cast (Nat.add_right_cancel h) x).insertArc (i.cast (by omega)) := by
  obtain rfl : k = k' := by omega
  simp

/-- The inserted arc joins the points `i` and `i + 1`. -/
@[simp]
theorem insertArc_val_castSucc (x : PlanarMatching k) (i : Fin (k + 1)) :
    (x.insertArc i).val.val i.castSucc = i.succ := by
  ext
  rw [show i.castSucc = ⟨i, by omega⟩ from Fin.ext (Fin.val_castSucc i), insertArc,
    coe_cast_val_apply_mk]
  simpa only [insertAdjacentArcEquiv_apply_val, Fin.val_succ] using
    (insertAdjacentArcEquiv i (k - i) (cast (by omega) x)).property

/-- The inserted arc joins the points `i + 1` and `i`. -/
@[simp]
theorem insertArc_val_succ (x : PlanarMatching k) (i : Fin (k + 1)) :
    (x.insertArc i).val.val i.succ = i.castSucc := by
  rw [← insertArc_val_castSucc x i, (x.insertArc i).val.apply_apply]

/-- Contracting at an inserted arc deletes it. -/
@[simp]
theorem contract_insertArc (x : PlanarMatching k) (i : Fin (k + 1)) :
    (x.insertArc i).contract i = x := by
  have hk : i + (k - i) = k := by omega
  have h := congrArg (cast hk) (contract_cast_insertBlock_nested_one (cast hk.symm x))
  rw [← contract_cast, cast_cast, cast_cast, cast_refl] at h
  simpa only [insertArc, Equiv.refl_apply, Fin.cast_mk, Fin.eta] using h

/-- **The surviving arcs**: the points of `insertArc x i` other than `i` and `i + 1`, listed in
order by `Fin.skipPair i`, are joined as in `x`. -/
@[simp]
theorem insertArc_val_skipPair (x : PlanarMatching k) (i : Fin (k + 1)) (j : Fin k) :
    (x.insertArc i).val.val (i.skipPair j) = i.skipPair (x.val.val j) := by
  have h := skipPair_contract_val (x.insertArc i) i j
  -- The two points of the inserted arc are partners of each other, not of a surviving point.
  have h₁ : (x.insertArc i).val.val (i.skipPair j) ≠ i.castSucc := fun h' =>
    Fin.skipPair_ne_succ i j ((x.insertArc i).val.val.injective
      (h'.trans (insertArc_val_succ x i).symm))
  have h₂ : (x.insertArc i).val.val (i.skipPair j) ≠ i.succ := fun h' =>
    Fin.skipPair_ne_castSucc i j ((x.insertArc i).val.val.injective
      (h'.trans (insertArc_val_castSucc x i).symm))
  rw [contract_insertArc, ite_eq_right h₁, ite_eq_right h₂] at h
  exact h.symm

/-- A matching that joins `i` and `i + 1` is recovered from its contraction there by inserting the
arc again. -/
theorem insertArc_contract {y : PlanarMatching (k + 2)} {i : Fin (k + 1)}
    (h : y.val.val i.castSucc = i.succ) : (y.contract i).insertArc i = y := by
  have hk : k = i + (k - i) := by omega
  have key := insertBlock_nested_one_contract_cast (a := i) (b := k - i) (cast (by omega) y)
    (by rw [coe_cast_val_apply_mk]; exact congrArg Fin.val h)
  rw [cast_cast] at key
  rw [insertArc, ← contract_cast hk y i]
  refine (congrArg (cast _) key).trans ?_
  rw [cast_cast, cast_refl, Equiv.refl_apply]

/-- **The matchings with an arc at `i`**: `y` is `x` with an arc inserted at `i` exactly when `y`
joins `i` and `i + 1` and contracts to `x` there. -/
theorem insertArc_eq_iff {x : PlanarMatching k} {i : Fin (k + 1)} {y : PlanarMatching (k + 2)} :
    x.insertArc i = y ↔ y.val.val i.castSucc = i.succ ∧ y.contract i = x := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h, rfl⟩
    exact insertArc_contract h

/-- Inserting an arc at a fixed position is injective. -/
theorem insertArc_injective (i : Fin (k + 1)) :
    Function.Injective fun x : PlanarMatching k => x.insertArc i :=
  Function.LeftInverse.injective (g := fun y => y.contract i) fun x => contract_insertArc x i

end PlanarMatching

namespace TLDiagram

open PlanarMatching

variable {k n m : ℕ}

/-- The matching of a diagram `f : n → m` next to a straight strand is the matching of `f` with an
arc inserted between its bottom and its top points. -/
theorem matching_tensor_id_one (f : TLDiagram n m) :
    (f.tensor (id 1)).matching =
      PlanarMatching.cast (by omega) (f.matching.insertArc ⟨n, by omega⟩) := by
  rw [matching_tensor, matching_id, insertArc_eq_cast_insertBlock rfl,
    PlanarMatching.cast_cast, PlanarMatching.cast_refl, Equiv.refl_apply]

/-- The case of `e_comp_insertArc` in which the generator is the last one, so that the arc
inserted at `i + 1` is a straight strand on the right. -/
private theorem e_last_comp_insertArc {i : ℕ} (h : k + 2 = i + 2 + m) (hi : i + 1 < k + 1)
    (x : PlanarMatching k) :
    (TLDiagCat.e (i + 2) (Fin.last i)).diagram.comp
        ⟨PlanarMatching.cast h (x.insertArc ⟨i + 1, hi⟩), 0⟩ =
      ⟨PlanarMatching.cast h (x.insertArc ⟨i, by omega⟩), 0⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain rfl : k = i + 1 + m := by omega
  let g : TLDiagram (i + 1) m := ⟨x, 0⟩
  have hg : (⟨PlanarMatching.cast h (x.insertArc ⟨i + 1, hi⟩), 0⟩ : TLDiagram (i + 2) (m + 1)) =
      g.tensor (id 1) := by
    ext : 1
    · exact (matching_tensor_id_one g).symm
    · simp [g]
  have he : (TLDiagCat.e (i + 2) (Fin.last i)).diagram =
      ((id i).tensor cap).comp ((id i).tensor cup) := by
    rw [TLDiagCat.e_last, tensor_comp_tensor, id_comp, TLDiagCat.diagram_whiskerLeft,
      TLDiagCat.diagram_comp, TLDiagCat.diagram_cap, TLDiagCat.diagram_cup]
  have hc : ((id i).tensor cap).comp (dragRight i m g) = (dragRight i m g).tensor cap := by
    simpa using tensor_comp_tensor (id i) cap (dragRight i m g) (id 0)
  rw [hg, he, comp_assoc, ← dragRight_eq_comp, hc]
  ext : 1
  · simp only [matching_tensor, cap_matching, matching_dragRight,
      insertArc_eq_cast_insertBlock (show i + 1 + m = i + (m + 1) by omega),
      PlanarMatching.cast_cast, g]
  · simp [g]

/-- **A generator moves an inserted arc by one position**: the generator at the bottom points `i`
and `i + 1`, followed by the diagram of a matching with an arc inserted at `i + 1`, is the diagram
of the matching with the arc inserted at `i`. No circle is closed. -/
theorem e_comp_insertArc (h : k + 2 = n + m) (i : Fin (n - 1)) (hi : (i : ℕ) + 1 < k + 1)
    (x : PlanarMatching k) :
    (TLDiagCat.e n i).diagram.comp ⟨PlanarMatching.cast h (x.insertArc ⟨i + 1, hi⟩), 0⟩ =
      ⟨PlanarMatching.cast h (x.insertArc ⟨i, by omega⟩), 0⟩ := by
  obtain ⟨i, hin⟩ := i
  obtain ⟨b, rfl⟩ : ∃ b, n = i + 2 + b := ⟨n - (i + 2), by omega⟩
  induction b generalizing m with
  | zero => exact e_last_comp_insertArc h hi x
  | succ b ih =>
    -- Drag the last bottom point to the top, where it does not meet the generator.
    have key := congrArg (dragRight (i + 2 + b) m).symm
      (ih (m := m + 1) (by omega) (by omega) hi)
    rw [dragRight_symm_comp, TLDiagCat.diagram_e_tensor_id] at key
    have hd (y : PlanarMatching (k + 2)) (h' : k + 2 = i + 2 + b + (m + 1)) :
        (dragRight (i + 2 + b) m).symm ⟨PlanarMatching.cast h' y, 0⟩ =
          ⟨PlanarMatching.cast h y, 0⟩ := by
      ext : 1
      · rw [matching_dragRight_symm]
        exact PlanarMatching.cast_cast _ _ _
      · simp
    rwa [hd, hd] at key

end TLDiagram

end TauCeti
