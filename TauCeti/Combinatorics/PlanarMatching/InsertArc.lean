/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.Generator
public import TauCeti.Combinatorics.PlanarMatching.Through
import TauCeti.Combinatorics.PlanarMatching.CornerDrag
import all TauCeti.Combinatorics.PlanarMatching.Glue
import all TauCeti.Combinatorics.PlanarMatching.Tensor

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
* `TauCeti.PlanarMatching.insertArc_insertArc`: insertions of arcs at `i ≤ j` commute, with `j`
  shifted by two when the arc at `i` is inserted first.
* `TauCeti.TLDiagram.e_comp_insertArc`: a generator moves an inserted arc by one position.
* `TauCeti.TLDiagram.matching_e_castSucc`: the matching of a generator that does not touch the last
  strand.
* `TauCeti.TLDiagram.matching_e_eq_insertArc`: the matching of a generator is the nested matching
  with two arcs inserted.
* `TauCeti.TLDiagram.matching_e_val_apply_eq_add_one_iff`: the points that a generator joins to the
  next point.

* `TauCeti.TLDiagram.through_tensor_id_one`: adding a straight strand on the right adds one
  through strand.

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

/-- Relabelling the number of points before inserting an arc is relabelling it afterwards. -/
theorem insertArc_cast (h : k = k') (x : PlanarMatching k) (i : Fin (k' + 1)) :
    (cast h x).insertArc i = cast (by omega) (x.insertArc (i.cast (by omega))) := by
  subst h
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

/-- The partner function of a matching with an inserted arc. -/
private theorem pv_insertArc (x : PlanarMatching k) (i : Fin (k + 1)) (p : ℕ) :
    pv (x.insertArc i) p =
      if p < i then ins i 2 (pv x p) else if p < i + 2 then 2 * i + 1 - p
      else ins i 2 (pv x (p - 2)) := by
  rw [insertArc, pv_cast, pv_insertBlock, insFn, pv_cast, pv_cast]
  split_ifs
  · rfl
  · rw [pv_nested 1 (by omega)]
    omega
  · rfl

/-- **The arcs of a matching with an inserted arc**, with points as natural numbers: the points `i`
and `i + 1` are partners, and the other points are partners as in `x`, with every point of `x` from
the `i`-th on shifted by two. -/
theorem coe_insertArc_val_apply_mk (x : PlanarMatching k) (i : Fin (k + 1)) {p : ℕ}
    (hp : p < k + 2) :
    ((x.insertArc i).val.val ⟨p, hp⟩ : ℕ) =
      if h : p < i then
        if (x.val.val ⟨p, by omega⟩ : ℕ) < i then (x.val.val ⟨p, by omega⟩ : ℕ)
        else (x.val.val ⟨p, by omega⟩ : ℕ) + 2
      else if h' : p < i + 2 then 2 * (i : ℕ) + 1 - p
      else if (x.val.val ⟨p - 2, by omega⟩ : ℕ) < i then (x.val.val ⟨p - 2, by omega⟩ : ℕ)
        else (x.val.val ⟨p - 2, by omega⟩ : ℕ) + 2 := by
  rw [← pv_of_lt _ hp, pv_insertArc]
  split_ifs
  all_goals first | rfl | (rw [pv_of_lt x (by omega), ins]; simp only [*, ↓reduceIte])

/-- **Insertions of arcs commute**: inserting an arc at `i` and then one at `j + 2` is inserting an
arc at `j` and then one at `i`, for `i ≤ j`. -/
theorem insertArc_insertArc (x : PlanarMatching k) {i j : ℕ} (hij : i ≤ j) (hj : j < k + 1) :
    (x.insertArc ⟨i, by omega⟩).insertArc ⟨j + 2, by omega⟩ =
      (x.insertArc ⟨j, hj⟩).insertArc ⟨i, by omega⟩ := by
  refine ext_pv fun p _ => ?_
  simp only [pv_insertArc, ins]
  rcases (show p < i ∨ (i ≤ p ∧ p < i + 2) ∨ (i + 2 ≤ p ∧ p < j + 2) ∨
      (j + 2 ≤ p ∧ p < j + 4) ∨ j + 4 ≤ p by omega) with h | h | h | h | h <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
    (try split_ifs) <;> omega

/-- The nested matching on `n + 1` strands is the one on `n` strands with an arc inserted in the
middle. -/
theorem nested_succ (n : ℕ) :
    nested (n + 1) = ((nested n).insertArc ⟨n, by omega⟩).cast (by omega) := by
  rw [insertArc_eq_cast_insertBlock (a := n) (b := n) rfl, cast_refl, Equiv.refl_apply,
    nested_insertBlock, cast_cast, cast_cast, cast_refl, Equiv.refl_apply]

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

/-- The matching of the last generator: the nested matching with a cap inserted at the last two
bottom points. -/
private theorem matching_e_last (n : ℕ) :
    (TLDiagCat.e (n + 2) (Fin.last n)).diagram.matching =
      ((nested (n + 1)).insertArc ⟨n, by omega⟩).cast (show _ = n + 2 + (n + 2) by omega) := by
  have hid : (⟨((nested (n + 1)).insertArc ⟨n + 1, by omega⟩).cast (by omega), 0⟩ :
      TLDiagram (n + 2) (n + 2)) = id (n + 2) := by
    ext : 1
    · rw [matching_id, nested_succ (n + 1)]
    · simp
  have key := e_comp_insertArc (n := n + 2) (m := n + 2) (by omega) (Fin.last n) (by simp)
    (nested (n + 1))
  simp only [Fin.val_last] at key
  rw [hid, comp_id] at key
  exact congrArg matching key

/-- The matching of a generator other than the last is the matching of the generator on one strand
fewer with a straight strand inserted on the right. -/
theorem matching_e_castSucc (n : ℕ) (i : Fin (n + 1)) :
    (TLDiagCat.e (n + 3) i.castSucc).diagram.matching =
      (PlanarMatching.insertArc (k := n + 2 + (n + 2)) (TLDiagCat.e (n + 2) i).diagram.matching
        ⟨n + 2, by omega⟩).cast (Nat.add_add_add_comm (n + 2) (n + 2) 1 1) := by
  have h := congrArg matching (TLDiagCat.diagram_e_tensor_id (n + 2) i)
  rw [matching_tensor_id_one] at h
  exact h.symm

/-- **The matching of a generator by inserting arcs**: the matching of the generator `e i` on
`n + 2` strands is the nested matching on `n` strands with the cup of the generator inserted among
the top points and its cap among the bottom points. -/
theorem matching_e_eq_insertArc (n : ℕ) (i : Fin (n + 1)) :
    (TLDiagCat.e (n + 2) i).diagram.matching =
      (((nested n).insertArc ⟨2 * n - i, by omega⟩).insertArc ⟨i, by omega⟩).cast
        (show _ = n + 2 + (n + 2) by omega) := by
  induction n with
  | zero =>
    obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
    rw [matching_e_last, nested_succ 0, insertArc_cast, PlanarMatching.cast_cast]
    simp only [Fin.val_last, Fin.cast_mk, Nat.mul_zero, Nat.sub_zero]
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      rw [matching_e_last, nested_succ (n + 1), insertArc_cast, PlanarMatching.cast_cast]
      simp only [Fin.val_last, Fin.cast_mk, show 2 * (n + 1) - (n + 1) = n + 1 by omega]
    | cast i =>
      rw [matching_e_castSucc, ih i, insertArc_cast, PlanarMatching.cast_cast]
      have hi := i.isLt
      simp only [Fin.cast_mk, Fin.val_castSucc]
      rw [insertArc_insertArc _ (i := i) (j := n) (by omega) (by omega),
        ← insertArc_insertArc (nested n) (i := n) (j := 2 * n - i) (by omega) (by omega),
        nested_succ n]
      simp only [insertArc_cast, PlanarMatching.cast_cast, Fin.cast_mk,
        show 2 * (n + 1) - (i : ℕ) = 2 * n - i + 2 by omega]

/-- **Neighbouring partners in the matching of a generator**, with points as natural numbers: the
generator `e i` on `n + 2` strands joins the point `p` to `p + 1` exactly when `p` is the first
point of its cap or of its cup, or when `p` is the last bottom point and `e i` does not touch the
last strand. -/
theorem matching_e_val_apply_eq_add_one_iff (n : ℕ) (i : Fin (n + 1)) {p : ℕ}
    (hp : p < n + 2 + (n + 2)) :
    ((TLDiagCat.e (n + 2) i).diagram.matching.val.val ⟨p, hp⟩ : ℕ) = p + 1 ↔
      p = i ∨ p = 2 * n + 2 - i ∨ (p = n + 1 ∧ (i : ℕ) ≠ n) := by
  have hi := i.isLt
  rw [matching_e_eq_insertArc, coe_cast_val_apply_mk, coe_insertArc_val_apply_mk]
  simp only [coe_insertArc_val_apply_mk, nested_val, Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> omega

/-- The partners in a diagram `f : n → m` with a straight strand added on its right.
A boundary point `i` before `n` keeps its label, and a point from `n` on moves up by two. -/
theorem coe_tensor_id_one_matching_val_apply (f : TLDiagram n m) (i : Fin (n + m))
    (x : Fin ((n + 1) + (m + 1)))
    (hx : (x : ℕ) = if (i : ℕ) < n then (i : ℕ) else (i : ℕ) + 2) :
    ((f.tensor (id 1)).matching.val.val x : ℕ) =
      if (f.matching.val.val i : ℕ) < n then (f.matching.val.val i : ℕ)
      else (f.matching.val.val i : ℕ) + 2 := by
  let a : Fin (n + m + 1) := ⟨n, by omega⟩
  have he : x = Fin.cast (show n + m + 2 = (n + 1) + (m + 1) by omega) (a.skipPair i) := by
    apply Fin.ext
    rw [Fin.val_cast, Fin.val_skipPair]
    exact hx
  rw [matching_tensor_id_one, he, cast_apply_val_apply, Fin.val_cast,
    insertArc_val_skipPair, Fin.val_skipPair]

/-- A straight strand added on the right of `f : n → m` joins the new bottom-right point
`n` to the new top-right point, whose cyclic label is `n + 1`. -/
theorem coe_tensor_id_one_matching_val_apply_last_bottom (f : TLDiagram n m) :
    ((f.tensor (id 1)).matching.val.val ⟨n, by omega⟩ : ℕ) = n + 1 := by
  let a : Fin (n + m + 1) := ⟨n, by omega⟩
  have he : (⟨n, by omega⟩ : Fin ((n + 1) + (m + 1))) =
      Fin.cast (show n + m + 2 = (n + 1) + (m + 1) by omega) a.castSucc := Fin.ext rfl
  rw [matching_tensor_id_one, he, cast_apply_val_apply, Fin.val_cast,
    insertArc_val_castSucc, Fin.val_succ]

/-- The added rightmost straight strand, read from its top endpoint, returns to its bottom
endpoint. -/
theorem coe_tensor_id_one_matching_val_apply_last_top (f : TLDiagram n m) :
    ((f.tensor (id 1)).matching.val.val ⟨n + 1, by omega⟩ : ℕ) = n := by
  let a : Fin (n + m + 1) := ⟨n, by omega⟩
  have he : (⟨n + 1, by omega⟩ : Fin ((n + 1) + (m + 1))) =
      Fin.cast (show n + m + 2 = (n + 1) + (m + 1) by omega) a.succ := Fin.ext rfl
  rw [matching_tensor_id_one, he, cast_apply_val_apply, Fin.val_cast,
    insertArc_val_succ, Fin.val_castSucc]

/-- Adding a straight strand on the right adds one through strand. -/
@[simp]
theorem through_tensor_id_one (f : TLDiagram n m) :
    (f.tensor (id 1)).through = f.through + 1 := by
  classical
  rw [through_def, through_def]
  let s : Finset (Fin n) := {i : Fin n | n ≤ (f.matching.val.val (i.castAdd m) : ℕ)}
  have hs : ({i : Fin (n + 1) |
      n + 1 ≤ ((f.tensor (id 1)).matching.val.val (i.castAdd (m + 1)) : ℕ)} :
        Finset (Fin (n + 1))) = insert (Fin.last n) (s.map Fin.castSuccEmb) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hlast : (Fin.last n).castAdd (m + 1) =
          (⟨n, by omega⟩ : Fin ((n + 1) + (m + 1))) := Fin.ext rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert_self,
        iff_true]
      rw [hlast, coe_tensor_id_one_matching_val_apply_last_bottom]
    · have hj := j.isLt
      have h := coe_tensor_id_one_matching_val_apply f (j.castAdd m) (j.castSucc.castAdd (m + 1))
        (by simp [hj])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last, false_or, s]
      rw [h]
      constructor
      · intro hh
        refine ⟨j, ?_, rfl⟩
        split_ifs at hh <;> omega
      · rintro ⟨z, hz, he⟩
        have hzj : z = j := Fin.castSucc_injective n he
        subst z
        split_ifs <;> omega
  rw [hs, Finset.card_insert_of_notMem, Finset.card_map]
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro a _ h
  exact Fin.castSucc_ne_last a h

/-- Adding a straight strand on the right makes the new last bottom point a defect. -/
@[simp]
theorem bottomHalf_tensor_id_one_apply_last (f : TLDiagram n m) :
    (f.tensor (id 1)).bottomHalf.val (Fin.last n) = Fin.last n := by
  have hlast : (Fin.last n).castAdd (m + 1) = (⟨n, by omega⟩ : Fin ((n + 1) + (m + 1))) :=
    Fin.ext rfl
  exact (bottomHalf_apply_eq_self_iff _ _).mpr
    (by rw [hlast, coe_tensor_id_one_matching_val_apply_last_bottom])

/-- Adding a straight strand on the right keeps the bottom half on the old bottom points. -/
@[simp]
theorem bottomHalf_tensor_id_one_apply_castSucc (f : TLDiagram n m) (j : Fin n) :
    (f.tensor (id 1)).bottomHalf.val j.castSucc = (f.bottomHalf.val j).castSucc := by
  have hj := j.isLt
  have h := coe_tensor_id_one_matching_val_apply f (j.castAdd m) (j.castSucc.castAdd (m + 1))
    (by simp [hj])
  apply Fin.ext
  rw [bottomHalf_apply, bottomHalf_apply]
  split_ifs at h ⊢ <;> simp only [Fin.val_castSucc] at h ⊢ <;> omega

/-- Adding a straight strand on the right makes the new last top point a defect. -/
@[simp]
theorem topHalf_tensor_id_one_apply_last (f : TLDiagram n m) :
    (f.tensor (id 1)).topHalf.val (Fin.last m) = Fin.last m := by
  have key : ∀ x : Fin ((n + 1) + (m + 1)), (x : ℕ) = n + 1 →
      ((f.tensor (id 1)).matching.val.val x : ℕ) = n := by
    rintro x hx
    rw [show x = ⟨n + 1, by omega⟩ from Fin.ext hx]
    exact coe_tensor_id_one_matching_val_apply_last_top f
  refine (topHalf_apply_eq_self_iff _ _).mpr ?_
  rw [key] <;> simp

/-- Adding a straight strand on the right keeps the top half on the old top points. -/
@[simp]
theorem topHalf_tensor_id_one_apply_castSucc (f : TLDiagram n m) (j : Fin m) :
    (f.tensor (id 1)).topHalf.val j.castSucc = (f.topHalf.val j).castSucc := by
  have hj := j.isLt
  have h := coe_tensor_id_one_matching_val_apply f ⟨n + m - 1 - j, by omega⟩
    ⟨n + 1 + (m + 1) - 1 - (j : ℕ), by omega⟩ (by simp only; split_ifs <;> omega)
  apply Fin.ext
  rw [topHalf_apply, topHalf_apply]
  simp only [Fin.val_castSucc]
  split_ifs at h ⊢ <;> simp only [Fin.val_castSucc] <;> omega

end TLDiagram

end TauCeti
