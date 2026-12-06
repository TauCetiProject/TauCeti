/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.ClaspInsertion.Basic
public import TauCeti.KnotTheory.PDCode.CrossingInsertion
public import TauCeti.KnotTheory.PDCode.Reidemeister.One.Basic
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Transport
public import TauCeti.KnotTheory.PDCode.VertexResolution

/-!
# Resolving the second crossing of a clasp

Let `D' = D.insertClasp p q b hqp hqe` be the code obtained from `D` by inserting a clasp between
the arc ending at `p` and the distinct arc ending at `q`. Its last crossing `Fin.last (n + 1)` is
joined to the first new crossing by the two short arcs of the clasp, at its slots `0` and `1`, and
to the other ends `D.edgePair.val q` and `D.edgePair.val p` of the two cut arcs at its slots `2`
and `3`. This file identifies its two resolutions (`TauCeti.PDCode.resolveCrossing`); neither
detaches a circle.

* The smoothing `!b` joins slot `0` to slot `1` and slot `2` to slot `3`. It closes the two short
  arcs into a loop at the first new crossing and joins the other ends of the two cut arcs to each
  other. What is left is a kink (`TauCeti.PDCode.reidemeisterOne`) on the arc from `p` to `q` of
  the reconnected code `D.reconnect p q`, with over-pair indicator `b`.
* The smoothing `b` joins slot `0` to slot `3` and slot `1` to slot `2`. It continues each short
  arc to the other end of the other cut arc, so the first new crossing is left between an arc
  from `p` to `D.edgePair.val q` and an arc from `q` to `D.edgePair.val p`: the result is the
  crossing inserted (`TauCeti.PDCode.insertCrossing`) into `D.reconnect p (D.edgePair.val q)` at
  `p` and `q`, with over-pair indicator `b`.

These are the two terms of the skein mapping cone at the last crossing of a clasp, the starting
point for comparing Khovanov complexes across the second Reidemeister move: by the first move the
complex of the kink is that of `D.reconnect p q` up to homotopy and shift, and the two resolutions
of the inserted crossing are `D` and `D.reconnect p q`.

## Main definitions

* `TauCeti.PDCode.ResolutionEquiv.resolveCrossingInsertClaspNot`,
  `TauCeti.PDCode.ResolutionEquiv.resolveCrossingInsertClaspSelf`: the corresponding
  identifications of all smoothings.

## Main results

* `TauCeti.PDCode.detachedCircleCount_insertClasp_last`: no circle is detached.
* `TauCeti.PDCode.resolveCrossing_insertClasp_last_not`: the resolution by `!b` is a kink on
  `D.reconnect p q`.
* `TauCeti.PDCode.resolveCrossing_insertClasp_last_self`: the resolution by `b` is a crossing
  inserted into `D.reconnect p (D.edgePair.val q)`.

## References

* M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), §5.3
  (invariance under the second Reidemeister move).
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*,
  Algebr. Geom. Topol. 2 (2002), §3.5.
-/

public section

namespace TauCeti.PDCode

open Equiv

variable {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
  (hqe : q ≠ D.edgePair.val p)

private theorem insertClasp_smoothing_last (t : Bool) :
    (bif t then (D.insertClasp p q b hqp hqe).overPair (Fin.last (n + 1))
      else !(D.insertClasp p q b hqp hqe).overPair (Fin.last (n + 1))) = (t == !b) := by
  cases t <;> cases b <;> simp

private theorem insertClasp_crossing_last' (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) k =
      halfEdgeSuccEquiv (n + 1) (.inr k) := by
  simp

/-- **No circle is detached** by either smoothing of the second crossing of a clasp: none of its
four arcs returns to it. -/
theorem detachedCircleCount_insertClasp_last (t : Bool) :
    (D.insertClasp p q b hqp hqe).detachedCircleCount (Fin.last (n + 1)) t = 0 := by
  refine detachedCircleCount_eq_zero _ _ _ fun k l => ?_
  rw [insertClasp_crossing_last', insertClasp_crossing_last']
  fin_cases k <;> simp

/-- An arc of the clasp code between two crossings other than the last one is an arc of every
resolution of the last crossing. -/
private theorem resolveCrossing_insertClasp_edgePair_of_direct (t : Bool) {i j : Fin (n + 1)}
    {k l : Fin 4} {z w : Fin (4 * (n + 1))}
    (hz : (D.insertClasp p q b hqp hqe).crossing ((Fin.last (n + 1)).succAbove i) k =
      halfEdgeSuccEquiv (n + 1) (.inl z))
    (hw : (D.insertClasp p q b hqp hqe).crossing ((Fin.last (n + 1)).succAbove j) l =
      halfEdgeSuccEquiv (n + 1) (.inl w))
    (h : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inl z)) =
      halfEdgeSuccEquiv (n + 1) (.inl w)) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) t).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) := by
  refine resolveCrossing_edgePair_val_of_edgePair_val_eq _ _ _ ?_
  rw [hz, h, hw]

/-- An arc of the clasp code into slot `m` of the last crossing, continued through the smoothing
`t` out of the slot `m'` paired with `m`, is an arc of the resolution of the last crossing. -/
private theorem resolveCrossing_insertClasp_edgePair_of_slot (t s : Bool) (hs : (t == !b) = s)
    {i j : Fin (n + 1)} {k l : Fin 4} {z w : Fin (4 * (n + 1))} (m m' : Fin 4)
    (hm : slotSmoothing s m = m')
    (hz : (D.insertClasp p q b hqp hqe).crossing ((Fin.last (n + 1)).succAbove i) k =
      halfEdgeSuccEquiv (n + 1) (.inl z))
    (hw : (D.insertClasp p q b hqp hqe).crossing ((Fin.last (n + 1)).succAbove j) l =
      halfEdgeSuccEquiv (n + 1) (.inl w))
    (h₁ : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inl z)) =
      halfEdgeSuccEquiv (n + 1) (.inr m))
    (h₂ : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inr m')) =
      halfEdgeSuccEquiv (n + 1) (.inl w)) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) t).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) := by
  refine resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing _ _ _ (m := m)
    (by rw [hz, h₁, insertClasp_crossing_last']) ?_
  rw [insertClasp_smoothing_last, hs, hm, insertClasp_crossing_last', h₂, hw]

private theorem slotSmoothing_true_zero : slotSmoothing true 0 = 1 := by
  simp [swap_apply_of_ne_of_ne]

private theorem slotSmoothing_true_one : slotSmoothing true 1 = 0 := by
  simp [swap_apply_of_ne_of_ne]

private theorem slotSmoothing_true_two : slotSmoothing true 2 = 3 := by
  simp [swap_apply_of_ne_of_ne]

private theorem slotSmoothing_true_three : slotSmoothing true 3 = 2 := by
  simp [swap_apply_of_ne_of_ne]

private theorem slotSmoothing_false_zero : slotSmoothing false 0 = 3 := by
  simp [swap_apply_of_ne_of_ne]

private theorem slotSmoothing_false_one : slotSmoothing false 1 = 2 := by
  simp [swap_apply_of_ne_of_ne]

private theorem slotSmoothing_false_two : slotSmoothing false 2 = 1 := by
  simp [swap_apply_of_ne_of_ne]

private theorem slotSmoothing_false_three : slotSmoothing false 3 = 0 := by
  simp [swap_apply_of_ne_of_ne]

/-- The kink on the reconnected code: the resolution of the last crossing of the clasp by `!b`. -/
private abbrev claspKink : PDCode (n + 1) := (D.reconnect p q).reidemeisterOne p b

/-- The crossing inserted into the other reconnected code: the resolution of the last crossing of
the clasp by `b`. -/
private abbrev claspCrossing : PDCode (n + 1) :=
  (D.reconnect p (D.edgePair.val q)).insertCrossing p q b

/-! ### The smoothing along the loop: a kink -/

/-- The crossings of the clasp code other than the last one carry the half-edges of the kink on
`D.reconnect p q`. -/
private theorem insertClasp_crossing_succAbove_last_kink (i : Fin (n + 1)) (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing ((Fin.last (n + 1)).succAbove i) k =
      halfEdgeSuccEquiv (n + 1) (.inl ((claspKink D p q b).crossing i k)) := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

private theorem resolveCrossing_insertClasp_not_of_direct {i j : Fin (n + 1)} {k l : Fin 4}
    {z w : Fin (4 * (n + 1))} (hz : (claspKink D p q b).crossing i k = z)
    (hw : (claspKink D p q b).crossing j l = w)
    (h : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inl z)) =
      halfEdgeSuccEquiv (n + 1) (.inl w)) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) (!b)).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) :=
  D.resolveCrossing_insertClasp_edgePair_of_direct p q b hqp hqe (!b)
    (by rw [insertClasp_crossing_succAbove_last_kink, hz])
    (by rw [insertClasp_crossing_succAbove_last_kink, hw]) h

private theorem resolveCrossing_insertClasp_not_of_slot {i j : Fin (n + 1)} {k l : Fin 4}
    {z w : Fin (4 * (n + 1))} (m m' : Fin 4) (hm : slotSmoothing true m = m')
    (hz : (claspKink D p q b).crossing i k = z)
    (hw : (claspKink D p q b).crossing j l = w)
    (h₁ : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inl z)) =
      halfEdgeSuccEquiv (n + 1) (.inr m))
    (h₂ : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inr m')) =
      halfEdgeSuccEquiv (n + 1) (.inl w)) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) (!b)).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) :=
  D.resolveCrossing_insertClasp_edgePair_of_slot p q b hqp hqe (!b) true (beq_self_eq_true _)
    m m' hm
    (by rw [insertClasp_crossing_succAbove_last_kink, hz])
    (by rw [insertClasp_crossing_succAbove_last_kink, hw]) h₁ h₂

include hqp in
private theorem reconnect_edgePair_val_self : (D.reconnect p q).edgePair.val p = q := by
  rw [reconnect_edgePair, PerfectMatching.reconnect_val_self hqp]

/-- The arcs of the kink at the four slots of its crossing are arcs of the resolution by `!b`. -/
private theorem resolveCrossing_insertClasp_not_edgePair_inr {i j : Fin (n + 1)} {k l : Fin 4}
    (s : Fin 4) (hz : halfEdgeSuccEquiv n (.inr s) = (claspKink D p q b).crossing i k)
    (hij : (claspKink D p q b).edgePair.val (halfEdgeSuccEquiv n (.inr s)) =
      (claspKink D p q b).crossing j l) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) (!b)).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) := by
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
  · rw [reidemeisterOne_edgePair_inr_zero] at hij
    exact D.resolveCrossing_insertClasp_not_of_direct p q b hqp hqe
      hz.symm hij.symm (insertClasp_edgePair_inl_inr_zero ..)
  · rw [reidemeisterOne_edgePair_inr_one, reconnect_edgePair_val_self D p q hqp] at hij
    exact D.resolveCrossing_insertClasp_not_of_direct p q b hqp hqe
      hz.symm hij.symm (insertClasp_edgePair_inl_inr_one ..)
  · rw [reidemeisterOne_edgePair_inr_two] at hij
    exact D.resolveCrossing_insertClasp_not_of_slot p q b hqp hqe
      1 0 slotSmoothing_true_one hz.symm hij.symm (insertClasp_edgePair_inl_inr_two ..)
      (insertClasp_edgePair_inr_zero ..)
  · rw [reidemeisterOne_edgePair_inr_three] at hij
    exact D.resolveCrossing_insertClasp_not_of_slot p q b hqp hqe
      0 1 slotSmoothing_true_zero hz.symm hij.symm (insertClasp_edgePair_inl_inr_three ..)
      (insertClasp_edgePair_inr_one ..)

/-- The arcs of the kink at the half-edges of `D` are arcs of the resolution by `!b`. -/
private theorem resolveCrossing_insertClasp_not_edgePair_inl {i j : Fin (n + 1)} {k l : Fin 4}
    (x : Fin (4 * n)) (hz : halfEdgeSuccEquiv n (.inl x) = (claspKink D p q b).crossing i k)
    (hij : (claspKink D p q b).edgePair.val (halfEdgeSuccEquiv n (.inl x)) =
      (claspKink D p q b).crossing j l) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) (!b)).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) := by
  have hEp := reconnect_edgePair_val_self D p q hqp
  by_cases h₁ : x = p
  · subst x
    rw [reidemeisterOne_edgePair_inl_self] at hij
    exact D.resolveCrossing_insertClasp_not_of_direct p q b hqp hqe
      hz.symm hij.symm (insertClasp_edgePair_inl_inl_self ..)
  by_cases h₂ : x = q
  · have hq : (claspKink D p q b).edgePair.val
        (halfEdgeSuccEquiv n (.inl q)) = halfEdgeSuccEquiv n (.inr 1) := by
      simpa only [hEp] using reidemeisterOne_edgePair_inl_edgePair (D.reconnect p q) p b
    rw [h₂, hq] at hij
    exact D.resolveCrossing_insertClasp_not_of_direct p q b hqp hqe
      (by rw [← hz, h₂]) hij.symm (insertClasp_edgePair_inl_inl_right ..)
  rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ h₁ (by rwa [hEp])] at hij
  by_cases h₃ : x = D.edgePair.val p
  · subst x
    rw [reconnect_edgePair, PerfectMatching.reconnect_val_val_self hqp] at hij
    exact D.resolveCrossing_insertClasp_not_of_slot p q b hqp hqe
      3 2 slotSmoothing_true_three hz.symm hij.symm (insertClasp_edgePair_inl_inl_apply_self ..)
      (insertClasp_edgePair_inr_two ..)
  by_cases h₄ : x = D.edgePair.val q
  · subst x
    rw [reconnect_edgePair, PerfectMatching.reconnect_val_val_right hqp] at hij
    exact D.resolveCrossing_insertClasp_not_of_slot p q b hqp hqe
      2 3 slotSmoothing_true_two hz.symm hij.symm (insertClasp_edgePair_inl_inl_apply_right ..)
      (insertClasp_edgePair_inr_three ..)
  rw [reconnect_edgePair, PerfectMatching.reconnect_val_of_ne h₁ h₂ h₃ h₄] at hij
  exact D.resolveCrossing_insertClasp_not_of_direct p q b hqp hqe
    hz.symm hij.symm (insertClasp_edgePair_inl_inl_of_ne _ _ _ _ _ _ h₁ h₃ h₂ h₄)

/-- **Resolving the second crossing of a clasp along its loop.** Resolving the last crossing of
the clasp inserted between the arcs ending at `p` and at `q` by the smoothing `!b` gives the kink
inserted into the arc from `p` to `q` of the reconnected code `D.reconnect p q`, with its
half-edges labelled by their positions. -/
theorem resolveCrossing_insertClasp_last_not :
    (D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) (!b) =
      ((D.reconnect p q).reidemeisterOne p b).relabel
        ((D.reconnect p q).reidemeisterOne p b).halfEdge.symm (Equiv.refl _) := by
  apply PDCode.ext
  · rw [resolveCrossing_halfEdge, relabel_halfEdge_symm_halfEdge]
  · refine eq_relabel_edgePair_of_crossing _ fun i _ k _ hij ↦ ?_
    obtain ⟨x | s, hz⟩ := (halfEdgeSuccEquiv n).surjective
      ((claspKink D p q b).crossing i k)
    · exact D.resolveCrossing_insertClasp_not_edgePair_inl p q b hqp hqe x hz (hz ▸ hij)
    · exact D.resolveCrossing_insertClasp_not_edgePair_inr p q b hqp hqe s hz (hz ▸ hij)
  · simp [detachedCircleCount_insertClasp_last]
  · funext i
    induction i using Fin.lastCases with
    | last => simp [Fin.succAbove_last]
    | cast i => simp [Fin.succAbove_last]

/-! ### The smoothing across the clasp: an inserted crossing -/

/-- The crossings of the clasp code other than the last one carry the half-edges of the crossing
inserted into `D.reconnect p (D.edgePair.val q)`. -/
private theorem insertClasp_crossing_succAbove_last_insertCrossing (i : Fin (n + 1)) (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing ((Fin.last (n + 1)).succAbove i) k =
      halfEdgeSuccEquiv (n + 1)
        (.inl ((claspCrossing D p q b).crossing i k)) := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

private theorem resolveCrossing_insertClasp_self_of_direct {i j : Fin (n + 1)} {k l : Fin 4}
    {z w : Fin (4 * (n + 1))} (hz : (claspCrossing D p q b).crossing i k = z)
    (hw : (claspCrossing D p q b).crossing j l = w)
    (h : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inl z)) =
      halfEdgeSuccEquiv (n + 1) (.inl w)) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) b).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) :=
  D.resolveCrossing_insertClasp_edgePair_of_direct p q b hqp hqe b
    (by rw [insertClasp_crossing_succAbove_last_insertCrossing, hz])
    (by rw [insertClasp_crossing_succAbove_last_insertCrossing, hw]) h

private theorem resolveCrossing_insertClasp_self_of_slot {i j : Fin (n + 1)} {k l : Fin 4}
    {z w : Fin (4 * (n + 1))} (m m' : Fin 4) (hm : slotSmoothing false m = m')
    (hz : (claspCrossing D p q b).crossing i k = z)
    (hw : (claspCrossing D p q b).crossing j l = w)
    (h₁ : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inl z)) =
      halfEdgeSuccEquiv (n + 1) (.inr m))
    (h₂ : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inr m')) =
      halfEdgeSuccEquiv (n + 1) (.inl w)) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) b).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) :=
  D.resolveCrossing_insertClasp_edgePair_of_slot p q b hqp hqe b false (by cases b <;> rfl) m m' hm
    (by rw [insertClasp_crossing_succAbove_last_insertCrossing, hz])
    (by rw [insertClasp_crossing_succAbove_last_insertCrossing, hw]) h₁ h₂

include hqe in
private theorem edgePair_val_right_ne_self : D.edgePair.val q ≠ p :=
  fun h => hqe (by rw [← h, D.edgePair.apply_apply])

include hqe in
private theorem reconnect_edgePair_val_right_self :
    (D.reconnect p (D.edgePair.val q)).edgePair.val p = D.edgePair.val q := by
  rw [reconnect_edgePair, PerfectMatching.reconnect_val_self (edgePair_val_right_ne_self D p q hqe)]

include hqe in
private theorem reconnect_edgePair_val_right_right :
    (D.reconnect p (D.edgePair.val q)).edgePair.val q = D.edgePair.val p := by
  simpa only [reconnect_edgePair, D.edgePair.apply_apply] using
    PerfectMatching.reconnect_val_val_right (D := D.edgePair)
      (edgePair_val_right_ne_self D p q hqe)

include hqe in
private theorem ne_reconnect_edgePair_val_right_self :
    q ≠ (D.reconnect p (D.edgePair.val q)).edgePair.val p := by
  rw [reconnect_edgePair_val_right_self D p q hqe]
  exact (D.edgePair.apply_ne q).symm

/-- The arcs of the inserted crossing at its four slots are arcs of the resolution by `b`. -/
private theorem resolveCrossing_insertClasp_self_edgePair_inr {i j : Fin (n + 1)} {k l : Fin 4}
    (s : Fin 4) (hz : halfEdgeSuccEquiv n (.inr s) = (claspCrossing D p q b).crossing i k)
    (hij : (claspCrossing D p q b).edgePair.val (halfEdgeSuccEquiv n (.inr s)) =
      (claspCrossing D p q b).crossing j l) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) b).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) := by
  have hqE := ne_reconnect_edgePair_val_right_self D p q hqe
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
  · rw [insertCrossing_edgePair_inr_zero b hqp hqE] at hij
    exact D.resolveCrossing_insertClasp_self_of_direct p q b hqp hqe
      hz.symm hij.symm (insertClasp_edgePair_inl_inr_zero ..)
  · rw [insertCrossing_edgePair_inr_one b hqp hqE] at hij
    exact D.resolveCrossing_insertClasp_self_of_direct p q b hqp hqe
      hz.symm hij.symm (insertClasp_edgePair_inl_inr_one ..)
  · rw [insertCrossing_edgePair_inr_two b hqp hqE,
      reconnect_edgePair_val_right_self D p q hqe] at hij
    exact D.resolveCrossing_insertClasp_self_of_slot p q b hqp hqe
      1 2 slotSmoothing_false_one hz.symm hij.symm (insertClasp_edgePair_inl_inr_two ..)
      (insertClasp_edgePair_inr_two ..)
  · rw [insertCrossing_edgePair_inr_three b hqp hqE,
      reconnect_edgePair_val_right_right D p q hqe] at hij
    exact D.resolveCrossing_insertClasp_self_of_slot p q b hqp hqe
      0 3 slotSmoothing_false_zero hz.symm hij.symm (insertClasp_edgePair_inl_inr_three ..)
      (insertClasp_edgePair_inr_three ..)

/-- The arcs of the inserted crossing at the half-edges of `D` are arcs of the resolution by
`b`. -/
private theorem resolveCrossing_insertClasp_self_edgePair_inl {i j : Fin (n + 1)} {k l : Fin 4}
    (x : Fin (4 * n)) (hz : halfEdgeSuccEquiv n (.inl x) = (claspCrossing D p q b).crossing i k)
    (hij : (claspCrossing D p q b).edgePair.val (halfEdgeSuccEquiv n (.inl x)) =
      (claspCrossing D p q b).crossing j l) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) b).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) := by
  have hEp := reconnect_edgePair_val_right_self D p q hqe
  have hEq := reconnect_edgePair_val_right_right D p q hqe
  have hqE := ne_reconnect_edgePair_val_right_self D p q hqe
  by_cases h₁ : x = p
  · subst x
    rw [insertCrossing_edgePair_inl_self b hqp hqE] at hij
    exact D.resolveCrossing_insertClasp_self_of_direct p q b hqp hqe
      hz.symm hij.symm (insertClasp_edgePair_inl_inl_self ..)
  by_cases h₂ : x = q
  · subst x
    rw [insertCrossing_edgePair_inl_right b hqp hqE] at hij
    exact D.resolveCrossing_insertClasp_self_of_direct p q b hqp hqe
      hz.symm hij.symm (insertClasp_edgePair_inl_inl_right ..)
  by_cases h₃ : x = D.edgePair.val q
  · have h := insertCrossing_edgePair_inl_edgePair_self
      (D := D.reconnect p (D.edgePair.val q)) b hqp hqE
    rw [hEp] at h
    rw [h₃, h] at hij
    exact D.resolveCrossing_insertClasp_self_of_slot p q b hqp hqe
      2 1 slotSmoothing_false_two (by rw [← hz, h₃]) hij.symm
      (insertClasp_edgePair_inl_inl_apply_right ..) (insertClasp_edgePair_inr_one ..)
  by_cases h₄ : x = D.edgePair.val p
  · have h := insertCrossing_edgePair_inl_edgePair_right
      (D := D.reconnect p (D.edgePair.val q)) b hqp hqE
    rw [hEq] at h
    rw [h₄, h] at hij
    exact D.resolveCrossing_insertClasp_self_of_slot p q b hqp hqe
      3 0 slotSmoothing_false_three (by rw [← hz, h₄]) hij.symm
      (insertClasp_edgePair_inl_inl_apply_self ..) (insertClasp_edgePair_inr_zero ..)
  rw [insertCrossing_edgePair_inl_of_ne b h₁ h₂ (by rwa [hEp]) (by rwa [hEq]),
    reconnect_edgePair, PerfectMatching.reconnect_val_of_ne h₁ h₃ h₄
      (by rwa [D.edgePair.apply_apply])] at hij
  exact D.resolveCrossing_insertClasp_self_of_direct p q b hqp hqe
    hz.symm hij.symm (insertClasp_edgePair_inl_inl_of_ne _ _ _ _ _ _ h₁ h₄ h₂ h₃)

/-- **Resolving the second crossing of a clasp across it.** Resolving the last crossing of the
clasp inserted between the arcs ending at `p` and at `q` by the smoothing `b` leaves the first new
crossing between the arc from `p` to `D.edgePair.val q` and the arc from `q` to `D.edgePair.val p`:
it gives the crossing inserted into `D.reconnect p (D.edgePair.val q)` at `p` and `q`, with its
half-edges labelled by their positions. -/
theorem resolveCrossing_insertClasp_last_self :
    (D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) b =
      ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).relabel
        ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).halfEdge.symm
        (Equiv.refl _) := by
  apply PDCode.ext
  · rw [resolveCrossing_halfEdge, relabel_halfEdge_symm_halfEdge]
  · refine eq_relabel_edgePair_of_crossing _ fun i _ k _ hij ↦ ?_
    obtain ⟨x | s, hz⟩ := (halfEdgeSuccEquiv n).surjective
      ((claspCrossing D p q b).crossing i k)
    · exact D.resolveCrossing_insertClasp_self_edgePair_inl p q b hqp hqe x hz (hz ▸ hij)
    · exact D.resolveCrossing_insertClasp_self_edgePair_inr p q b hqp hqe s hz (hz ▸ hij)
  · simp [detachedCircleCount_insertClasp_last]
  · funext i
    induction i using Fin.lastCases with
    | last => simp [Fin.succAbove_last]
    | cast i => simp [Fin.succAbove_last]

/-! ### Identifications of all smoothings -/

namespace ResolutionEquiv

/-- The identification of all smoothings of the kink on `D.reconnect p q` with those of the
resolution of the last crossing of the clasp by the smoothing `!b`
(`TauCeti.PDCode.resolveCrossing_insertClasp_last_not`). It keeps the crossings and the labels of
the crossing-free circles, and sends each half-edge to its position. -/
def resolveCrossingInsertClaspNot :
    ((D.reconnect p q).reidemeisterOne p b).ResolutionEquiv
      ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) (!b)) :=
  (ResolutionEquiv.relabel ((D.reconnect p q).reidemeisterOne p b)
    ((D.reconnect p q).reidemeisterOne p b).halfEdge.symm (Equiv.refl _)).trans
    (ofEq (resolveCrossing_insertClasp_last_not D p q b hqp hqe).symm)

/-- `resolveCrossingInsertClaspNot` keeps the crossings. -/
@[simp]
theorem resolveCrossingInsertClaspNot_crossingEquiv :
    (resolveCrossingInsertClaspNot D p q b hqp hqe).crossingEquiv = Equiv.refl _ := by
  simp [resolveCrossingInsertClaspNot]

/-- `resolveCrossingInsertClaspNot` sends each half-edge to its position. -/
@[simp]
theorem resolveCrossingInsertClaspNot_halfEdgeEquiv :
    (resolveCrossingInsertClaspNot D p q b hqp hqe).halfEdgeEquiv =
      ((D.reconnect p q).reidemeisterOne p b).halfEdge.symm := by
  simp [resolveCrossingInsertClaspNot]

/-- `resolveCrossingInsertClaspNot` keeps the labels of the crossing-free circles. -/
@[simp]
theorem resolveCrossingInsertClaspNot_crossinglessEquiv_val
    (i : Fin ((D.reconnect p q).reidemeisterOne p b).crossinglessComponentCount) :
    ((resolveCrossingInsertClaspNot D p q b hqp hqe).crossinglessEquiv i : ℕ) = i := by
  simp [resolveCrossingInsertClaspNot]

/-- The identification of all smoothings of the crossing inserted into
`D.reconnect p (D.edgePair.val q)` with those of the resolution of the last crossing of the clasp
by the smoothing `b` (`TauCeti.PDCode.resolveCrossing_insertClasp_last_self`). It keeps the
crossings and the labels of the crossing-free circles, and sends each half-edge to its
position. -/
def resolveCrossingInsertClaspSelf :
    ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).ResolutionEquiv
      ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) b) :=
  (ResolutionEquiv.relabel ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b)
    ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).halfEdge.symm (Equiv.refl _)).trans
    (ofEq (resolveCrossing_insertClasp_last_self D p q b hqp hqe).symm)

/-- `resolveCrossingInsertClaspSelf` keeps the crossings. -/
@[simp]
theorem resolveCrossingInsertClaspSelf_crossingEquiv :
    (resolveCrossingInsertClaspSelf D p q b hqp hqe).crossingEquiv = Equiv.refl _ := by
  simp [resolveCrossingInsertClaspSelf]

/-- `resolveCrossingInsertClaspSelf` sends each half-edge to its position. -/
@[simp]
theorem resolveCrossingInsertClaspSelf_halfEdgeEquiv :
    (resolveCrossingInsertClaspSelf D p q b hqp hqe).halfEdgeEquiv =
      ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).halfEdge.symm := by
  simp [resolveCrossingInsertClaspSelf]

/-- `resolveCrossingInsertClaspSelf` keeps the labels of the crossing-free circles. -/
@[simp]
theorem resolveCrossingInsertClaspSelf_crossinglessEquiv_val
    (i : Fin ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).crossinglessComponentCount) :
    ((resolveCrossingInsertClaspSelf D p q b hqp hqe).crossinglessEquiv i : ℕ) = i := by
  simp [resolveCrossingInsertClaspSelf]

end ResolutionEquiv

end TauCeti.PDCode
