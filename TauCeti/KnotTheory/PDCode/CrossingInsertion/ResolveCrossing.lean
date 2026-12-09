/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.CrossingInsertion.Basic
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Transport
public import TauCeti.KnotTheory.PDCode.VertexResolution

/-!
# Resolving an inserted crossing

The crossing `Fin.last n` added by `TauCeti.PDCode.insertCrossing D p q b` between the arc of `D`
ending at `p` and the distinct arc ending at `q` has two resolutions
(`TauCeti.PDCode.resolveCrossing`). Each rejoins the four cut ends in two pairs, so it is a
reconnection of `D` (`TauCeti.PDCode.reconnect`):

* the smoothing `b` joins `p` to `q` and the other ends of the two arcs to each other, giving
  `D.reconnect p q`;
* the smoothing `!b` joins `p` to the other end `D.edgePair.val q` of the second arc, and `q` to
  the other end of the first, giving `D.reconnect p (D.edgePair.val q)`.

No circle is detached, since no arc joins two slots of the new crossing. As for the first
Reidemeister move, the half-edges of a resolution are labelled by their positions, so the
equality is with the relabelling of the reconnected code along `D.halfEdge.symm`.

These identifications are the first step in comparing the Khovanov complexes across the second
Reidemeister move: one resolution of a crossing of a clasp is an inserted crossing.

## Main definitions

* `TauCeti.PDCode.ResolutionEquiv.resolveCrossingInsertCrossingSelf`,
  `TauCeti.PDCode.ResolutionEquiv.resolveCrossingInsertCrossingNot`: the corresponding
  identifications of all smoothings.

## Main results

* `TauCeti.PDCode.detachedCircleCount_insertCrossing_last`: no circle is detached.
* `TauCeti.PDCode.resolveCrossing_insertCrossing_last_self`,
  `TauCeti.PDCode.resolveCrossing_insertCrossing_last_not`: the two resolutions of the new
  crossing.

## References

* L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), 395–407.
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*,
  Algebr. Geom. Topol. 2 (2002), §3.5.
-/

public section

namespace TauCeti.PDCode

open Equiv

variable {n : ℕ} (D : PDCode n) {p q : Fin (4 * n)} (b : Bool) (hqp : q ≠ p)
  (hqe : q ≠ D.edgePair.val p)

private theorem insertCrossing_smoothing_last (t : Bool) :
    (bif t then (D.insertCrossing p q b).overPair (Fin.last n)
      else !(D.insertCrossing p q b).overPair (Fin.last n)) = (t == b) := by
  cases t <;> cases b <;> simp

/-- An old crossing of the code with an inserted crossing keeps its half-edges. -/
private theorem insertCrossing_crossing_succAbove_last (i : Fin n) (k : Fin 4) :
    (D.insertCrossing p q b).crossing ((Fin.last n).succAbove i) k =
      halfEdgeSuccEquiv n (.inl (D.crossing i k)) := by
  simp

/-- An arc through the new crossing: an arc of the code with an inserted crossing from the
half-edge `x` at the old crossing `i` into slot `m` of the new crossing, continued through the
smoothing `t` out of the slot `m'` paired with `m` to the half-edge `y` at the old crossing `j`, is
an arc of the resolution by `t`. -/
private theorem resolveCrossing_insertCrossing_edgePair_of_slot (t s : Bool) (hs : (t == b) = s)
    {i j : Fin n} {k l : Fin 4} (m m' : Fin 4) (hm : slotSmoothing s m = m') {x y : Fin (4 * n)}
    (hx : D.crossing i k = x) (hy : D.crossing j l = y)
    (h₁ : (D.insertCrossing p q b).edgePair.val (halfEdgeSuccEquiv n (.inl x)) =
      halfEdgeSuccEquiv n (.inr m))
    (h₂ : (D.insertCrossing p q b).edgePair.val (halfEdgeSuccEquiv n (.inr m')) =
      halfEdgeSuccEquiv n (.inl y)) :
    ((D.insertCrossing p q b).resolveCrossing (Fin.last n) t).edgePair.val
      (crossingSlotEquiv n (i, k)) = crossingSlotEquiv n (j, l) := by
  have hl (k : Fin 4) :
      (D.insertCrossing p q b).crossing (Fin.last n) k = halfEdgeSuccEquiv n (.inr k) := by
    simp
  refine (D.insertCrossing p q b).resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
    (Fin.last n) t (m := m) (by rw [insertCrossing_crossing_succAbove_last, hx, hl, h₁]) ?_
  rw [insertCrossing_smoothing_last, hs, hm, hl, h₂, insertCrossing_crossing_succAbove_last, hy]

include hqp hqe

/-- **No circle is detached from an inserted crossing**: none of its four arcs returns to it. -/
theorem detachedCircleCount_insertCrossing_last (t : Bool) :
    (D.insertCrossing p q b).detachedCircleCount (Fin.last n) t = 0 := by
  refine detachedCircleCount_eq_zero _ _ _ fun k l => ?_
  simp only [crossing_apply, crossingSlotEquiv_succ_last, insertCrossing_crossing_last]
  fin_cases k <;> simp [hqp, hqe]

/-- An arc of `D.reconnect p q` is an arc of the resolution of the new crossing by the smoothing
`b`, which joins slot `0` to slot `1` and slot `2` to slot `3`. -/
private theorem resolveCrossing_insertCrossing_self_edgePair {i j : Fin n} {k l : Fin 4}
    (hij : (D.edgePair.reconnect p q).val (D.crossing i k) = D.crossing j l) :
    ((D.insertCrossing p q b).resolveCrossing (Fin.last n) b).edgePair.val
      (crossingSlotEquiv n (i, k)) = crossingSlotEquiv n (j, l) := by
  have key := D.resolveCrossing_insertCrossing_edgePair_of_slot (p := p) (q := q) b b true
    (beq_self_eq_true b) (i := i) (j := j) (k := k) (l := l)
  have s01 : slotSmoothing true 0 = 1 := by simp [swap_apply_of_ne_of_ne]
  have s10 : slotSmoothing true 1 = 0 := by simp [swap_apply_of_ne_of_ne]
  have s23 : slotSmoothing true 2 = 3 := by simp [swap_apply_of_ne_of_ne]
  have s32 : slotSmoothing true 3 = 2 := by simp [swap_apply_of_ne_of_ne]
  by_cases h₁ : D.crossing i k = p
  · rw [h₁, PerfectMatching.reconnect_val_self hqp] at hij
    exact key 0 1 s01 h₁ hij.symm (insertCrossing_edgePair_inl_self b hqp hqe)
      (insertCrossing_edgePair_inr_one b hqp hqe)
  by_cases h₂ : D.crossing i k = q
  · rw [h₂, PerfectMatching.reconnect_val_right hqp] at hij
    exact key 1 0 s10 h₂ hij.symm (insertCrossing_edgePair_inl_right b hqp hqe)
      (insertCrossing_edgePair_inr_zero b hqp hqe)
  by_cases h₃ : D.crossing i k = D.edgePair.val p
  · rw [h₃, PerfectMatching.reconnect_val_val_self hqp] at hij
    exact key 2 3 s23 h₃ hij.symm (insertCrossing_edgePair_inl_edgePair_self b hqp hqe)
      (insertCrossing_edgePair_inr_three b hqp hqe)
  by_cases h₄ : D.crossing i k = D.edgePair.val q
  · rw [h₄, PerfectMatching.reconnect_val_val_right hqp] at hij
    exact key 3 2 s32 h₄ hij.symm (insertCrossing_edgePair_inl_edgePair_right b hqp hqe)
      (insertCrossing_edgePair_inr_two b hqp hqe)
  -- The arc avoids the new crossing.
  rw [PerfectMatching.reconnect_val_of_ne h₁ h₂ h₃ h₄] at hij
  refine (D.insertCrossing p q b).resolveCrossing_edgePair_val_of_edgePair_val_eq (Fin.last n) b ?_
  rw [insertCrossing_crossing_succAbove_last, insertCrossing_edgePair_inl_of_ne _ h₁ h₂ h₃ h₄,
    hij, insertCrossing_crossing_succAbove_last]

/-- **Resolving an inserted crossing by its own smoothing.** Resolving the crossing inserted
between the arcs ending at `p` and at `q` by the smoothing `b` joins `p` to `q` and the other ends
of the two arcs to each other: it gives `D.reconnect p q`, with its half-edges labelled by their
positions. -/
theorem resolveCrossing_insertCrossing_last_self :
    (D.insertCrossing p q b).resolveCrossing (Fin.last n) b =
      (D.reconnect p q).relabel D.halfEdge.symm (Equiv.refl _) := by
  apply PDCode.ext
  · rw [resolveCrossing_halfEdge, ← reconnect_halfEdge D p q, relabel_halfEdge_symm_halfEdge]
  · rw [← reconnect_halfEdge D p q]
    exact (D.reconnect p q).eq_relabel_edgePair_of_crossing fun _ _ _ _ hij ↦
      D.resolveCrossing_insertCrossing_self_edgePair b hqp hqe
        (by simpa only [crossing_apply, reconnect_halfEdge, reconnect_edgePair] using hij)
  · simp [detachedCircleCount_insertCrossing_last D b hqp hqe]
  · funext i
    simp [Fin.succAbove_last]

/-- An arc of `D.reconnect p (D.edgePair.val q)` is an arc of the resolution of the new crossing
by the smoothing `!b`, which joins slot `0` to slot `3` and slot `1` to slot `2`. -/
private theorem resolveCrossing_insertCrossing_not_edgePair {i j : Fin n} {k l : Fin 4}
    (hij : (D.edgePair.reconnect p (D.edgePair.val q)).val (D.crossing i k) = D.crossing j l) :
    ((D.insertCrossing p q b).resolveCrossing (Fin.last n) (!b)).edgePair.val
      (crossingSlotEquiv n (i, k)) = crossingSlotEquiv n (j, l) := by
  have hpe : D.edgePair.val q ≠ p := fun h => hqe (by rw [← h, D.edgePair.apply_apply])
  have key := D.resolveCrossing_insertCrossing_edgePair_of_slot (p := p) (q := q) b (!b) false
    (by cases b <;> rfl) (i := i) (j := j) (k := k) (l := l)
  have s03 : slotSmoothing false 0 = 3 := by simp [swap_apply_of_ne_of_ne]
  have s30 : slotSmoothing false 3 = 0 := by simp [swap_apply_of_ne_of_ne]
  have s12 : slotSmoothing false 1 = 2 := by simp [swap_apply_of_ne_of_ne]
  have s21 : slotSmoothing false 2 = 1 := by simp [swap_apply_of_ne_of_ne]
  by_cases h₁ : D.crossing i k = p
  · rw [h₁, PerfectMatching.reconnect_val_self hpe] at hij
    exact key 0 3 s03 h₁ hij.symm (insertCrossing_edgePair_inl_self b hqp hqe)
      (insertCrossing_edgePair_inr_three b hqp hqe)
  by_cases h₂ : D.crossing i k = D.edgePair.val q
  · rw [h₂, PerfectMatching.reconnect_val_right hpe] at hij
    exact key 3 0 s30 h₂ hij.symm (insertCrossing_edgePair_inl_edgePair_right b hqp hqe)
      (insertCrossing_edgePair_inr_zero b hqp hqe)
  by_cases h₃ : D.crossing i k = D.edgePair.val p
  · rw [h₃, PerfectMatching.reconnect_val_val_self hpe, D.edgePair.apply_apply] at hij
    exact key 2 1 s21 h₃ hij.symm (insertCrossing_edgePair_inl_edgePair_self b hqp hqe)
      (insertCrossing_edgePair_inr_one b hqp hqe)
  by_cases h₄ : D.crossing i k = q
  · have hq : (D.edgePair.reconnect p (D.edgePair.val q)).val q = D.edgePair.val p := by
      simpa only [D.edgePair.apply_apply] using
        PerfectMatching.reconnect_val_val_right (D := D.edgePair) hpe
    rw [h₄, hq] at hij
    exact key 1 2 s12 h₄ hij.symm (insertCrossing_edgePair_inl_right b hqp hqe)
      (insertCrossing_edgePair_inr_two b hqp hqe)
  -- The arc avoids the new crossing.
  rw [PerfectMatching.reconnect_val_of_ne h₁ h₂ h₃
    (by rwa [D.edgePair.apply_apply])] at hij
  refine (D.insertCrossing p q b).resolveCrossing_edgePair_val_of_edgePair_val_eq (Fin.last n)
    (!b) ?_
  rw [insertCrossing_crossing_succAbove_last, insertCrossing_edgePair_inl_of_ne _ h₁ h₄ h₃ h₂,
    hij, insertCrossing_crossing_succAbove_last]

/-- **Resolving an inserted crossing by the other smoothing.** Resolving the crossing inserted
between the arcs ending at `p` and at `q` by the smoothing `!b` joins `p` to the other end
`D.edgePair.val q` of the second arc and `q` to the other end of the first: it gives
`D.reconnect p (D.edgePair.val q)`, with its half-edges labelled by their positions. -/
theorem resolveCrossing_insertCrossing_last_not :
    (D.insertCrossing p q b).resolveCrossing (Fin.last n) (!b) =
      (D.reconnect p (D.edgePair.val q)).relabel D.halfEdge.symm (Equiv.refl _) := by
  apply PDCode.ext
  · rw [resolveCrossing_halfEdge, ← reconnect_halfEdge D p (D.edgePair.val q),
      relabel_halfEdge_symm_halfEdge]
  · rw [← reconnect_halfEdge D p (D.edgePair.val q)]
    exact (D.reconnect p (D.edgePair.val q)).eq_relabel_edgePair_of_crossing fun _ _ _ _ hij ↦
      D.resolveCrossing_insertCrossing_not_edgePair b hqp hqe
        (by simpa only [crossing_apply, reconnect_halfEdge, reconnect_edgePair] using hij)
  · simp [detachedCircleCount_insertCrossing_last D b hqp hqe]
  · funext i
    simp [Fin.succAbove_last]

/-! ### Identifications of all smoothings -/

namespace ResolutionEquiv

/-- The identification of all smoothings of `D.reconnect p q` with those of the resolution of the
inserted crossing by the smoothing `b`
(`TauCeti.PDCode.resolveCrossing_insertCrossing_last_self`). It keeps the crossings and the
labels of the crossing-free circles, and sends each half-edge to its position. -/
def resolveCrossingInsertCrossingSelf :
    (D.reconnect p q).ResolutionEquiv
      ((D.insertCrossing p q b).resolveCrossing (Fin.last n) b) :=
  (ResolutionEquiv.relabel (D.reconnect p q) D.halfEdge.symm (Equiv.refl _)).trans
    (ofEq (resolveCrossing_insertCrossing_last_self D b hqp hqe).symm)

/-- `resolveCrossingInsertCrossingSelf` keeps the crossings. -/
@[simp]
theorem resolveCrossingInsertCrossingSelf_crossingEquiv :
    (resolveCrossingInsertCrossingSelf D b hqp hqe).crossingEquiv = Equiv.refl _ := by
  simp [resolveCrossingInsertCrossingSelf]

/-- `resolveCrossingInsertCrossingSelf` sends each half-edge to its position. -/
@[simp]
theorem resolveCrossingInsertCrossingSelf_halfEdgeEquiv :
    (resolveCrossingInsertCrossingSelf D b hqp hqe).halfEdgeEquiv = D.halfEdge.symm := by
  simp [resolveCrossingInsertCrossingSelf]

/-- `resolveCrossingInsertCrossingSelf` keeps the labels of the crossing-free circles. -/
@[simp]
theorem resolveCrossingInsertCrossingSelf_crossinglessEquiv_val
    (i : Fin (D.reconnect p q).crossinglessComponentCount) :
    ((resolveCrossingInsertCrossingSelf D b hqp hqe).crossinglessEquiv i : ℕ) = i := by
  simp [resolveCrossingInsertCrossingSelf]

/-- The identification of all smoothings of `D.reconnect p (D.edgePair.val q)` with those of the
resolution of the inserted crossing by the smoothing `!b`
(`TauCeti.PDCode.resolveCrossing_insertCrossing_last_not`). It keeps the crossings and the
labels of the crossing-free circles, and sends each half-edge to its position. -/
def resolveCrossingInsertCrossingNot :
    (D.reconnect p (D.edgePair.val q)).ResolutionEquiv
      ((D.insertCrossing p q b).resolveCrossing (Fin.last n) (!b)) :=
  (ResolutionEquiv.relabel (D.reconnect p (D.edgePair.val q)) D.halfEdge.symm (Equiv.refl _)).trans
    (ofEq (resolveCrossing_insertCrossing_last_not D b hqp hqe).symm)

/-- `resolveCrossingInsertCrossingNot` keeps the crossings. -/
@[simp]
theorem resolveCrossingInsertCrossingNot_crossingEquiv :
    (resolveCrossingInsertCrossingNot D b hqp hqe).crossingEquiv = Equiv.refl _ := by
  simp [resolveCrossingInsertCrossingNot]

/-- `resolveCrossingInsertCrossingNot` sends each half-edge to its position. -/
@[simp]
theorem resolveCrossingInsertCrossingNot_halfEdgeEquiv :
    (resolveCrossingInsertCrossingNot D b hqp hqe).halfEdgeEquiv = D.halfEdge.symm := by
  simp [resolveCrossingInsertCrossingNot]

/-- `resolveCrossingInsertCrossingNot` keeps the labels of the crossing-free circles. -/
@[simp]
theorem resolveCrossingInsertCrossingNot_crossinglessEquiv_val
    (i : Fin (D.reconnect p (D.edgePair.val q)).crossinglessComponentCount) :
    ((resolveCrossingInsertCrossingNot D b hqp hqe).crossinglessEquiv i : ℕ) = i := by
  simp [resolveCrossingInsertCrossingNot]

end ResolutionEquiv

end TauCeti.PDCode
