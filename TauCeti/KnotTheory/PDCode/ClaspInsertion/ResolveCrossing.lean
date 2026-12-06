/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.ClaspInsertion.Basic
public import TauCeti.KnotTheory.PDCode.Reidemeister.One.Basic
public import TauCeti.KnotTheory.PDCode.VertexResolution

/-!
# Resolving the second crossing of a clasp along its loop

Let `D' = D.insertClasp p q b hqp hqe` be the code obtained from `D` by inserting a clasp between
the arc ending at `p` and the distinct arc ending at `q`. Its last crossing `Fin.last (n + 1)` is
joined to the first new crossing by the two short arcs of the clasp, at its slots `0` and `1`, and
to the other ends of the two cut arcs at its slots `2` and `3`.

The smoothing `!b` of the last crossing joins slot `0` to slot `1` and slot `2` to slot `3`. It
closes the two short arcs into a loop at the first new crossing and joins the other ends of the
two cut arcs to each other. What is left is a kink (`TauCeti.PDCode.reidemeisterOne`) on the arc
from `p` to `q` of the reconnected code `D.reconnect p q`, with the same over-pair indicator `b`.
No circle is detached.

This is one of the two resolutions needed to compare Khovanov complexes across the second
Reidemeister move: by the first move, the complex of the kink is that of `D.reconnect p q` up to
homotopy and shift.

## Main results

* `TauCeti.PDCode.detachedCircleCount_insertClasp_last_not`: no circle is detached.
* `TauCeti.PDCode.resolveCrossing_insertClasp_last_not`: the resolution is a kink on
  `D.reconnect p q`.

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

private theorem insertClasp_smoothing_last_not :
    (bif !b then (D.insertClasp p q b hqp hqe).overPair (Fin.last (n + 1))
      else !(D.insertClasp p q b hqp hqe).overPair (Fin.last (n + 1))) = true := by
  cases b <;> simp

/-- The crossings of the clasp code other than the last one carry the half-edges of the kink on
the reconnected code. -/
private theorem insertClasp_crossing_castSucc (i : Fin (n + 1)) (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing ((Fin.last (n + 1)).succAbove i) k =
      halfEdgeSuccEquiv (n + 1) (.inl (((D.reconnect p q).reidemeisterOne p b).crossing i k)) := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

private theorem insertClasp_crossing_last' (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) k =
      halfEdgeSuccEquiv (n + 1) (.inr k) := by
  simp

/-- **No circle is detached** by the smoothing `!b` of the second crossing of a clasp. -/
theorem detachedCircleCount_insertClasp_last_not :
    (D.insertClasp p q b hqp hqe).detachedCircleCount (Fin.last (n + 1)) (!b) = 0 := by
  refine detachedCircleCount_eq_zero _ _ _ fun k l => ?_
  rw [insertClasp_crossing_last', insertClasp_crossing_last']
  fin_cases k <;> simp

/-- An arc of the clasp code between two crossings other than the last one is an arc of the
resolution of the last crossing. -/
private theorem resolveCrossing_insertClasp_edgePair_of_direct {i j : Fin (n + 1)} {k l : Fin 4}
    {z w : Fin (4 * (n + 1))} (hz : ((D.reconnect p q).reidemeisterOne p b).crossing i k = z)
    (hw : ((D.reconnect p q).reidemeisterOne p b).crossing j l = w)
    (h : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inl z)) =
      halfEdgeSuccEquiv (n + 1) (.inl w)) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) (!b)).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) := by
  refine resolveCrossing_edgePair_val_of_edgePair_val_eq _ _ _ ?_
  rw [insertClasp_crossing_castSucc, hz, h, insertClasp_crossing_castSucc, hw]

/-- An arc of the clasp code into slot `m` of the last crossing, continued through the smoothing
`!b` out of the slot `m'` paired with `m`, is an arc of the resolution of the last crossing. -/
private theorem resolveCrossing_insertClasp_edgePair_of_slot {i j : Fin (n + 1)} {k l : Fin 4}
    {z w : Fin (4 * (n + 1))} (m m' : Fin 4) (hm : slotSmoothing true m = m')
    (hz : ((D.reconnect p q).reidemeisterOne p b).crossing i k = z)
    (hw : ((D.reconnect p q).reidemeisterOne p b).crossing j l = w)
    (h₁ : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inl z)) =
      halfEdgeSuccEquiv (n + 1) (.inr m))
    (h₂ : (D.insertClasp p q b hqp hqe).edgePair.val (halfEdgeSuccEquiv (n + 1) (.inr m')) =
      halfEdgeSuccEquiv (n + 1) (.inl w)) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) (!b)).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) := by
  refine resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing _ _ _ (m := m)
    (by rw [insertClasp_crossing_castSucc, hz, h₁, insertClasp_crossing_last']) ?_
  rw [insertClasp_smoothing_last_not, hm, insertClasp_crossing_last', h₂,
    insertClasp_crossing_castSucc, hw]

/-- An arc of the kink on the reconnected code is an arc of the resolution of the last crossing of
the clasp by the smoothing `!b`. -/
private theorem resolveCrossing_insertClasp_not_edgePair {i j : Fin (n + 1)} {k l : Fin 4}
    (hij : ((D.reconnect p q).reidemeisterOne p b).edgePair.val
        (((D.reconnect p q).reidemeisterOne p b).crossing i k) =
      ((D.reconnect p q).reidemeisterOne p b).crossing j l) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) (!b)).edgePair.val
      (crossingSlotEquiv (n + 1) (i, k)) = crossingSlotEquiv (n + 1) (j, l) := by
  have s01 : slotSmoothing true 0 = 1 := by simp [swap_apply_of_ne_of_ne]
  have s10 : slotSmoothing true 1 = 0 := by simp [swap_apply_of_ne_of_ne]
  have s23 : slotSmoothing true 2 = 3 := by simp [swap_apply_of_ne_of_ne]
  have s32 : slotSmoothing true 3 = 2 := by simp [swap_apply_of_ne_of_ne]
  have hEp : (D.reconnect p q).edgePair.val p = q := by
    rw [reconnect_edgePair, PerfectMatching.reconnect_val_self hqp]
  have direct {z w : Fin (4 * (n + 1))} :=
    D.resolveCrossing_insertClasp_edgePair_of_direct p q b hqp hqe
      (i := i) (j := j) (k := k) (l := l) (z := z) (w := w)
  have slot {z w : Fin (4 * (n + 1))} :=
    D.resolveCrossing_insertClasp_edgePair_of_slot p q b hqp hqe
      (i := i) (j := j) (k := k) (l := l) (z := z) (w := w)
  obtain ⟨x | s, hz⟩ := (halfEdgeSuccEquiv n).surjective
    (((D.reconnect p q).reidemeisterOne p b).crossing i k)
  · rw [← hz] at hij
    by_cases h₁ : x = p
    · subst h₁
      rw [reidemeisterOne_edgePair_inl_self] at hij
      exact direct hz.symm hij.symm (insertClasp_edgePair_inl_inl_self ..)
    by_cases h₂ : x = q
    · have hq : ((D.reconnect p q).reidemeisterOne p b).edgePair.val
          (halfEdgeSuccEquiv n (.inl q)) = halfEdgeSuccEquiv n (.inr 1) := by
        simpa only [hEp] using reidemeisterOne_edgePair_inl_edgePair (D.reconnect p q) p b
      rw [h₂, hq] at hij
      exact direct (by rw [← hz, h₂]) hij.symm (insertClasp_edgePair_inl_inl_right ..)
    rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ h₁ (by rwa [hEp])] at hij
    by_cases h₃ : x = D.edgePair.val p
    · subst h₃
      rw [reconnect_edgePair, PerfectMatching.reconnect_val_val_self hqp] at hij
      exact slot 3 2 s32 hz.symm hij.symm (insertClasp_edgePair_inl_inl_apply_self ..)
        (insertClasp_edgePair_inr_two ..)
    by_cases h₄ : x = D.edgePair.val q
    · subst h₄
      rw [reconnect_edgePair, PerfectMatching.reconnect_val_val_right hqp] at hij
      exact slot 2 3 s23 hz.symm hij.symm (insertClasp_edgePair_inl_inl_apply_right ..)
        (insertClasp_edgePair_inr_three ..)
    rw [reconnect_edgePair, PerfectMatching.reconnect_val_of_ne h₁ h₂ h₃ h₄] at hij
    exact direct hz.symm hij.symm (insertClasp_edgePair_inl_inl_of_ne _ _ _ _ _ _ h₁ h₃ h₂ h₄)
  · rw [← hz] at hij
    obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
    · rw [reidemeisterOne_edgePair_inr_zero] at hij
      exact direct hz.symm hij.symm (insertClasp_edgePair_inl_inr_zero ..)
    · rw [reidemeisterOne_edgePair_inr_one, hEp] at hij
      exact direct hz.symm hij.symm (insertClasp_edgePair_inl_inr_one ..)
    · rw [reidemeisterOne_edgePair_inr_two] at hij
      exact slot 1 0 s10 hz.symm hij.symm (insertClasp_edgePair_inl_inr_two ..)
        (insertClasp_edgePair_inr_zero ..)
    · rw [reidemeisterOne_edgePair_inr_three] at hij
      exact slot 0 1 s01 hz.symm hij.symm (insertClasp_edgePair_inl_inr_three ..)
        (insertClasp_edgePair_inr_one ..)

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
  · exact eq_relabel_edgePair_of_crossing _ fun _ _ _ _ hij ↦
      D.resolveCrossing_insertClasp_not_edgePair p q b hqp hqe hij
  · simp [detachedCircleCount_insertClasp_last_not]
  · funext i
    induction i using Fin.lastCases with
    | last => simp [Fin.succAbove_last]
    | cast i => simp [Fin.succAbove_last]

end TauCeti.PDCode
