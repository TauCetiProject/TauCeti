/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.ClaspInsertion.Basic
public import TauCeti.KnotTheory.PDCode.CrossingInsertion.Basic
public import TauCeti.KnotTheory.PDCode.Reidemeister.One.Basic
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Transport
public import TauCeti.KnotTheory.PDCode.VertexResolution

/-!
# Resolving the second crossing of a clasp

The clasp `TauCeti.PDCode.insertClasp D p q b hqp hqe` routes the arc `P` of `D` ending at `p` and
the arc `Q` ending at `q` through two new crossings: the first, `(Fin.last n).castSucc`, is joined
to `p` and `q`, and the second, `Fin.last (n + 1)`, to the other ends `D.edgePair.val p` and
`D.edgePair.val q`; two short arcs join the first crossing to the second. Resolving the second
crossing (`TauCeti.PDCode.resolveCrossing`) leaves a code with one new crossing, and both
resolutions are codes already studied:

* the smoothing `b` continues each short arc to the far end of the *other* cut arc, so the first
  crossing becomes a crossing inserted (`TauCeti.PDCode.insertCrossing`) between the arcs at `p`
  and at `q` of the reconnection `D.reconnect p (D.edgePair.val q)`;
* the smoothing `!b` joins the two short arcs into a loop at the first crossing and the far ends
  of the cut arcs to each other, so the first crossing becomes a kink
  (`TauCeti.PDCode.reidemeisterOne`) on the arc from `p` to `q` of the reconnection
  `D.reconnect p q`.

No circle is detached, since no arc joins two slots of the second crossing. As for the other
vertex resolutions, the half-edges of a resolution are labelled by their positions, so the
equalities are with relabellings along the inverse half-edge labellings.

Resolving the remaining crossing as well (`TauCeti.PDCode.resolveCrossing_insertCrossing_last_self`,
`TauCeti.PDCode.resolveCrossing_reidemeisterOne_last_self` and their companions) gives the four
smoothings of the clasp: the two resolutions of the inserted crossing are reconnections of
`D.reconnect p (D.edgePair.val q)` that rejoin the four ends into `D` itself and into
`D.reconnect p q`, and the two resolutions of the kink are `D.reconnect p q` with and without one
extra crossing-free circle. These are the four vertices of the square of resolutions in Bar-Natan's
cancellation argument for the invariance of the Khovanov complex under the second Reidemeister
move.

## Main definitions

* `TauCeti.PDCode.ResolutionEquiv.resolveCrossingInsertClaspSelf`,
  `TauCeti.PDCode.ResolutionEquiv.resolveCrossingInsertClaspNot`: the corresponding
  identifications of all smoothings.

## Main results

* `TauCeti.PDCode.detachedCircleCount_insertClasp_last`: no circle is detached.
* `TauCeti.PDCode.resolveCrossing_insertClasp_last_self`,
  `TauCeti.PDCode.resolveCrossing_insertClasp_last_not`: the two resolutions of the second
  crossing of the clasp.

## References

* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*,
  Algebr. Geom. Topol. 2 (2002), §3.5 (the second Reidemeister move).
-/

public section

namespace TauCeti.PDCode

open Equiv

variable {n : ℕ} (D : PDCode n) {p q : Fin (4 * n)} (b : Bool) (hqp : q ≠ p)
  (hqe : q ≠ D.edgePair.val p)

/-- The smoothing pattern of the second clasp crossing: the over-pair indicator `!b` makes the
smoothing `t` join slot `0` to slot `1` exactly when `t ≠ b`. -/
private theorem insertClasp_smoothing_last (t : Bool) :
    (bif t then (D.insertClasp p q b hqp hqe).overPair (Fin.last (n + 1))
      else !(D.insertClasp p q b hqp hqe).overPair (Fin.last (n + 1))) = (t != b) := by
  cases t <;> cases b <;> simp

/-- The slots of the second clasp crossing are the last four half-edges. -/
private theorem insertClasp_crossing_last_slot (m : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) m =
      halfEdgeSuccEquiv (n + 1) (.inr m) := by
  simp [crossing_apply]

/-- The crossings of the clasp other than the second one carry the half-edges of any code `X` with
one crossing more than `D` that keeps the half-edges of `D` at its first `n` crossings and puts its
new crossing last, such as a crossing insertion or a kink on a reconnection of `D`. -/
private theorem insertClasp_crossing_succAbove_last {X : PDCode (n + 1)}
    (hold : ∀ i k, X.crossing i.castSucc k = halfEdgeSuccEquiv n (.inl (D.crossing i k)))
    (hnew : ∀ k, X.crossing (Fin.last n) k = halfEdgeSuccEquiv n (.inr k))
    (i : Fin (n + 1)) (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing ((Fin.last (n + 1)).succAbove i) k =
      halfEdgeSuccEquiv (n + 1) (.inl (X.crossing i k)) := by
  rw [Fin.succAbove_last]
  induction i using Fin.lastCases with
  | last =>
    rw [hnew, crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last,
      insertClasp_crossing_castSucc_last]
  | cast i =>
    rw [hold, crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_castSucc,
      insertClasp_crossing_castSucc_castSucc, crossing_apply]

/-- The arcs of a resolution of the second clasp crossing are those of a code `X` as in
`insertClasp_crossing_succAbove_last`, once every arc of `X` either is an arc of the clasp or
runs, in the clasp, into a slot `m` of the second crossing and on through the smoothing `t`. -/
private theorem resolveCrossing_insertClasp_last_edgePair {X : PDCode (n + 1)}
    (hold : ∀ i k, X.crossing i.castSucc k = halfEdgeSuccEquiv n (.inl (D.crossing i k)))
    (hnew : ∀ k, X.crossing (Fin.last n) k = halfEdgeSuccEquiv n (.inr k)) (t : Bool)
    {s : Bool} (hs : (t != b) = s)
    (H : ∀ y : Fin (4 * n) ⊕ Fin 4,
      (D.insertClasp p q b hqp hqe).edgePair.val
          (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n y))) =
        halfEdgeSuccEquiv (n + 1) (.inl (X.edgePair.val (halfEdgeSuccEquiv n y))) ∨
      ∃ m : Fin 4, (D.insertClasp p q b hqp hqe).edgePair.val
          (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n y))) =
            halfEdgeSuccEquiv (n + 1) (.inr m) ∧
        (D.insertClasp p q b hqp hqe).edgePair.val
            (halfEdgeSuccEquiv (n + 1) (.inr (slotSmoothing s m))) =
          halfEdgeSuccEquiv (n + 1) (.inl (X.edgePair.val (halfEdgeSuccEquiv n y)))) :
    ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) t).edgePair =
      (X.relabel X.halfEdge.symm (Equiv.refl _)).edgePair := by
  refine X.eq_relabel_edgePair_of_crossing fun i j k l hij => ?_
  have hc := D.insertClasp_crossing_succAbove_last b hqp hqe hold hnew
  obtain ⟨y, hy⟩ := (halfEdgeSuccEquiv n).surjective (X.crossing i k)
  rcases H y with h | ⟨m, h₁, h₂⟩
  · refine resolveCrossing_edgePair_val_of_edgePair_val_eq _ _ _ ?_
    rw [hc, hc, ← hy, h, hy, hij]
  · refine resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing _ _ _ (m := m) ?_ ?_
    · rw [hc, ← hy, h₁, insertClasp_crossing_last_slot]
    · rw [insertClasp_smoothing_last, hs, insertClasp_crossing_last_slot, h₂, hy, hij, hc]

include hqp hqe

/-- **No circle is detached from the second crossing of a clasp**: none of its four arcs returns
to it. -/
theorem detachedCircleCount_insertClasp_last (t : Bool) :
    (D.insertClasp p q b hqp hqe).detachedCircleCount (Fin.last (n + 1)) t = 0 := by
  refine detachedCircleCount_eq_zero _ _ _ fun k l => ?_
  rw [insertClasp_crossing_last_slot, insertClasp_crossing_last_slot]
  fin_cases k <;> simp

/-- Every arc of the crossing inserted into `D.reconnect p (D.edgePair.val q)` is an arc of the
clasp, or runs into the second clasp crossing and on through its smoothing `b`. -/
private theorem insertClasp_edgePair_resolve_self (y : Fin (4 * n) ⊕ Fin 4) :
    (D.insertClasp p q b hqp hqe).edgePair.val
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n y))) =
      halfEdgeSuccEquiv (n + 1) (.inl
        (((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).edgePair.val
          (halfEdgeSuccEquiv n y))) ∨
    ∃ m : Fin 4, (D.insertClasp p q b hqp hqe).edgePair.val
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n y))) =
          halfEdgeSuccEquiv (n + 1) (.inr m) ∧
      (D.insertClasp p q b hqp hqe).edgePair.val
          (halfEdgeSuccEquiv (n + 1) (.inr (slotSmoothing false m))) =
        halfEdgeSuccEquiv (n + 1) (.inl
          (((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).edgePair.val
            (halfEdgeSuccEquiv n y))) := by
  have hqe' : D.edgePair.val q ≠ p := fun h => hqe (by rw [← h, D.edgePair.apply_apply])
  have hpE : (D.reconnect p (D.edgePair.val q)).edgePair.val p = D.edgePair.val q := by
    rw [reconnect_edgePair, PerfectMatching.reconnect_val_self hqe']
  have hqE : (D.reconnect p (D.edgePair.val q)).edgePair.val q = D.edgePair.val p := by
    simpa only [reconnect_edgePair, D.edgePair.apply_apply] using
      PerfectMatching.reconnect_val_val_right (D := D.edgePair) hqe'
  have hqE' : q ≠ (D.reconnect p (D.edgePair.val q)).edgePair.val p := by
    rw [hpE]
    exact (D.edgePair.apply_ne q).symm
  -- The arcs of the inserted crossing at the four ends of the two cut arcs.
  have h₀ := insertCrossing_edgePair_inr_zero b hqp hqE'
  have h₁ := insertCrossing_edgePair_inr_one b hqp hqE'
  have h₂ := insertCrossing_edgePair_inr_two b hqp hqE'
  have h₃ := insertCrossing_edgePair_inr_three b hqp hqE'
  have hp := insertCrossing_edgePair_inl_self b hqp hqE'
  have hq := insertCrossing_edgePair_inl_right b hqp hqE'
  have heq := insertCrossing_edgePair_inl_edgePair_self b hqp hqE'
  have hep := insertCrossing_edgePair_inl_edgePair_right b hqp hqE'
  rw [hpE] at h₂ heq
  rw [hqE] at h₃ hep
  rcases y with x | k
  · -- An old half-edge: the four ends of the cut arcs, and the arcs avoiding them.
    by_cases hxp : x = p
    · subst x
      exact .inl (by rw [insertClasp_edgePair_inl_inl_self, hp])
    by_cases hxq : x = q
    · subst x
      exact .inl (by rw [insertClasp_edgePair_inl_inl_right, hq])
    by_cases hxe : x = D.edgePair.val q
    · subst x
      exact .inr ⟨2, insertClasp_edgePair_inl_inl_apply_right .., by
        simp [heq, swap_apply_of_ne_of_ne]⟩
    by_cases hxe' : x = D.edgePair.val p
    · subst x
      exact .inr ⟨3, insertClasp_edgePair_inl_inl_apply_self .., by
        simp [hep, swap_apply_of_ne_of_ne]⟩
    refine .inl ?_
    rw [insertClasp_edgePair_inl_inl_of_ne D p q b hqp hqe hxp hxe' hxq hxe,
      insertCrossing_edgePair_inl_of_ne _ hxp hxq (by rwa [hpE]) (by rwa [hqE]),
      reconnect_edgePair, PerfectMatching.reconnect_val_of_ne hxp hxe hxe'
        (by rwa [D.edgePair.apply_apply])]
  · -- A slot of the first clasp crossing.
    fin_cases k
    · exact .inl (by simp [h₀])
    · exact .inl (by simp [h₁])
    · exact .inr ⟨1, insertClasp_edgePair_inl_inr_two .., by
        simp [h₂, swap_apply_of_ne_of_ne]⟩
    · exact .inr ⟨0, insertClasp_edgePair_inl_inr_three .., by
        simp [h₃, swap_apply_of_ne_of_ne]⟩

/-- **Resolving the second crossing of a clasp across.** Resolving the second crossing of the
clasp inserted between the arcs ending at `p` and at `q` by the smoothing `b` continues each short
arc of the clasp to the far end of the other cut arc. The first crossing remains, as a crossing
inserted between the arcs at `p` and at `q` of `D.reconnect p (D.edgePair.val q)`, with the same
over-strand; the half-edges are labelled by their positions. -/
theorem resolveCrossing_insertClasp_last_self :
    (D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) b =
      ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).relabel
        ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).halfEdge.symm
        (Equiv.refl _) := by
  apply PDCode.ext
  · rw [resolveCrossing_halfEdge, relabel_halfEdge_symm_halfEdge]
  · exact D.resolveCrossing_insertClasp_last_edgePair b hqp hqe
      (fun _ _ => by simp [crossing_apply]) (fun _ => by simp [crossing_apply]) b
      (by cases b <;> rfl) (D.insertClasp_edgePair_resolve_self b hqp hqe)
  · simp [detachedCircleCount_insertClasp_last D b hqp hqe]
  · funext i
    induction i using Fin.lastCases <;> simp [Fin.succAbove_last]

/-- Every arc of the kink on `D.reconnect p q` is an arc of the clasp, or runs into the second
clasp crossing and on through its smoothing `!b`. -/
private theorem insertClasp_edgePair_resolve_not (y : Fin (4 * n) ⊕ Fin 4) :
    (D.insertClasp p q b hqp hqe).edgePair.val
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n y))) =
      halfEdgeSuccEquiv (n + 1) (.inl
        (((D.reconnect p q).reidemeisterOne p b).edgePair.val (halfEdgeSuccEquiv n y))) ∨
    ∃ m : Fin 4, (D.insertClasp p q b hqp hqe).edgePair.val
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n y))) =
          halfEdgeSuccEquiv (n + 1) (.inr m) ∧
      (D.insertClasp p q b hqp hqe).edgePair.val
          (halfEdgeSuccEquiv (n + 1) (.inr (slotSmoothing true m))) =
        halfEdgeSuccEquiv (n + 1) (.inl
          (((D.reconnect p q).reidemeisterOne p b).edgePair.val (halfEdgeSuccEquiv n y))) := by
  have hqe' : D.edgePair.val q ≠ p := fun h => hqe (by rw [← h, D.edgePair.apply_apply])
  have hpE : (D.reconnect p q).edgePair.val p = q := by
    rw [reconnect_edgePair, PerfectMatching.reconnect_val_self hqp]
  have hePE : (D.reconnect p q).edgePair.val (D.edgePair.val p) = D.edgePair.val q := by
    rw [reconnect_edgePair, PerfectMatching.reconnect_val_val_self hqp]
  have heQE : (D.reconnect p q).edgePair.val (D.edgePair.val q) = D.edgePair.val p := by
    rw [reconnect_edgePair, PerfectMatching.reconnect_val_val_right hqp]
  -- The arcs of the kink at the two ends of its arc, and the arc from `D.edgePair.val p` to
  -- `D.edgePair.val q` of the reconnection.
  have hq := reidemeisterOne_edgePair_inl_edgePair (D.reconnect p q) p b
  have h₁ := reidemeisterOne_edgePair_inr_one (D.reconnect p q) p b
  rw [hpE] at hq h₁
  have hep : ((D.reconnect p q).reidemeisterOne p b).edgePair.val
      (halfEdgeSuccEquiv n (.inl (D.edgePair.val p))) =
        halfEdgeSuccEquiv n (.inl (D.edgePair.val q)) := by
    rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ (D.edgePair.apply_ne p)
      (by rw [hpE]; exact hqe.symm), hePE]
  have heq : ((D.reconnect p q).reidemeisterOne p b).edgePair.val
      (halfEdgeSuccEquiv n (.inl (D.edgePair.val q))) =
        halfEdgeSuccEquiv n (.inl (D.edgePair.val p)) := by
    rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ hqe' (by rw [hpE]; exact D.edgePair.apply_ne q),
      heQE]
  rcases y with x | k
  · -- An old half-edge: the four ends of the cut arcs, and the arcs avoiding them.
    by_cases hxp : x = p
    · subst x
      exact .inl (by rw [insertClasp_edgePair_inl_inl_self, reidemeisterOne_edgePair_inl_self])
    by_cases hxq : x = q
    · subst x
      exact .inl (by rw [insertClasp_edgePair_inl_inl_right, hq])
    by_cases hxe : x = D.edgePair.val p
    · subst x
      exact .inr ⟨3, insertClasp_edgePair_inl_inl_apply_self .., by
        simp [hep, swap_apply_of_ne_of_ne]⟩
    by_cases hxe' : x = D.edgePair.val q
    · subst x
      exact .inr ⟨2, insertClasp_edgePair_inl_inl_apply_right .., by
        simp [heq, swap_apply_of_ne_of_ne]⟩
    refine .inl ?_
    rw [insertClasp_edgePair_inl_inl_of_ne D p q b hqp hqe hxp hxe hxq hxe',
      reidemeisterOne_edgePair_inl_of_ne _ _ _ hxp (by rwa [hpE]), reconnect_edgePair,
      PerfectMatching.reconnect_val_of_ne hxp hxq hxe hxe']
  · -- A slot of the first clasp crossing.
    fin_cases k
    · exact .inl (by simp)
    · exact .inl (by simp [h₁])
    · exact .inr ⟨1, insertClasp_edgePair_inl_inr_two .., by simp [swap_apply_of_ne_of_ne]⟩
    · exact .inr ⟨0, insertClasp_edgePair_inl_inr_three .., by simp [swap_apply_of_ne_of_ne]⟩

/-- **Resolving the second crossing of a clasp along it.** Resolving the second crossing of the
clasp inserted between the arcs ending at `p` and at `q` by the smoothing `!b` joins the two short
arcs of the clasp into a loop and the far ends of the two cut arcs to each other. The first
crossing remains, as a kink on the arc from `p` to `q` of `D.reconnect p q`, with the same
over-strand; the half-edges are labelled by their positions. -/
theorem resolveCrossing_insertClasp_last_not :
    (D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) (!b) =
      ((D.reconnect p q).reidemeisterOne p b).relabel
        ((D.reconnect p q).reidemeisterOne p b).halfEdge.symm (Equiv.refl _) := by
  apply PDCode.ext
  · rw [resolveCrossing_halfEdge, relabel_halfEdge_symm_halfEdge]
  · exact D.resolveCrossing_insertClasp_last_edgePair b hqp hqe
      (fun _ _ => by simp [crossing_apply]) (fun _ => by simp [crossing_apply]) (!b)
      (by cases b <;> rfl) (D.insertClasp_edgePair_resolve_not b hqp hqe)
  · simp [detachedCircleCount_insertClasp_last D b hqp hqe]
  · funext i
    induction i using Fin.lastCases <;> simp [Fin.succAbove_last]

/-! ### Identifications of all smoothings -/

namespace ResolutionEquiv

/-- The identification of all smoothings of the crossing inserted into
`D.reconnect p (D.edgePair.val q)` with those of the resolution of the second clasp crossing by
the smoothing `b` (`TauCeti.PDCode.resolveCrossing_insertClasp_last_self`). It keeps the crossings
and the labels of the crossing-free circles, and sends each half-edge to its position. -/
def resolveCrossingInsertClaspSelf :
    ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).ResolutionEquiv
      ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) b) :=
  (ResolutionEquiv.relabel _
      ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).halfEdge.symm (Equiv.refl _)).trans
    (ofEq (resolveCrossing_insertClasp_last_self D b hqp hqe).symm)

/-- `resolveCrossingInsertClaspSelf` keeps the crossings. -/
@[simp]
theorem resolveCrossingInsertClaspSelf_crossingEquiv :
    (resolveCrossingInsertClaspSelf D b hqp hqe).crossingEquiv = Equiv.refl _ := by
  simp [resolveCrossingInsertClaspSelf]

/-- `resolveCrossingInsertClaspSelf` sends each half-edge to its position. -/
@[simp]
theorem resolveCrossingInsertClaspSelf_halfEdgeEquiv :
    (resolveCrossingInsertClaspSelf D b hqp hqe).halfEdgeEquiv =
      ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).halfEdge.symm := by
  simp [resolveCrossingInsertClaspSelf]

/-- `resolveCrossingInsertClaspSelf` keeps the labels of the crossing-free circles. -/
@[simp]
theorem resolveCrossingInsertClaspSelf_crossinglessEquiv_val
    (i : Fin ((D.reconnect p (D.edgePair.val q)).insertCrossing p q b).crossinglessComponentCount) :
    ((resolveCrossingInsertClaspSelf D b hqp hqe).crossinglessEquiv i : ℕ) = i := by
  simp [resolveCrossingInsertClaspSelf]

/-- The identification of all smoothings of the kink on `D.reconnect p q` with those of the
resolution of the second clasp crossing by the smoothing `!b`
(`TauCeti.PDCode.resolveCrossing_insertClasp_last_not`). It keeps the crossings and the labels of
the crossing-free circles, and sends each half-edge to its position. -/
def resolveCrossingInsertClaspNot :
    ((D.reconnect p q).reidemeisterOne p b).ResolutionEquiv
      ((D.insertClasp p q b hqp hqe).resolveCrossing (Fin.last (n + 1)) (!b)) :=
  (ResolutionEquiv.relabel _ ((D.reconnect p q).reidemeisterOne p b).halfEdge.symm
      (Equiv.refl _)).trans
    (ofEq (resolveCrossing_insertClasp_last_not D b hqp hqe).symm)

/-- `resolveCrossingInsertClaspNot` keeps the crossings. -/
@[simp]
theorem resolveCrossingInsertClaspNot_crossingEquiv :
    (resolveCrossingInsertClaspNot D b hqp hqe).crossingEquiv = Equiv.refl _ := by
  simp [resolveCrossingInsertClaspNot]

/-- `resolveCrossingInsertClaspNot` sends each half-edge to its position. -/
@[simp]
theorem resolveCrossingInsertClaspNot_halfEdgeEquiv :
    (resolveCrossingInsertClaspNot D b hqp hqe).halfEdgeEquiv =
      ((D.reconnect p q).reidemeisterOne p b).halfEdge.symm := by
  simp [resolveCrossingInsertClaspNot]

/-- `resolveCrossingInsertClaspNot` keeps the labels of the crossing-free circles. -/
@[simp]
theorem resolveCrossingInsertClaspNot_crossinglessEquiv_val
    (i : Fin ((D.reconnect p q).reidemeisterOne p b).crossinglessComponentCount) :
    ((resolveCrossingInsertClaspNot D b hqp hqe).crossinglessEquiv i : ℕ) = i := by
  simp [resolveCrossingInsertClaspNot]

end ResolutionEquiv

end TauCeti.PDCode
