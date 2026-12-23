/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.InducedBall
public import TauCeti.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Countable

import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Finite observations of rooted graphs

Local convergence compares what is visible within a fixed distance of the root. We keep
the entire induced graph, including edges between vertices at the outermost level. A
second distinguished vertex, useful for mass transport, is visible only once it enters
the ball.

`Model.traceAt` encodes an observation by the least number of any labelled presentation.
By `Model.traceAt_eq_traceAt_iff`, the resulting partition is independent of the numbering.
By `Model.traceAt_restrict`, a single observation determines all the preceding ones.
Thus the cylinders at successive radii refine one another.

For the unmarked neighbourhoods see R. van der Hofstad, *Random Graphs and Complex
Networks*, vol. 2, Definitions 2.1–2.3.
-/

public section

noncomputable section

open SimpleGraph

namespace TauCeti.LocalWeakConvergence

/-- A locally finite simple graph with a distinguished vertex. Only its root component
contributes to observations, so we allow disconnected representatives. -/
@[ext]
structure Model where
  /-- The vertex type of this representative. -/
  V : Type
  /-- The graph before restricting to the component of the root. -/
  G : SimpleGraph V
  /-- The vertex from which distances are measured. -/
  root : V
  /-- Local finiteness without a chosen enumeration of neighbours. -/
  finite : ∀ v, (G.neighborSet v).Finite

/-- A labelled graph on a finite initial segment, with a root and at most one mark. -/
abbrev Piece := Σ n : ℕ, SimpleGraph (Fin n) × Fin n × Option (Fin n)

/-- A fixed injective numbering of all labelled presentations. -/
def Piece.number : Piece ↪ ℕ := (nonempty_embedding_nat Piece).some

namespace Model

variable (M : Model)

/-- Vertices accessible from the root. -/
abbrev Vert := ↥(M.G.connectedComponentMk M.root).supp

/-- A locally finite graph has at most countably many vertices in the root component. -/
instance : Countable M.Vert := by
  apply Set.countable_coe_iff.mpr
  rw [← iUnion_ball_natCast_add_one]
  exact Set.countable_iUnion fun n ↦ by
    simpa only [Nat.cast_add, Nat.cast_one] using (finite_ball M.finite M.root (n + 1)).countable

/-- The root viewed inside its closed radius-`r` ball. -/
abbrev ballRoot (r : ℕ) : M.G.ball M.root (r + 1) :=
  ⟨M.root, mem_ball_self (by simp)⟩

/-- The root in the ball has the same underlying vertex. -/
@[simp]
theorem ballRoot_val (r : ℕ) : (M.ballRoot r).val = M.root := (rfl)

/-- A piece presents the ball if a labelling identifies the induced graphs, matches
the roots and records precisely the mark visible in the ball. -/
def Presents (y : Option M.V) (r : ℕ) (p : Piece) : Prop :=
  ∃ e : p.2.1 ≃g M.G.induce (M.G.ball M.root (r + 1)),
    e p.2.2.1 = M.ballRoot r ∧ ∀ i, p.2.2.2 = some i ↔ y = some (e i).val

/-- The presentation condition in terms of the labelling isomorphism. -/
theorem presents_iff {y : Option M.V} {r : ℕ} {p : Piece} :
    M.Presents y r p ↔ ∃ e : p.2.1 ≃g M.G.induce (M.G.ball M.root (r + 1)),
      e p.2.2.1 = M.ballRoot r ∧ ∀ i, p.2.2.2 = some i ↔ y = some (e i).val :=
  (Iff.rfl)

/-- The observation at radius `r` is the least code of a presentation of the ball. -/
def traceAt (y : Option M.V) (r : ℕ) : ℕ :=
  sInf (Piece.number '' {p | M.Presents y r p})

/-- Compute the observation from all presentations of the ball. -/
theorem traceAt_eq_sInf (y : Option M.V) (r : ℕ) :
    M.traceAt y r = sInf (Piece.number '' {p | M.Presents y r p}) := (rfl)

/-- Every finite ball admits a labelling with the required root and mark. -/
private theorem exists_piece (y : Option M.V) (r : ℕ) :
    {p | M.Presents y r p}.Nonempty := by
  have hfin : (M.G.ball M.root (r + 1)).Finite := by
    simpa only [Nat.cast_add, Nat.cast_one] using finite_ball M.finite M.root (r + 1)
  let := hfin.fintype
  let B := M.G.induce (M.G.ball M.root (r + 1))
  let e := (B.overFinIso rfl).symm
  let f := fun i ↦ some (e i).val
  have hf : Function.Injective f := fun _ _ h ↦ e.injective (Subtype.ext (Option.some.inj h))
  refine ⟨⟨_, B.overFin rfl, e.symm (M.ballRoot r), Function.partialInv f y⟩,
    e, ?_, fun i ↦ ?_⟩
  · exact e.apply_symm_apply _
  · exact (hf.isPartialInv i y).trans eq_comm

/-- The minimum code is attained by a labelled presentation. -/
theorem exists_presentation (y : Option M.V) (r : ℕ) :
    ∃ p, M.Presents y r p ∧ Piece.number p = M.traceAt y r :=
  Nat.sInf_mem (Set.Nonempty.image Piece.number (M.exists_piece y r))

variable {M} {N : Model} {y : Option M.V} {z : Option N.V} {r s : ℕ} {p : Piece}

/-- Every presentation bounds the observation from above. -/
theorem Presents.traceAt_le (hp : M.Presents y r p) : M.traceAt y r ≤ Piece.number p :=
  Nat.sInf_le ⟨p, hp, rfl⟩

/-- Transport a presentation along an isomorphism matching the roots and visible marks. -/
theorem Presents.map (hp : M.Presents y r p)
    (e : M.G.induce (M.G.ball M.root (r + 1)) ≃g N.G.induce (N.G.ball N.root (s + 1)))
    (he : e (M.ballRoot r) = N.ballRoot s)
    (hm : ∀ v, y = some v.val ↔ z = some (e v).val) : N.Presents z s p := by
  obtain ⟨f, hf, hf'⟩ := hp
  exact ⟨f.trans e, by simp [hf, he], fun i ↦ (hf' i).trans (hm (f i))⟩

/-- Equal observations, even at different radii, mean exactly that the induced balls
are isomorphic with matching roots and visible marks. -/
theorem traceAt_eq_traceAt_iff :
    M.traceAt y r = N.traceAt z s ↔
      ∃ e : M.G.induce (M.G.ball M.root (r + 1)) ≃g N.G.induce (N.G.ball N.root (s + 1)),
        e (M.ballRoot r) = N.ballRoot s ∧ ∀ v, y = some v.val ↔ z = some (e v).val := by
  obtain ⟨p, hp, hpr⟩ := M.exists_presentation y r
  obtain ⟨q, hq, hqs⟩ := N.exists_presentation z s
  constructor
  · intro h
    obtain rfl := Piece.number.injective (hpr.trans (h.trans hqs.symm))
    obtain ⟨e, he, hm⟩ := hp
    obtain ⟨f, hf, hn⟩ := hq
    refine ⟨e.symm.trans f, by simp [← he, hf], fun v ↦ ?_⟩
    simpa only [RelIso.apply_symm_apply, RelIso.trans_apply] using
      (hm (e.symm v)).symm.trans (hn (e.symm v))
  · rintro ⟨e, he, hm⟩
    refine le_antisymm ?_ ((hp.map e he hm).traceAt_le.trans_eq hpr)
    have hm' (v) : z = some v.val ↔ y = some (e.symm v).val := by
      simpa using (hm (e.symm v)).symm
    exact (hq.map e.symm (by simp [← he]) hm').traceAt_le.trans_eq hqs

/-- One observation determines every observation at a smaller radius. A mark can
disappear under restriction, but it disappears on both sides simultaneously. -/
theorem traceAt_restrict (hs : s ≤ r) (h : M.traceAt y r = N.traceAt z r) :
    M.traceAt y s = N.traceAt z s := by
  obtain ⟨e, he, hm⟩ := traceAt_eq_traceAt_iff.mp h
  have hsr : (s : ℕ∞) + 1 ≤ r + 1 := by gcongr
  refine traceAt_eq_traceAt_iff.mpr
    ⟨e.restrictBall (by simp) he hsr, Subtype.ext ?_, fun v ↦ ?_⟩
  · rw [Iso.restrictBall_apply_val]
    have hroot : Set.inclusion (ball_mono hsr) (M.ballRoot s) = M.ballRoot r := by
      ext
      simp
    simp [hroot, he]
  · rw [Iso.restrictBall_apply_val]
    exact hm (Set.inclusion (ball_mono hsr) v)

/-- Forgetting the mark is a function of the observation alone. The same function
works at every radius, even for codes realized at several different radii. -/
theorem exists_forgetMark :
    ∃ f : ℕ → ℕ, ∀ (M : Model) (y : Option M.V) (r : ℕ),
      f (M.traceAt y r) = M.traceAt none r := by
  let marked := fun a : Σ M : Model, Option M.V × ℕ ↦ a.1.traceAt a.2.1 a.2.2
  let unmarked := fun a : Σ M : Model, Option M.V × ℕ ↦ a.1.traceAt none a.2.2
  have h : unmarked.FactorsThrough marked := by
    rintro ⟨M, y, r⟩ ⟨N, z, s⟩ he
    obtain ⟨e, he, -⟩ := traceAt_eq_traceAt_iff.mp he
    exact traceAt_eq_traceAt_iff.mpr ⟨e, he, by simp⟩
  exact ⟨Function.extend marked unmarked 0, fun M y r ↦ h.extend_apply _ ⟨M, y, r⟩⟩

/-- Marking a vertex leaves the observation unchanged exactly when it lies outside
the observed ball. This includes vertices in other components. -/
@[simp]
theorem traceAt_some_eq_traceAt_none_iff {w : M.V} :
    M.traceAt (some w) r = M.traceAt none r ↔ w ∉ M.G.ball M.root (r + 1) := by
  rw [traceAt_eq_traceAt_iff]
  constructor
  · rintro ⟨e, -, hm⟩ hw
    exact Option.not_mem_none _ ((hm ⟨w, hw⟩).mp rfl)
  · intro hw
    refine ⟨Iso.refl, rfl, fun v ↦ ?_⟩
    simp [ne_of_mem_of_not_mem v.property hw |>.symm]

/-- At radius zero the only information is whether the root itself is marked.
In particular, all unmarked observations coincide at this radius. -/
@[simp]
theorem traceAt_zero_eq_iff :
    M.traceAt y 0 = N.traceAt z 0 ↔ (y = some M.root ↔ z = some N.root) := by
  rw [traceAt_eq_traceAt_iff]
  constructor
  · rintro ⟨e, he, hm⟩
    simpa only [he, ballRoot_val] using hm (M.ballRoot 0)
  · intro h
    have hsub (L : Model) : Subsingleton (L.G.ball L.root ((0 : ℕ) + 1)) := by
      simp only [Nat.cast_zero, zero_add, ball_one]
      infer_instance
    let := hsub M
    let := hsub N
    let e : M.G.induce (M.G.ball M.root ((0 : ℕ) + 1)) ≃g
        N.G.induce (N.G.ball N.root ((0 : ℕ) + 1)) :=
      { toEquiv := equivOfSubsingletonOfSubsingleton (fun _ ↦ N.ballRoot 0) (fun _ ↦ M.ballRoot 0)
        map_rel_iff' := by
          intro a b
          rw [Subsingleton.elim a b]
          simp }
    refine ⟨e, Subsingleton.elim _ _, fun v ↦ ?_⟩
    rw [Subsingleton.elim (e v) (N.ballRoot 0), Subsingleton.elim v (M.ballRoot 0)]
    simpa only [ballRoot_val] using h

end Model

/-! ## Examples -/

-- An isomorphism to the triangle would make the two endpoints adjacent.
example :
    let P : Model := ⟨Fin 3, pathGraph 3, 1, fun _ ↦ Set.toFinite _⟩
    let T : Model := ⟨Fin 3, ⊤, 0, fun _ ↦ Set.toFinite _⟩
    P.traceAt none 1 ≠ T.traceAt none 1 := by
  intro P T h
  obtain ⟨e, -, -⟩ := Model.traceAt_eq_traceAt_iff.mp h
  let a : P.G.ball P.root ((1 : ℕ) + 1) := ⟨0, by
    simp [P, one_add_one_eq_two, pathGraph_adj]⟩
  let b : P.G.ball P.root ((1 : ℕ) + 1) := ⟨2, by
    simp [P, one_add_one_eq_two, pathGraph_adj]⟩
  have hab : a ≠ b := fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (congrArg Subtype.val h)
  have hadj : (P.G.induce _).Adj a b := by
    apply e.map_adj_iff.mp
    rw [induce_adj, top_adj]
    exact fun he ↦ hab (e.injective (Subtype.ext he))
  simp [P, a, b, pathGraph_adj] at hadj

-- In the two-vertex graph with one edge the opposite mark first appears at radius one.
example :
    let E : Model := ⟨Fin 2, ⊤, 0, fun _ ↦ Set.toFinite _⟩
    E.traceAt (some 1) 0 = E.traceAt none 0 ∧ E.traceAt (some 1) 1 ≠ E.traceAt none 1 := by
  intro E
  constructor
  · simp [E]
  · rw [Ne, Model.traceAt_some_eq_traceAt_none_iff]
    simp [E, one_add_one_eq_two]

end TauCeti.LocalWeakConvergence
