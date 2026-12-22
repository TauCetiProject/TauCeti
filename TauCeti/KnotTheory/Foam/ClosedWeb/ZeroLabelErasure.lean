/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Data.PNat.Basic
public import TauCeti.KnotTheory.Foam.ClosedWeb.Labeled
import TauCeti.Logic.Equiv.Sum
import TauCeti.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Zero-label erasure on closed webs

Deleting zero-labelled edges leaves only trivalent, bivalent and isolated vertices. The
trivalent vertices survive, and each bivalent vertex joins its positive incoming and outgoing
edges, which have equal labels. The resulting paths give interval edges. Components with no
surviving endpoint give vertex-free circles, in addition to the original positive circles.

`LabeledClosedWeb.eraseZeroLabels` packages the resulting positive web with the original
cyclic slots at every surviving vertex. Its isomorphisms for disjoint union and reversal
identify the erasure of a whole closed boundary with the erasures of its constituent webs.
Their circle maps distinguish original positive circles from circles created by smoothing.
The construction is noncomputable for the finite carriers of `ClosedWeb`.

The smoothing rule is the web part of Robert–Wagner, *A closed formula for the evaluation
of sl(N)-foams*, arXiv:1702.04140v3, Lemma 3.22. The construction uses directed edge
occurrences of `ClosedWeb`, so interval loops and parallel edges are allowed.
-/

public section

namespace TauCeti.LabeledClosedWeb

open Relation

universe u v

variable (W : LabeledClosedWeb.{u} ℕ)

/-- The vertices that survive zero-label erasure have three positive incident ends. -/
def IsRetainedVertex (v : W.Vertex) : Prop :=
  ∀ i : Fin 3, 0 < W.edgeLabel (W.ends (v, i)).1

theorem isRetainedVertex_iff (v : W.Vertex) :
    W.IsRetainedVertex v ↔ ∀ i : Fin 3, 0 < W.edgeLabel (W.ends (v, i)).1 := Iff.rfl

/-- An original interval edge with positive label. -/
abbrev PositiveEdge := {e : W.Edge // 0 < W.edgeLabel e}

/-- The directed smoothing step through a vertex that does not survive erasure. -/
def SmoothsTo (e f : W.PositiveEdge) : Prop :=
  W.target e.val = W.source f.val ∧ ¬ W.IsRetainedVertex (W.target e.val)

theorem smoothsTo_iff {e f : W.PositiveEdge} :
    W.SmoothsTo e f ↔
      W.target e.val = W.source f.val ∧ ¬ W.IsRetainedVertex (W.target e.val) := Iff.rfl

/-- At a discarded vertex incident to a positive edge, the odd end and exactly one
of the other ends have the same positive label. -/
private theorem mixed_labels (v : W.Vertex) (h : ¬ W.IsRetainedVertex v)
    (hp : ∃ i : Fin 3, 0 < W.edgeLabel (W.ends (v, i)).1) :
    (0 < W.edgeLabel (W.ends (v, 1)).1 ∧ W.edgeLabel (W.ends (v, 2)).1 = 0) ∨
    (W.edgeLabel (W.ends (v, 1)).1 = 0 ∧ 0 < W.edgeLabel (W.ends (v, 2)).1) := by
  have hadd := W.isLabeling.add_eq v
  rw [W.isRetainedVertex_iff] at h
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_succ, Fin.exists_fin_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, and_true, or_false] at h hp
  omega

/-- Slot zero supplies the odd orientation and the other positive slot supplies its opposite. -/
private theorem existsUnique_smoothing_slot (v : W.Vertex) (h : ¬ W.IsRetainedVertex v)
    (hp : ∃ i : Fin 3, 0 < W.edgeLabel (W.ends (v, i)).1) (b : Bool) :
    ∃! i : Fin 3, 0 < W.edgeLabel (W.ends (v, i)).1 ∧ (W.ends (v, i)).2 = b := by
  have hm := W.mixed_labels v h hp
  by_cases hb : b = (W.ends (v, 0)).2
  · have hadd := W.isLabeling.add_eq v
    refine ⟨0, ⟨by omega, hb.symm⟩, fun j hj ↦ ?_⟩
    exact (W.ends_snd_eq_ends_zero_snd_iff v j).mp (hj.2.trans hb)
  · have hne : b ≠ !(!(W.ends (v, 0)).2) := by simpa only [Bool.not_not] using hb
    have hb' := (Bool.ne_not.mp hne).symm
    rcases hm with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ⟨1, ⟨h₁, (W.orientation_one v).trans hb'⟩, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hb hj.2.symm).elim
      · rfl
      · exact (Nat.not_lt_zero _ (h₂ ▸ hj.1)).elim
    · refine ⟨2, ⟨h₂, (W.orientation_two v).trans hb'⟩, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hb hj.2.symm).elim
      · exact (Nat.not_lt_zero _ (h₁ ▸ hj.1)).elim
      · rfl

/-- At a bivalent smoothing vertex there is one positive end of each orientation. -/
private theorem existsUnique_smoothing_end (v : W.Vertex) (h : ¬ W.IsRetainedVertex v)
    (hp : ∃ i : Fin 3, 0 < W.edgeLabel (W.ends (v, i)).1) (b : Bool) :
    ∃! e : W.PositiveEdge, W.incident (e.val, b) = v := by
  obtain ⟨i, hi, huniq⟩ := W.existsUnique_smoothing_slot v h hp b
  refine ⟨⟨(W.ends (v, i)).1, hi.1⟩, ?_, ?_⟩
  · exact (W.toClosedWeb.incident_eq_iff _ _).mpr ⟨i, Prod.ext rfl hi.2⟩
  · intro e he
    obtain ⟨j, hj⟩ := W.toClosedWeb.incident_eq_iff (e.val, b) v |>.mp he
    have hposj : 0 < W.edgeLabel (W.ends (v, j)).1 :=
      (congrArg Prod.fst hj).symm ▸ e.property
    have hj' := huniq j ⟨hposj, congrArg Prod.snd hj⟩
    exact Subtype.ext (congrArg Prod.fst (hj' ▸ hj)).symm

private theorem exists_positive_slot (e : W.PositiveEdge) (b : Bool) :
    ∃ i : Fin 3, 0 < W.edgeLabel
      (W.ends (W.incident (e.val, b), i)).1 := by
  obtain ⟨i, hi⟩ := W.toClosedWeb.incident_eq_iff (e.val, b)
    (W.incident (e.val, b)) |>.mp rfl
  exact ⟨i, by simpa only [hi] using e.property⟩

/-- A positive edge with a discarded target has exactly one smoothing successor. -/
theorem existsUnique_smoothsTo_of_not_isRetainedVertex_target (e : W.PositiveEdge)
    (h : ¬ W.IsRetainedVertex (W.target e.val)) :
    ∃! f, W.SmoothsTo e f := by
  simp only [W.smoothsTo_iff, ClosedWeb.source_def, ClosedWeb.target_def] at h ⊢
  obtain ⟨f, hf, huniq⟩ := W.existsUnique_smoothing_end _ h (W.exists_positive_slot e true) false
  exact ⟨f, ⟨hf.symm, h⟩, fun g hg ↦ huniq g hg.1.symm⟩

/-- A positive edge with a discarded source has exactly one smoothing predecessor. -/
theorem existsUnique_smoothsTo_of_not_isRetainedVertex_source (f : W.PositiveEdge)
    (h : ¬ W.IsRetainedVertex (W.source f.val)) :
    ∃! e, W.SmoothsTo e f := by
  simp only [W.smoothsTo_iff, ClosedWeb.source_def, ClosedWeb.target_def] at h ⊢
  obtain ⟨e, he, huniq⟩ := W.existsUnique_smoothing_end _ h (W.exists_positive_slot f false) true
  exact ⟨e, ⟨he, he.symm ▸ h⟩, fun g hg ↦ huniq g hg.1⟩

theorem exists_smoothsTo_iff_not_isRetainedVertex_target (e : W.PositiveEdge) :
    (∃ f, W.SmoothsTo e f) ↔ ¬ W.IsRetainedVertex (W.target e.val) :=
  ⟨fun ⟨_, h⟩ ↦ h.2, fun h ↦ (W.existsUnique_smoothsTo_of_not_isRetainedVertex_target e h).exists⟩

theorem exists_smoothsTo_iff_not_isRetainedVertex_source (f : W.PositiveEdge) :
    (∃ e, W.SmoothsTo e f) ↔ ¬ W.IsRetainedVertex (W.source f.val) :=
  ⟨fun ⟨_, h⟩ ↦ h.1 ▸ h.2,
    fun h ↦ (W.existsUnique_smoothsTo_of_not_isRetainedVertex_source f h).exists⟩

/-- The directed smoothing relation has at most one successor at each edge. -/
theorem smoothsTo_rightUnique : Relator.RightUnique W.SmoothsTo := by
  intro e f g hf hg
  exact (W.existsUnique_smoothsTo_of_not_isRetainedVertex_target e hf.2).unique hf hg

/-- The directed smoothing relation has at most one predecessor at each edge. -/
theorem smoothsTo_leftUnique : Relator.LeftUnique W.SmoothsTo := by
  intro e f g he hf
  exact (W.existsUnique_smoothsTo_of_not_isRetainedVertex_source g
    (he.1 ▸ he.2)).unique he hf

/-- Smoothing preserves the common positive label of the two ends. -/
theorem SmoothsTo.edgeLabel_eq {W : LabeledClosedWeb ℕ} {e f : W.PositiveEdge}
    (h : W.SmoothsTo e f) : W.edgeLabel e.val = W.edgeLabel f.val := by
  let v := W.target e.val
  obtain ⟨i, hi⟩ := (W.toClosedWeb.incident_eq_iff (e.val, true) v).mp
    (W.toClosedWeb.target_def _).symm
  obtain ⟨j, hj⟩ := (W.toClosedWeb.incident_eq_iff (f.val, false) v).mp
    ((W.toClosedWeb.source_def _).symm.trans h.1.symm)
  have hadd := W.isLabeling.add_eq v
  have hm := W.mixed_labels v h.2 ⟨i, by simpa only [hi] using e.property⟩
  have label_eq_zero_slot : ∀ k : Fin 3, 0 < W.edgeLabel (W.ends (v, k)).1 →
      W.edgeLabel (W.ends (v, k)).1 = W.edgeLabel (W.ends (v, 0)).1 := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, and_true, implies_true, true_and]
    constructor <;> intro hk <;> omega
  have hei : (W.ends (v, i)).1 = e.val := congrArg Prod.fst hi
  have hfj : (W.ends (v, j)).1 = f.val := congrArg Prod.fst hj
  rw [← hei, ← hfj]
  exact (label_eq_zero_slot i (by simpa only [hi] using e.property)).trans
    (label_eq_zero_slot j (by simpa only [hj] using f.property)).symm

/-- Positive edges modulo joining through the bivalent vertices. Each class
is either a directed path between retained ends or an oriented circle. -/
abbrev SmoothingComponent := Quot W.SmoothsTo

/-- The smoothing component containing a positive interval edge. -/
def smoothingComponent (e : W.PositiveEdge) : W.SmoothingComponent := Quot.mk _ e

theorem smoothingComponent_eq_mk (e : W.PositiveEdge) :
    W.smoothingComponent e = Quot.mk W.SmoothsTo e := (rfl)

theorem smoothingComponent_eq_iff {e f : W.PositiveEdge} :
    W.smoothingComponent e = W.smoothingComponent f ↔ EqvGen W.SmoothsTo e f :=
  Quot.eq

theorem SmoothsTo.smoothingComponent_eq {W : LabeledClosedWeb ℕ}
    {e f : W.PositiveEdge} (h : W.SmoothsTo e f) :
    W.smoothingComponent e = W.smoothingComponent f :=
  Quot.sound h

/-- Equality of components means that one edge can reach the other by directed smoothing. -/
theorem smoothingComponent_eq_iff_reflTransGen_or {e f : W.PositiveEdge} :
    W.smoothingComponent e = W.smoothingComponent f ↔
      ReflTransGen W.SmoothsTo e f ∨ ReflTransGen W.SmoothsTo f e :=
  (W.smoothingComponent_eq_iff).trans
    (eqvGen_iff_reflTransGen_or ⟨W.smoothsTo_leftUnique, W.smoothsTo_rightUnique⟩)

/-- Every smoothing component inherits the common label of its original edges. -/
def smoothingLabel (c : W.SmoothingComponent) : ℕ+ :=
  Quot.liftOn c (fun e ↦ ⟨W.edgeLabel e.val, e.property⟩)
    (fun _ _ h ↦ Subtype.ext h.edgeLabel_eq)

@[simp] theorem smoothingLabel_smoothingComponent (e : W.PositiveEdge) :
    (W.smoothingLabel (W.smoothingComponent e) : ℕ) = W.edgeLabel e.val := (rfl)

/-- A component has an endpoint of orientation `b` if it reaches a retained vertex at such
an end of one of its original edges. Here `false` denotes the source and `true` the target. -/
def HasSmoothingEndpoint (c : W.SmoothingComponent) (b : Bool) : Prop :=
  ∃ e : W.PositiveEdge, W.smoothingComponent e = c ∧ W.IsRetainedVertex (W.incident (e.val, b))

theorem hasSmoothingEndpoint_iff (c : W.SmoothingComponent) (b : Bool) :
    W.HasSmoothingEndpoint c b ↔
      ∃ e : W.PositiveEdge, W.smoothingComponent e = c ∧
        W.IsRetainedVertex (W.incident (e.val, b)) := Iff.rfl

private theorem eq_of_retained_source_of_reflTransGen {e f : W.PositiveEdge}
    (h : ReflTransGen W.SmoothsTo e f) (hf : W.IsRetainedVertex (W.source f.val)) : e = f := by
  rcases h.cases_tail with heq | ⟨g, -, hgf⟩
  · exact heq.symm
  · exact ((W.exists_smoothsTo_iff_not_isRetainedVertex_source f).mp ⟨g, hgf⟩ hf).elim

private theorem eq_of_retained_target_of_reflTransGen {e f : W.PositiveEdge}
    (h : ReflTransGen W.SmoothsTo e f) (he : W.IsRetainedVertex (W.target e.val)) : e = f := by
  rcases h.cases_head with heq | ⟨g, heg, -⟩
  · exact heq
  · exact (heg.2 he).elim

/-- A smoothing component has at most one original edge at either retained endpoint. -/
theorem eq_of_smoothingComponent_eq_of_retained {e f : W.PositiveEdge} {b : Bool}
    (h : W.smoothingComponent e = W.smoothingComponent f)
    (he : W.IsRetainedVertex (W.incident (e.val, b)))
    (hf : W.IsRetainedVertex (W.incident (f.val, b))) : e = f := by
  rcases W.smoothingComponent_eq_iff_reflTransGen_or.mp h with hef | hfe <;>
    cases b <;> simp only [← ClosedWeb.source_def, ← ClosedWeb.target_def] at he hf
  · exact W.eq_of_retained_source_of_reflTransGen hef hf
  · exact W.eq_of_retained_target_of_reflTransGen hef he
  · exact (W.eq_of_retained_source_of_reflTransGen hfe he).symm
  · exact (W.eq_of_retained_target_of_reflTransGen hfe hf).symm

/-- In a component without a retained end in one direction, advancing in that direction is
a total injective self-map. Finiteness makes it surjective, so the opposite end is absent too. -/
private theorem not_hasSmoothingEndpoint_not (c : W.SmoothingComponent) (b : Bool)
    (h : ¬ W.HasSmoothingEndpoint c b) : ¬ W.HasSmoothingEndpoint c (!b) := by
  classical
  let Fiber := {e : W.PositiveEdge // W.smoothingComponent e = c}
  let step (e f : Fiber) : Prop :=
    if b then W.SmoothsTo e.val f.val else W.SmoothsTo f.val e.val
  have ht (e : Fiber) : ∃ f, step e f := by
    have hn : ¬ W.IsRetainedVertex (W.incident (e.val.val, b)) :=
      fun hr ↦ h ⟨e.val, e.property, hr⟩
    cases b
    · rw [← ClosedWeb.source_def] at hn
      obtain ⟨f, hf⟩ := (W.exists_smoothsTo_iff_not_isRetainedVertex_source _).mpr hn
      exact ⟨⟨f, hf.smoothingComponent_eq.trans e.property⟩, hf⟩
    · rw [← ClosedWeb.target_def] at hn
      obtain ⟨f, hf⟩ := (W.exists_smoothsTo_iff_not_isRetainedVertex_target _).mpr hn
      exact ⟨⟨f, hf.smoothingComponent_eq.symm.trans e.property⟩, hf⟩
  choose move hmove using ht
  have hinj : Function.Injective move := by
    intro e f hef
    have hm := hef ▸ hmove e
    have hf := hmove f
    apply Subtype.ext
    cases b
    · exact W.smoothsTo_rightUnique hm hf
    · exact W.smoothsTo_leftUnique hm hf
  rintro ⟨e, he, hr⟩
  obtain ⟨f, hf⟩ := Finite.surjective_of_injective hinj (⟨e, he⟩ : Fiber)
  have hm := hf ▸ hmove f
  cases b
  · exact hm.2 ((W.toClosedWeb.target_def _).symm ▸ hr)
  · exact (hm.1 ▸ hm.2) ((W.toClosedWeb.source_def _).symm ▸ hr)

/-- A component is an interval if it has a retained source, equivalently a retained target. -/
theorem hasSmoothingEndpoint_false_iff_true (c : W.SmoothingComponent) :
    W.HasSmoothingEndpoint c false ↔ W.HasSmoothingEndpoint c true := by
  exact ⟨fun h ↦ not_not.mp fun hn ↦ W.not_hasSmoothingEndpoint_not c true hn h,
    fun h ↦ not_not.mp fun hn ↦ W.not_hasSmoothingEndpoint_not c false hn h⟩

theorem hasSmoothingEndpoint_false_iff (c : W.SmoothingComponent) (b : Bool) :
    W.HasSmoothingEndpoint c false ↔ W.HasSmoothingEndpoint c b := by
  cases b
  · rfl
  · exact W.hasSmoothingEndpoint_false_iff_true c

/-- The vertex carrier after erasing zero labels. -/
abbrev ErasedVertex := {v : W.Vertex // W.IsRetainedVertex v}

/-- The interval edges after erasure are the components with surviving endpoints. -/
abbrev ErasedEdge := {c : W.SmoothingComponent // W.HasSmoothingEndpoint c false}

/-- The circles after erasure are the original positive circles and the components without
surviving endpoints. -/
abbrev ErasedCircle :=
  {c : W.Circle // 0 < W.circleLabel c} ⊕
    {c : W.SmoothingComponent // ¬ W.HasSmoothingEndpoint c false}

/-- The original positive edge at a slot of a retained vertex. -/
abbrev retainedSlotEdge (v : W.ErasedVertex) (i : Fin 3) : W.PositiveEdge :=
  ⟨(W.ends (v.val, i)).1, (W.isRetainedVertex_iff _).mp v.property i⟩

private theorem hasSmoothingEndpoint_retainedSlotEdge (v : W.ErasedVertex) (i : Fin 3) :
    W.HasSmoothingEndpoint (W.smoothingComponent (W.retainedSlotEdge v i)) false := by
  apply (W.hasSmoothingEndpoint_false_iff _ (W.ends (v.val, i)).2).mpr
  exact ⟨W.retainedSlotEdge v i, rfl, by simpa using v.property⟩

private def erasureEnd (x : W.ErasedVertex × Fin 3) : W.ErasedEdge × Bool :=
  (⟨W.smoothingComponent (W.retainedSlotEdge x.1 x.2),
    W.hasSmoothingEndpoint_retainedSlotEdge x.1 x.2⟩, (W.ends (x.1.val, x.2)).2)

private theorem erasureEnd_bijective : Function.Bijective W.erasureEnd := by
  constructor
  · rintro ⟨v, i⟩ ⟨w, j⟩ h
    have hc := congrArg (fun x : W.ErasedEdge × Bool ↦ x.1.val) h
    have hb : (W.ends (v.val, i)).2 = (W.ends (w.val, j)).2 :=
      congrArg (Prod.snd : W.ErasedEdge × Bool → Bool) h
    have he := W.eq_of_smoothingComponent_eq_of_retained hc
      (b := (W.ends (v.val, i)).2) (by simpa using v.property)
      (by rw [hb]; simpa using w.property)
    have hends : (v.val, i) = (w.val, j) :=
      W.ends.injective (Prod.ext (congrArg Subtype.val he) hb)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hends))
      (congrArg (Prod.snd : W.Vertex × Fin 3 → Fin 3) hends)
  · rintro ⟨c, b⟩
    obtain ⟨e, he, hr⟩ := (W.hasSmoothingEndpoint_iff c.val b).mp
      ((W.hasSmoothingEndpoint_false_iff c.val b).mp c.property)
    rcases hvi : W.ends.symm (e.val, b) with ⟨v, i⟩
    have hends : W.ends (v, i) = (e.val, b) := by
      rw [← hvi, Equiv.apply_symm_apply]
    have hv : W.incident (e.val, b) = v :=
      (W.toClosedWeb.incident_eq_iff _ _).mpr ⟨i, hends⟩
    refine ⟨(⟨v, hv ▸ hr⟩, i), Prod.ext (Subtype.ext ?_)
      (congrArg (Prod.snd : W.End → Bool) hends)⟩
    have heq : W.retainedSlotEdge ⟨v, hv ▸ hr⟩ i = e :=
      Subtype.ext (congrArg Prod.fst hends)
    exact (congrArg W.smoothingComponent heq).trans he

/-- The bijection sending each retained slot to the associated component and orientation. -/
noncomputable def erasureEnds : W.ErasedVertex × Fin 3 ≃ W.ErasedEdge × Bool :=
  Equiv.ofBijective W.erasureEnd W.erasureEnd_bijective

/-- The erased edge at a surviving slot is the component of the original edge. -/
@[simp] theorem erasureEnds_apply_edge (v : W.ErasedVertex) (i : Fin 3) :
    (W.erasureEnds (v, i)).1.val = W.smoothingComponent (W.retainedSlotEdge v i) := (rfl)

/-- Each surviving slot keeps its original orientation. -/
@[simp] theorem erasureEnds_apply_orientation (v : W.ErasedVertex) (i : Fin 3) :
    (W.erasureEnds (v, i)).2 = (W.ends (v.val, i)).2 := (rfl)

/-- Delete zero-labelled edges and circles, discard isolated vertices, and smooth the remaining
bivalent vertices. The ordered slots of each surviving trivalent vertex are retained. -/
noncomputable abbrev eraseZeroLabels : LabeledClosedWeb.{u} ℕ+ where
  Vertex := W.ErasedVertex
  Edge := W.ErasedEdge
  Circle := W.ErasedCircle
  ends := W.erasureEnds
  orientation_one v := by simp
  orientation_two v := by simp
  edgeLabel c := W.smoothingLabel c.val
  circleLabel := Sum.elim (fun c ↦ ⟨W.circleLabel c.val, c.property⟩)
    (fun c ↦ W.smoothingLabel c.val)
  isLabeling := (ClosedWeb.isLabeling_def).mpr fun v ↦ by
    apply PNat.coe_inj.mp
    simpa only [PNat.add_coe, erasureEnds_apply_edge, smoothingLabel_smoothingComponent]
      using W.isLabeling.add_eq v.val

@[simp] theorem eraseZeroLabels_edgeLabel (c : W.ErasedEdge) :
    W.eraseZeroLabels.edgeLabel c = W.smoothingLabel c.val := (rfl)

@[simp] theorem eraseZeroLabels_circleLabel_inl (c : {c : W.Circle // 0 < W.circleLabel c}) :
    (W.eraseZeroLabels.circleLabel (Sum.inl c) : ℕ) = W.circleLabel c.val := (rfl)

@[simp] theorem eraseZeroLabels_circleLabel_inr
    (c : {c : W.SmoothingComponent // ¬ W.HasSmoothingEndpoint c false}) :
    W.eraseZeroLabels.circleLabel (Sum.inr c) = W.smoothingLabel c.val := (rfl)

/-- An endpoint retained from an original edge is the corresponding endpoint of its smoothed
edge. This includes the case where both endpoints of the smoothed edge lie at one vertex. -/
theorem eraseZeroLabels_incident_smoothingComponent (e : W.PositiveEdge) (b : Bool)
    (h : W.IsRetainedVertex (W.incident (e.val, b))) :
    W.eraseZeroLabels.incident
        (⟨W.smoothingComponent e, (W.hasSmoothingEndpoint_false_iff _ b).mpr
          ((W.hasSmoothingEndpoint_iff _ b).mpr ⟨e, rfl, h⟩)⟩, b) =
      ⟨W.incident (e.val, b), h⟩ := by
  obtain ⟨i, hi⟩ := (W.toClosedWeb.incident_eq_iff _ _).mp (rfl : W.incident (e.val, b) = _)
  apply (W.eraseZeroLabels.toClosedWeb.incident_eq_iff _ _).mpr
  refine ⟨i, Prod.ext (Subtype.ext ?_) ?_⟩
  · rw [erasureEnds_apply_edge]
    exact congrArg W.smoothingComponent (Subtype.ext (congrArg Prod.fst hi))
  · rw [erasureEnds_apply_orientation]
    exact congrArg Prod.snd hi

namespace Iso

variable {W} {V : LabeledClosedWeb.{v} ℕ} (f : W.Iso V)

/-- A label-preserving isomorphism preserves the surviving vertices. -/
@[simp] theorem isRetainedVertex_vertex (v : W.Vertex) :
    V.IsRetainedVertex (f.vertex v) ↔ W.IsRetainedVertex v := by
  simp only [isRetainedVertex_iff, f.toIso.map_ends_apply, edgeLabel_edge]

private def positiveEdgeEquiv : W.PositiveEdge ≃ V.PositiveEdge :=
  Equiv.subtypeEquiv f.edge (fun e ↦ by simp)

private theorem smoothsTo_positiveEdgeEquiv_iff (e g : W.PositiveEdge) :
    V.SmoothsTo (f.positiveEdgeEquiv e) (f.positiveEdgeEquiv g) ↔ W.SmoothsTo e g := by
  simp only [smoothsTo_iff, positiveEdgeEquiv, Equiv.subtypeEquiv_apply,
    f.toIso.map_target, f.toIso.map_source, f.vertex.injective.eq_iff, isRetainedVertex_vertex]

/-- The bijection on smoothing components induced by a labelled-web isomorphism. -/
def smoothingComponentEquiv : W.SmoothingComponent ≃ V.SmoothingComponent :=
  Quot.congr f.positiveEdgeEquiv (fun e g ↦ (f.smoothsTo_positiveEdgeEquiv_iff e g).symm)

@[simp] theorem smoothingComponentEquiv_smoothingComponent (e : W.PositiveEdge) :
    f.smoothingComponentEquiv (W.smoothingComponent e) =
      V.smoothingComponent ⟨f.edge e.val, by simpa using e.property⟩ := (rfl)

@[simp] theorem smoothingLabel_smoothingComponentEquiv (c : W.SmoothingComponent) :
    V.smoothingLabel (f.smoothingComponentEquiv c) = W.smoothingLabel c := by
  induction c using Quot.inductionOn with
  | _ e =>
    apply PNat.coe_inj.mp
    rw [← W.smoothingComponent_eq_mk e, f.smoothingComponentEquiv_smoothingComponent]
    simp

/-- Smoothing components have the same endpoints after a labelled-web isomorphism. -/
@[simp] theorem hasSmoothingEndpoint_smoothingComponentEquiv (c : W.SmoothingComponent) (b : Bool) :
    V.HasSmoothingEndpoint (f.smoothingComponentEquiv c) b ↔ W.HasSmoothingEndpoint c b := by
  simp only [hasSmoothingEndpoint_iff]
  symm
  refine f.positiveEdgeEquiv.exists_congr fun e ↦ ?_
  simp only [positiveEdgeEquiv, Equiv.subtypeEquiv_apply, f.toIso.map_incident,
    isRetainedVertex_vertex]
  rw [← f.smoothingComponentEquiv_smoothingComponent, f.smoothingComponentEquiv.injective.eq_iff]

/-- Erasure acts on labelled-web isomorphisms, sending each surviving slot to the same slot
at the corresponding vertex. -/
def eraseZeroLabels : W.eraseZeroLabels.Iso V.eraseZeroLabels where
  vertex := Equiv.subtypeEquiv f.vertex (fun v ↦ (f.isRetainedVertex_vertex v).symm)
  edge := Equiv.subtypeEquiv f.smoothingComponentEquiv
    (fun c ↦ (f.hasSmoothingEndpoint_smoothingComponentEquiv c false).symm)
  circle := Equiv.sumCongr (Equiv.subtypeEquiv f.circle (fun c ↦ by simp))
    (Equiv.subtypeEquiv f.smoothingComponentEquiv (fun c ↦ by simp))
  map_ends := by
    rintro ⟨v, i⟩
    apply Prod.ext
    · apply Subtype.ext
      simp only [Equiv.subtypeEquiv_apply, erasureEnds_apply_edge,
        smoothingComponentEquiv_smoothingComponent]
      exact congrArg V.smoothingComponent (Subtype.ext (congrArg Prod.fst
        (f.toIso.map_ends_apply v.val i)))
    · simp only [Equiv.subtypeEquiv_apply, erasureEnds_apply_orientation, f.toIso.map_ends_apply]
  edgeLabel_edge c := by simp
  circleLabel_circle := by
    rintro (c | c)
    · apply PNat.coe_inj.mp
      rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.subtypeEquiv_apply]
      exact f.circleLabel_circle c.val
    · rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.subtypeEquiv_apply]
      exact f.smoothingLabel_smoothingComponentEquiv c.val

-- Keep these equations for explicit rewriting. In importing modules the subtype carriers in
-- these projections can reduce at different stages of simplification.
theorem eraseZeroLabels_vertex (v : W.ErasedVertex) :
    (f.eraseZeroLabels.vertex v).val = f.vertex v.val := (rfl)

theorem eraseZeroLabels_edge (c : W.ErasedEdge) :
    (f.eraseZeroLabels.edge c).val = f.smoothingComponentEquiv c.val := (rfl)

theorem eraseZeroLabels_circle_inl (c : {c : W.Circle // 0 < W.circleLabel c}) :
    f.eraseZeroLabels.circle (Sum.inl c) =
      Sum.inl ⟨f.circle c.val, by simpa using c.property⟩ := (rfl)

theorem eraseZeroLabels_circle_inr
    (c : {c : W.SmoothingComponent // ¬ W.HasSmoothingEndpoint c false}) :
    f.eraseZeroLabels.circle (Sum.inr c) =
      Sum.inr ⟨f.smoothingComponentEquiv c.val, by simpa using c.property⟩ := (rfl)

/-- The identity web isomorphism induces the identity on smoothing components. -/
@[simp] theorem smoothingComponentEquiv_refl (W : LabeledClosedWeb.{u} ℕ) :
    (Iso.refl W).smoothingComponentEquiv = Equiv.refl W.SmoothingComponent := by
  ext c : 1
  induction c using Quot.inductionOn with
  | _ e =>
    rw [← W.smoothingComponent_eq_mk e, smoothingComponentEquiv_smoothingComponent]
    simp only [refl_toIso, ClosedWeb.Iso.refl_edge, Equiv.refl_apply]

/-- The equivalence on smoothing components preserves composition of web isomorphisms. -/
@[simp] theorem smoothingComponentEquiv_trans {U : LabeledClosedWeb ℕ} (g : V.Iso U) :
    (f.trans g).smoothingComponentEquiv =
      f.smoothingComponentEquiv.trans g.smoothingComponentEquiv := by
  ext c : 1
  induction c using Quot.inductionOn with
  | _ e =>
    rw [← W.smoothingComponent_eq_mk e]
    simp only [smoothingComponentEquiv_smoothingComponent, trans_toIso,
      ClosedWeb.Iso.trans_edge, Equiv.trans_apply]

/-- The inverse web isomorphism induces the inverse equivalence on smoothing components. -/
@[simp] theorem smoothingComponentEquiv_symm :
    f.symm.smoothingComponentEquiv = f.smoothingComponentEquiv.symm := by
  calc
    _ = f.symm.smoothingComponentEquiv.trans
        (f.smoothingComponentEquiv.trans f.smoothingComponentEquiv.symm) := by simp
    _ = _ := by rw [← Equiv.trans_assoc, ← smoothingComponentEquiv_trans,
      Iso.symm_trans_self, smoothingComponentEquiv_refl, Equiv.refl_trans]

/-- Erasing the identity gives the identity of the erased web. -/
@[simp] theorem eraseZeroLabels_refl (W : LabeledClosedWeb.{u} ℕ) :
    (Iso.refl W).eraseZeroLabels = Iso.refl W.eraseZeroLabels := by
  apply Iso.ext
  apply ClosedWeb.Iso.ext
  · apply Equiv.ext
    intro x
    apply Subtype.ext
    rw [eraseZeroLabels_vertex]
    simp only [refl_toIso, ClosedWeb.Iso.refl_vertex, Equiv.refl_apply]
  · apply Equiv.ext
    intro c
    apply Subtype.ext
    rw [eraseZeroLabels_edge, smoothingComponentEquiv_refl]
    simp only [refl_toIso, ClosedWeb.Iso.refl_edge, Equiv.refl_apply]
  · apply Equiv.ext
    rintro (c | c)
    · rw [eraseZeroLabels_circle_inl]
      simp only [refl_toIso, ClosedWeb.Iso.refl_circle, Equiv.refl_apply]
    · rw [eraseZeroLabels_circle_inr]
      simp only [smoothingComponentEquiv_refl, refl_toIso, ClosedWeb.Iso.refl_circle,
        Equiv.refl_apply]

/-- Erasure preserves composition of labelled-web isomorphisms. -/
@[simp] theorem eraseZeroLabels_trans {U : LabeledClosedWeb ℕ} (g : V.Iso U) :
    (f.trans g).eraseZeroLabels = f.eraseZeroLabels.trans g.eraseZeroLabels := by
  apply Iso.ext
  apply ClosedWeb.Iso.ext
  · apply Equiv.ext
    intro x
    apply Subtype.ext
    simp only [trans_toIso, ClosedWeb.Iso.trans_vertex, Equiv.trans_apply]
    rw [eraseZeroLabels_vertex, eraseZeroLabels_vertex, eraseZeroLabels_vertex]
    simp only [trans_toIso, ClosedWeb.Iso.trans_vertex, Equiv.trans_apply]
  · apply Equiv.ext
    intro c
    apply Subtype.ext
    simp only [trans_toIso, ClosedWeb.Iso.trans_edge, Equiv.trans_apply]
    rw [eraseZeroLabels_edge, eraseZeroLabels_edge, eraseZeroLabels_edge,
      smoothingComponentEquiv_trans, Equiv.trans_apply]
  · apply Equiv.ext
    rintro (c | c) <;> simp only [trans_toIso, ClosedWeb.Iso.trans_circle, Equiv.trans_apply]
    · rw [eraseZeroLabels_circle_inl, eraseZeroLabels_circle_inl, eraseZeroLabels_circle_inl]
      simp only [trans_toIso, ClosedWeb.Iso.trans_circle, Equiv.trans_apply]
    · rw [eraseZeroLabels_circle_inr, eraseZeroLabels_circle_inr, eraseZeroLabels_circle_inr]
      simp only [smoothingComponentEquiv_trans, Equiv.trans_apply]

/-- Erasure preserves inverse labelled-web isomorphisms. -/
@[simp] theorem eraseZeroLabels_symm : f.symm.eraseZeroLabels = f.eraseZeroLabels.symm := by
  calc
    _ = f.symm.eraseZeroLabels.trans (f.eraseZeroLabels.trans f.eraseZeroLabels.symm) := by simp
    _ = _ := by
      rw [← Iso.trans_assoc, ← eraseZeroLabels_trans, Iso.symm_trans_self, eraseZeroLabels_refl,
        Iso.refl_trans]

end Iso

section Positive

variable (P : LabeledClosedWeb.{u} ℕ+)

private theorem isRetainedVertex_map_coeAddHom (v : P.Vertex) :
    (P.map PNat.coeAddHom).IsRetainedVertex v :=
  ((P.map PNat.coeAddHom).isRetainedVertex_iff v).mpr fun i ↦ (P.edgeLabel (P.ends (v, i)).1).pos

private def erasePositiveEdge (e : P.Edge) : (P.map PNat.coeAddHom).ErasedEdge :=
  ⟨(P.map PNat.coeAddHom).smoothingComponent ⟨e, (P.edgeLabel e).pos⟩,
    ((P.map PNat.coeAddHom).hasSmoothingEndpoint_iff _ false).mpr
      ⟨⟨e, (P.edgeLabel e).pos⟩, rfl, P.isRetainedVertex_map_coeAddHom _⟩⟩

private theorem erasePositiveEdge_bijective : Function.Bijective P.erasePositiveEdge := by
  constructor
  · intro e f hef
    have hc := congrArg Subtype.val hef
    have he := (P.map PNat.coeAddHom).eq_of_smoothingComponent_eq_of_retained hc (b := false)
      (P.isRetainedVertex_map_coeAddHom (P.incident (e, false)))
      (P.isRetainedVertex_map_coeAddHom (P.incident (f, false)))
    exact congrArg (Subtype.val : (P.map PNat.coeAddHom).PositiveEdge → P.Edge) he
  · intro c
    obtain ⟨e, he, -⟩ := ((P.map PNat.coeAddHom).hasSmoothingEndpoint_iff c.val false).mp c.property
    exact ⟨e.val, Subtype.ext he⟩

private instance : IsEmpty {c : (P.map PNat.coeAddHom).SmoothingComponent //
    ¬ (P.map PNat.coeAddHom).HasSmoothingEndpoint c false} :=
  ⟨fun ⟨c, hc⟩ ↦ hc (by
    obtain ⟨e, rfl⟩ := Quot.exists_rep c
    exact ((P.map PNat.coeAddHom).hasSmoothingEndpoint_iff _ false).mpr
      ⟨e, rfl, P.isRetainedVertex_map_coeAddHom _⟩)⟩

/-- A positive web is canonically isomorphic to its inclusion into nonnegative webs followed by
zero-label erasure. -/
noncomputable def isoEraseZeroLabelsMapCoe : P.Iso (P.map PNat.coeAddHom).eraseZeroLabels where
  vertex := (Equiv.subtypeUnivEquiv P.isRetainedVertex_map_coeAddHom).symm
  edge := Equiv.ofBijective P.erasePositiveEdge P.erasePositiveEdge_bijective
  circle := (Equiv.subtypeUnivEquiv (fun c ↦ (P.circleLabel c).pos)).symm.trans
    (Equiv.sumEmpty _ _).symm
  map_ends := by
    rintro ⟨v, i⟩
    exact Prod.ext (Subtype.ext ((P.map PNat.coeAddHom).erasureEnds_apply_edge _ _))
      ((P.map PNat.coeAddHom).erasureEnds_apply_orientation _ _)
  edgeLabel_edge e := PNat.coe_inj.mp ((P.map PNat.coeAddHom).smoothingLabel_smoothingComponent
    ⟨e, (P.edgeLabel e).pos⟩)
  circleLabel_circle c := PNat.coe_inj.mp ((P.map PNat.coeAddHom).eraseZeroLabels_circleLabel_inl
    ⟨c, (P.circleLabel c).pos⟩)

theorem isoEraseZeroLabelsMapCoe_vertex (v : P.Vertex) :
    (P.isoEraseZeroLabelsMapCoe.vertex v).val = v := (rfl)

theorem isoEraseZeroLabelsMapCoe_edge (e : P.Edge) :
    (P.isoEraseZeroLabelsMapCoe.edge e).val =
      (P.map PNat.coeAddHom).smoothingComponent ⟨e, (P.edgeLabel e).pos⟩ := (rfl)

theorem isoEraseZeroLabelsMapCoe_circle (c : P.Circle) :
    P.isoEraseZeroLabelsMapCoe.circle c = Sum.inl ⟨c, (P.circleLabel c).pos⟩ := (rfl)

end Positive

section Sum

variable (V : LabeledClosedWeb.{v} ℕ)

@[simp] theorem isRetainedVertex_sum_inl (v : W.Vertex) :
    (W.sum V).IsRetainedVertex (Sum.inl v) ↔ W.IsRetainedVertex v := by
  simp only [isRetainedVertex_iff]
  refine forall_congr' fun i ↦ ?_
  rw [ClosedWeb.sum_ends_apply_inl W.toClosedWeb V.toClosedWeb v i]
  exact Iff.of_eq (congrArg (0 < ·) (W.sum_edgeLabel V (Sum.inl (W.ends (v, i)).1)))

@[simp] theorem isRetainedVertex_sum_inr (v : V.Vertex) :
    (W.sum V).IsRetainedVertex (Sum.inr v) ↔ V.IsRetainedVertex v := by
  simp only [isRetainedVertex_iff]
  refine forall_congr' fun i ↦ ?_
  rw [ClosedWeb.sum_ends_apply_inr W.toClosedWeb V.toClosedWeb v i]
  exact Iff.of_eq (congrArg (0 < ·) (W.sum_edgeLabel V (Sum.inr (V.ends (v, i)).1)))

private def positiveEdgeSumEquiv : (W.sum V).PositiveEdge ≃ W.PositiveEdge ⊕ V.PositiveEdge :=
  Equiv.subtypeSum

-- Here the edge carrier of the disjoint union is the sum of the summands' edge carriers,
-- and the positive-label predicate restricts to the corresponding predicate on each summand.
private theorem positiveEdgeSumEquiv_apply_inl (e : W.Edge)
    (he : 0 < (W.sum V).edgeLabel (Sum.inl e)) :
    W.positiveEdgeSumEquiv V ⟨Sum.inl e, he⟩ = Sum.inl ⟨e, he⟩ :=
  Equiv.subtypeSum_apply_inl e he

private theorem positiveEdgeSumEquiv_apply_inr (e : V.Edge)
    (he : 0 < (W.sum V).edgeLabel (Sum.inr e)) :
    W.positiveEdgeSumEquiv V ⟨Sum.inr e, he⟩ = Sum.inr ⟨e, he⟩ :=
  Equiv.subtypeSum_apply_inr e he

private theorem smoothsTo_sum_iff (e g : (W.sum V).PositiveEdge) :
    (W.sum V).SmoothsTo e g ↔ Sum.LiftRel W.SmoothsTo V.SmoothsTo
      (W.positiveEdgeSumEquiv V e) (W.positiveEdgeSumEquiv V g) := by
  rcases e with ⟨e | e, he⟩ <;> rcases g with ⟨g | g, hg⟩ <;>
    first
    | rw [W.positiveEdgeSumEquiv_apply_inl V e he, W.positiveEdgeSumEquiv_apply_inl V g hg]
    | rw [W.positiveEdgeSumEquiv_apply_inl V e he, W.positiveEdgeSumEquiv_apply_inr V g hg]
    | rw [W.positiveEdgeSumEquiv_apply_inr V e he, W.positiveEdgeSumEquiv_apply_inl V g hg]
    | rw [W.positiveEdgeSumEquiv_apply_inr V e he, W.positiveEdgeSumEquiv_apply_inr V g hg]
  all_goals simp [smoothsTo_iff, Sum.liftRel_iff]

/-- Smoothing components are confined to the summands of a disjoint union. -/
def sumSmoothingComponentEquiv :
    (W.sum V).SmoothingComponent ≃ W.SmoothingComponent ⊕ V.SmoothingComponent :=
  (Quot.congr (W.positiveEdgeSumEquiv V) (W.smoothsTo_sum_iff V)).trans
    (Equiv.quotSumLiftRel W.SmoothsTo V.SmoothsTo)

@[simp] theorem sumSmoothingComponentEquiv_smoothingComponent_inl (e : W.PositiveEdge) :
    W.sumSmoothingComponentEquiv V ((W.sum V).smoothingComponent ⟨Sum.inl e.val, e.property⟩) =
      Sum.inl (W.smoothingComponent e) := by
  simp only [sumSmoothingComponentEquiv, Equiv.trans_apply, smoothingComponent_eq_mk,
    Quot.congr_mk]
  exact Equiv.quotSumLiftRel_mk_inl W.SmoothsTo V.SmoothsTo e

@[simp] theorem sumSmoothingComponentEquiv_smoothingComponent_inr (e : V.PositiveEdge) :
    W.sumSmoothingComponentEquiv V ((W.sum V).smoothingComponent ⟨Sum.inr e.val, e.property⟩) =
      Sum.inr (V.smoothingComponent e) := by
  simp only [sumSmoothingComponentEquiv, Equiv.trans_apply, smoothingComponent_eq_mk,
    Quot.congr_mk]
  exact Equiv.quotSumLiftRel_mk_inr W.SmoothsTo V.SmoothsTo e

theorem hasSmoothingEndpoint_sum_iff (c : (W.sum V).SmoothingComponent) (b : Bool) :
    (W.sum V).HasSmoothingEndpoint c b ↔
      Sum.elim (W.HasSmoothingEndpoint · b) (V.HasSmoothingEndpoint · b)
        (W.sumSmoothingComponentEquiv V c) := by
  simp only [hasSmoothingEndpoint_iff]
  let e := W.sumSmoothingComponentEquiv V
  have hh := (W.positiveEdgeSumEquiv V).exists_congr
    (p := fun x ↦ (W.sum V).smoothingComponent x = c ∧
      (W.sum V).IsRetainedVertex ((W.sum V).incident (x.val, b)))
    (q := Sum.elim
      (fun x ↦ Sum.inl (W.smoothingComponent x) = e c ∧ W.IsRetainedVertex (W.incident (x.val, b)))
      (fun x ↦ Sum.inr (V.smoothingComponent x) = e c ∧ V.IsRetainedVertex (V.incident (x.val, b))))
    (by
      rintro ⟨x | x, hx⟩
      · rw [← e.injective.eq_iff, ClosedWeb.incident_sum_inl, isRetainedVertex_sum_inl,
          W.sumSmoothingComponentEquiv_smoothingComponent_inl V (⟨x, hx⟩ : W.PositiveEdge),
          W.positiveEdgeSumEquiv_apply_inl V x hx, Sum.elim_inl]
      · rw [← e.injective.eq_iff, ClosedWeb.incident_sum_inr, isRetainedVertex_sum_inr,
          W.sumSmoothingComponentEquiv_smoothingComponent_inr V (⟨x, hx⟩ : V.PositiveEdge),
          W.positiveEdgeSumEquiv_apply_inr V x hx, Sum.elim_inr])
  rw [hh, Sum.exists]
  rcases W.sumSmoothingComponentEquiv V c with d | d <;> simp

theorem smoothingLabel_sum (c : (W.sum V).SmoothingComponent) :
    (W.sum V).smoothingLabel c =
      Sum.elim W.smoothingLabel V.smoothingLabel (W.sumSmoothingComponentEquiv V c) := by
  apply PNat.coe_inj.mp
  induction c using Quot.inductionOn with
  | _ e =>
    rw [← (W.sum V).smoothingComponent_eq_mk e]
    rcases e with ⟨e | e, he⟩
    · rw [W.sumSmoothingComponentEquiv_smoothingComponent_inl V ⟨e, he⟩, Sum.elim_inl,
        smoothingLabel_smoothingComponent, smoothingLabel_smoothingComponent]
      exact W.sum_edgeLabel V (Sum.inl e)
    · rw [W.sumSmoothingComponentEquiv_smoothingComponent_inr V ⟨e, he⟩, Sum.elim_inr,
        smoothingLabel_smoothingComponent, smoothingLabel_smoothingComponent]
      exact W.sum_edgeLabel V (Sum.inr e)

private def erasureVertexSumEquiv : (W.sum V).ErasedVertex ≃ W.ErasedVertex ⊕ V.ErasedVertex :=
  Equiv.subtypeSum.trans (Equiv.sumCongr
    (Equiv.subtypeEquivRight (W.isRetainedVertex_sum_inl V))
    (Equiv.subtypeEquivRight (W.isRetainedVertex_sum_inr V)))

private theorem erasureVertexSumEquiv_apply_inl (x : W.Vertex)
    (hx : (W.sum V).IsRetainedVertex (Sum.inl x)) :
    W.erasureVertexSumEquiv V ⟨Sum.inl x, hx⟩ =
      Sum.inl ⟨x, (W.isRetainedVertex_sum_inl V x).mp hx⟩ := by
  rw [erasureVertexSumEquiv, Equiv.trans_apply,
    Equiv.subtypeSum_apply_inl (p := fun v : W.Vertex ⊕ V.Vertex ↦ (W.sum V).IsRetainedVertex v),
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.subtypeEquivRight_apply]

private theorem erasureVertexSumEquiv_apply_inr (x : V.Vertex)
    (hx : (W.sum V).IsRetainedVertex (Sum.inr x)) :
    W.erasureVertexSumEquiv V ⟨Sum.inr x, hx⟩ =
      Sum.inr ⟨x, (W.isRetainedVertex_sum_inr V x).mp hx⟩ := by
  rw [erasureVertexSumEquiv, Equiv.trans_apply,
    Equiv.subtypeSum_apply_inr (p := fun v : W.Vertex ⊕ V.Vertex ↦ (W.sum V).IsRetainedVertex v),
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.subtypeEquivRight_apply]

private def erasureEdgeSumEquiv : (W.sum V).ErasedEdge ≃ W.ErasedEdge ⊕ V.ErasedEdge :=
  ((W.sumSmoothingComponentEquiv V).subtypeEquiv
    (fun c ↦ W.hasSmoothingEndpoint_sum_iff V c false)).trans Equiv.subtypeSum

private theorem erasureEdgeSumEquiv_apply_val (c : (W.sum V).ErasedEdge) :
    Sum.map Subtype.val Subtype.val (W.erasureEdgeSumEquiv V c) =
      W.sumSmoothingComponentEquiv V c.val := by
  let p := Sum.elim (W.HasSmoothingEndpoint · false) (V.HasSmoothingEndpoint · false)
  let e := (W.sumSmoothingComponentEquiv V).subtypeEquiv
    (fun c ↦ W.hasSmoothingEndpoint_sum_iff V c false)
  -- The edge equivalence first restricts the component map, then splits the sum subtype.
  change Sum.map Subtype.val Subtype.val (Equiv.subtypeSum (p := p) (e c)) = _
  rw [Equiv.map_subtypeSum_apply, Equiv.subtypeEquiv_apply]

private theorem erasureEdgeSumEquiv_apply_eq_iff (c : (W.sum V).ErasedEdge)
    (d : W.ErasedEdge ⊕ V.ErasedEdge) :
    W.erasureEdgeSumEquiv V c = d ↔
      W.sumSmoothingComponentEquiv V c.val = Sum.map Subtype.val Subtype.val d := by
  rw [← W.erasureEdgeSumEquiv_apply_val V c,
    (Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩).eq_iff]

-- The original circle carrier is a disjoint sum, and its label restricts to each summand's label.
private def positiveCircleSumEquiv :
    {c : (W.sum V).Circle // 0 < (W.sum V).circleLabel c} ≃
      {c : W.Circle // 0 < W.circleLabel c} ⊕ {c : V.Circle // 0 < V.circleLabel c} :=
  Equiv.subtypeSum

private def cyclicComponentSumEquiv :
    {c : (W.sum V).SmoothingComponent // ¬ (W.sum V).HasSmoothingEndpoint c false} ≃
      {c : W.SmoothingComponent // ¬ W.HasSmoothingEndpoint c false} ⊕
      {c : V.SmoothingComponent // ¬ V.HasSmoothingEndpoint c false} :=
  ((W.sumSmoothingComponentEquiv V).subtypeEquiv
    (q := Sum.elim (fun d ↦ ¬ W.HasSmoothingEndpoint d false)
      (fun d ↦ ¬ V.HasSmoothingEndpoint d false)) (fun c ↦ by
    rw [hasSmoothingEndpoint_sum_iff]
    cases W.sumSmoothingComponentEquiv V c <;>
      simp only [Sum.elim_inl, Sum.elim_inr])).trans Equiv.subtypeSum

private def erasureCircleSumEquiv : (W.sum V).ErasedCircle ≃ W.ErasedCircle ⊕ V.ErasedCircle :=
  (Equiv.sumCongr (W.positiveCircleSumEquiv V) (W.cyclicComponentSumEquiv V)).trans
    (Equiv.sumSumSumComm _ _ _ _)

private theorem erasureCircleSumEquiv_apply_original_inl
    (c : {c : W.Circle // 0 < W.circleLabel c}) :
    W.erasureCircleSumEquiv V (Sum.inl ⟨Sum.inl c.val, c.property⟩) =
      Sum.inl (Sum.inl c) := by
  have hc : W.positiveCircleSumEquiv V ⟨Sum.inl c.val, c.property⟩ = Sum.inl c :=
    Equiv.subtypeSum_apply_inl c.val c.property
  rw [erasureCircleSumEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, hc]
  simp

private theorem erasureCircleSumEquiv_apply_original_inr
    (c : {c : V.Circle // 0 < V.circleLabel c}) :
    W.erasureCircleSumEquiv V (Sum.inl ⟨Sum.inr c.val, c.property⟩) =
      Sum.inr (Sum.inl c) := by
  have hc : W.positiveCircleSumEquiv V ⟨Sum.inr c.val, c.property⟩ = Sum.inr c :=
    Equiv.subtypeSum_apply_inr c.val c.property
  rw [erasureCircleSumEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, hc]
  simp

private theorem erasureCircleSumEquiv_apply_smoothed
    (c : {c : (W.sum V).SmoothingComponent // ¬ (W.sum V).HasSmoothingEndpoint c false})
    (d : {d : W.SmoothingComponent // ¬ W.HasSmoothingEndpoint d false} ⊕
      {d : V.SmoothingComponent // ¬ V.HasSmoothingEndpoint d false})
    (h : W.sumSmoothingComponentEquiv V c.val = Sum.map Subtype.val Subtype.val d) :
    W.erasureCircleSumEquiv V (Sum.inr c) = Equiv.sumSumSumComm _ _ _ _ (Sum.inr d) := by
  rw [erasureCircleSumEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
  apply congrArg (fun x ↦ Equiv.sumSumSumComm _ _ _ _ (Sum.inr x))
  apply Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  -- The second factor restricts the component map to endpoint-free components before splitting.
  change Sum.map Subtype.val Subtype.val (Equiv.subtypeSum
    (p := Sum.elim (fun d ↦ ¬ W.HasSmoothingEndpoint d false)
      (fun d ↦ ¬ V.HasSmoothingEndpoint d false)) _) = _
  rwa [Equiv.map_subtypeSum_apply, Equiv.toFun_as_coe, Equiv.subtypeEquiv_apply]

private theorem erasureCircleSumEquiv_apply_smoothed_inl
    (c : {c : (W.sum V).SmoothingComponent // ¬ (W.sum V).HasSmoothingEndpoint c false})
    {d : W.SmoothingComponent} (h : W.sumSmoothingComponentEquiv V c.val = Sum.inl d) :
    W.erasureCircleSumEquiv V (Sum.inr c) = Sum.inl (Sum.inr ⟨d, by
      simpa only [hasSmoothingEndpoint_sum_iff, h, Sum.elim_inl] using c.property⟩) := by
  refine (W.erasureCircleSumEquiv_apply_smoothed V c (Sum.inl ⟨d, ?_⟩) h).trans ?_
  · simpa only [hasSmoothingEndpoint_sum_iff, h, Sum.elim_inl] using c.property
  · simp

private theorem erasureCircleSumEquiv_apply_smoothed_inr
    (c : {c : (W.sum V).SmoothingComponent // ¬ (W.sum V).HasSmoothingEndpoint c false})
    {d : V.SmoothingComponent} (h : W.sumSmoothingComponentEquiv V c.val = Sum.inr d) :
    W.erasureCircleSumEquiv V (Sum.inr c) = Sum.inr (Sum.inr ⟨d, by
      simpa only [hasSmoothingEndpoint_sum_iff, h, Sum.elim_inr] using c.property⟩) := by
  refine (W.erasureCircleSumEquiv_apply_smoothed V c (Sum.inr ⟨d, ?_⟩) h).trans ?_
  · simpa only [hasSmoothingEndpoint_sum_iff, h, Sum.elim_inr] using c.property
  · simp

private theorem erasureEdgeSumEquiv_apply_slot_inl (x : W.Vertex)
    (hx : (W.sum V).IsRetainedVertex (Sum.inl x)) (i : Fin 3) :
    W.erasureEdgeSumEquiv V ((W.sum V).erasureEnds (⟨Sum.inl x, hx⟩, i)).1 =
      Sum.inl (W.erasureEnds (⟨x, (W.isRetainedVertex_sum_inl V x).mp hx⟩, i)).1 := by
  let v : W.ErasedVertex := ⟨x, (W.isRetainedVertex_sum_inl V x).mp hx⟩
  have hs := ClosedWeb.sum_ends_apply_inl W.toClosedWeb V.toClosedWeb x i
  have hslot : (W.sum V).retainedSlotEdge ⟨Sum.inl x, hx⟩ i =
      ⟨Sum.inl (W.retainedSlotEdge v i).val, (W.retainedSlotEdge v i).property⟩ :=
    Subtype.ext (congrArg Prod.fst hs)
  rw [erasureEdgeSumEquiv_apply_eq_iff]
  rw [Sum.map_inl, erasureEnds_apply_edge, erasureEnds_apply_edge, hslot]
  exact W.sumSmoothingComponentEquiv_smoothingComponent_inl V (W.retainedSlotEdge v i)

private theorem erasureEdgeSumEquiv_apply_slot_inr (x : V.Vertex)
    (hx : (W.sum V).IsRetainedVertex (Sum.inr x)) (i : Fin 3) :
    W.erasureEdgeSumEquiv V ((W.sum V).erasureEnds (⟨Sum.inr x, hx⟩, i)).1 =
      Sum.inr (V.erasureEnds (⟨x, (W.isRetainedVertex_sum_inr V x).mp hx⟩, i)).1 := by
  let v : V.ErasedVertex := ⟨x, (W.isRetainedVertex_sum_inr V x).mp hx⟩
  have hs := ClosedWeb.sum_ends_apply_inr W.toClosedWeb V.toClosedWeb x i
  have hslot : (W.sum V).retainedSlotEdge ⟨Sum.inr x, hx⟩ i =
      ⟨Sum.inr (V.retainedSlotEdge v i).val, (V.retainedSlotEdge v i).property⟩ :=
    Subtype.ext (congrArg Prod.fst hs)
  rw [erasureEdgeSumEquiv_apply_eq_iff]
  rw [Sum.map_inr, erasureEnds_apply_edge, erasureEnds_apply_edge, hslot]
  exact W.sumSmoothingComponentEquiv_smoothingComponent_inr V (V.retainedSlotEdge v i)

private theorem erasureSum_map_ends (x : (W.sum V).ErasedVertex × Fin 3) :
    (W.eraseZeroLabels.sum V.eraseZeroLabels).ends (W.erasureVertexSumEquiv V x.1, x.2) =
      (W.erasureEdgeSumEquiv V ((W.sum V).erasureEnds x).1, ((W.sum V).erasureEnds x).2) := by
  rcases x with ⟨⟨x | x, hx⟩, i⟩
  · rw [erasureVertexSumEquiv_apply_inl, ClosedWeb.sum_ends_apply_inl
      W.eraseZeroLabels.toClosedWeb V.eraseZeroLabels.toClosedWeb]
    refine Prod.ext (W.erasureEdgeSumEquiv_apply_slot_inl V x hx i).symm ?_
    simp only [erasureEnds_apply_orientation, ClosedWeb.sum_ends_apply_inl
      W.toClosedWeb V.toClosedWeb]
  · rw [erasureVertexSumEquiv_apply_inr, ClosedWeb.sum_ends_apply_inr
      W.eraseZeroLabels.toClosedWeb V.eraseZeroLabels.toClosedWeb]
    refine Prod.ext (W.erasureEdgeSumEquiv_apply_slot_inr V x hx i).symm ?_
    simp only [erasureEnds_apply_orientation, ClosedWeb.sum_ends_apply_inr
      W.toClosedWeb V.toClosedWeb]

/-- Erasing a disjoint union gives the disjoint union of the erased webs. -/
def eraseZeroLabelsSumIso : (W.sum V).eraseZeroLabels.Iso (W.eraseZeroLabels.sum V.eraseZeroLabels)
    where
  vertex := W.erasureVertexSumEquiv V
  edge := W.erasureEdgeSumEquiv V
  circle := W.erasureCircleSumEquiv V
  map_ends := W.erasureSum_map_ends V
  edgeLabel_edge c := by
    have h := congrArg (Sum.elim W.smoothingLabel V.smoothingLabel)
      (W.erasureEdgeSumEquiv_apply_val V c)
    rw [eraseZeroLabels_edgeLabel, W.smoothingLabel_sum V c.val, ← h, sum_edgeLabel]
    rw [Sum.elim_map, funext W.eraseZeroLabels_edgeLabel, funext V.eraseZeroLabels_edgeLabel]
    simp only [Function.comp_def]
  circleLabel_circle := by
    rintro (⟨c | c, hc⟩ | c)
    · rw [W.erasureCircleSumEquiv_apply_original_inl V ⟨c, hc⟩, sum_circleLabel, Sum.elim_inl]
      apply PNat.coe_inj.mp
      rw [W.eraseZeroLabels_circleLabel_inl, (W.sum V).eraseZeroLabels_circleLabel_inl,
        W.sum_circleLabel, Sum.elim_inl]
    · rw [W.erasureCircleSumEquiv_apply_original_inr V ⟨c, hc⟩, sum_circleLabel, Sum.elim_inr]
      apply PNat.coe_inj.mp
      rw [V.eraseZeroLabels_circleLabel_inl, (W.sum V).eraseZeroLabels_circleLabel_inl,
        W.sum_circleLabel, Sum.elim_inr]
    · have h := W.smoothingLabel_sum V c.val
      rcases hc : W.sumSmoothingComponentEquiv V c.val with d | d
      · rw [W.erasureCircleSumEquiv_apply_smoothed_inl V c hc]
        rw [sum_circleLabel, Sum.elim_inl, eraseZeroLabels_circleLabel_inr]
        exact (h.trans (congrArg (Sum.elim W.smoothingLabel V.smoothingLabel) hc)).symm
      · rw [W.erasureCircleSumEquiv_apply_smoothed_inr V c hc]
        rw [sum_circleLabel, Sum.elim_inr, eraseZeroLabels_circleLabel_inr]
        exact (h.trans (congrArg (Sum.elim W.smoothingLabel V.smoothingLabel) hc)).symm

theorem eraseZeroLabelsSumIso_vertex_inl (x : W.Vertex)
    (hx : (W.sum V).IsRetainedVertex (Sum.inl x)) :
    (W.eraseZeroLabelsSumIso V).vertex ⟨Sum.inl x, hx⟩ =
      Sum.inl ⟨x, (W.isRetainedVertex_sum_inl V x).mp hx⟩ :=
  W.erasureVertexSumEquiv_apply_inl V x hx

theorem eraseZeroLabelsSumIso_vertex_inr (x : V.Vertex)
    (hx : (W.sum V).IsRetainedVertex (Sum.inr x)) :
    (W.eraseZeroLabelsSumIso V).vertex ⟨Sum.inr x, hx⟩ =
      Sum.inr ⟨x, (W.isRetainedVertex_sum_inr V x).mp hx⟩ :=
  W.erasureVertexSumEquiv_apply_inr V x hx

theorem eraseZeroLabelsSumIso_edge (c : (W.sum V).ErasedEdge) :
    Sum.map Subtype.val Subtype.val ((W.eraseZeroLabelsSumIso V).edge c) =
      W.sumSmoothingComponentEquiv V c.val :=
  W.erasureEdgeSumEquiv_apply_val V c

-- Use the circle equations for explicit rewriting so generic inverse cancellation can simplify
-- a compound application before the circle constructor is rewritten.
/-- An original positive circle of the left summand stays in that summand. -/
theorem eraseZeroLabelsSumIso_circle_original_inl
    (c : {c : W.Circle // 0 < W.circleLabel c}) :
    (W.eraseZeroLabelsSumIso V).circle (Sum.inl ⟨Sum.inl c.val, c.property⟩) =
      Sum.inl (Sum.inl c) :=
  W.erasureCircleSumEquiv_apply_original_inl V c

/-- An original positive circle of the right summand stays in that summand. -/
theorem eraseZeroLabelsSumIso_circle_original_inr
    (c : {c : V.Circle // 0 < V.circleLabel c}) :
    (W.eraseZeroLabelsSumIso V).circle (Sum.inl ⟨Sum.inr c.val, c.property⟩) =
      Sum.inr (Sum.inl c) :=
  W.erasureCircleSumEquiv_apply_original_inr V c

/-- A circle created by smoothing in the left summand comes from the same component there. -/
theorem eraseZeroLabelsSumIso_circle_smoothed_inl
    (c : {c : W.SmoothingComponent // ¬ W.HasSmoothingEndpoint c false}) :
    (W.eraseZeroLabelsSumIso V).circle
        (Sum.inr ⟨(W.sumSmoothingComponentEquiv V).symm (Sum.inl c.val), by
          simpa only [hasSmoothingEndpoint_sum_iff, Equiv.apply_symm_apply, Sum.elim_inl]
            using c.property⟩) = Sum.inl (Sum.inr c) :=
  W.erasureCircleSumEquiv_apply_smoothed_inl V _ (Equiv.apply_symm_apply _ _)

/-- A circle created by smoothing in the right summand comes from the same component there. -/
theorem eraseZeroLabelsSumIso_circle_smoothed_inr
    (c : {c : V.SmoothingComponent // ¬ V.HasSmoothingEndpoint c false}) :
    (W.eraseZeroLabelsSumIso V).circle
        (Sum.inr ⟨(W.sumSmoothingComponentEquiv V).symm (Sum.inr c.val), by
          simpa only [hasSmoothingEndpoint_sum_iff, Equiv.apply_symm_apply, Sum.elim_inr]
            using c.property⟩) = Sum.inr (Sum.inr c) :=
  W.erasureCircleSumEquiv_apply_smoothed_inr V _ (Equiv.apply_symm_apply _ _)

end Sum

@[simp] theorem isRetainedVertex_reverse (v : W.Vertex) :
    W.reverse.IsRetainedVertex v ↔ W.IsRetainedVertex v := by
  simp only [isRetainedVertex_iff]
  refine forall_congr' fun i ↦ ?_
  rw [ClosedWeb.reverse_ends_apply W.toClosedWeb (v, i)]

@[simp] theorem smoothsTo_reverse_iff (e g : W.PositiveEdge) :
    W.reverse.SmoothsTo e g ↔ W.SmoothsTo g e := by
  simp only [smoothsTo_iff, ClosedWeb.target_reverse, ClosedWeb.source_reverse,
    isRetainedVertex_reverse]
  exact ⟨fun ⟨h, hp⟩ ↦ ⟨h.symm, h ▸ hp⟩, fun ⟨h, hp⟩ ↦ ⟨h.symm, h ▸ hp⟩⟩

/-- Reversal reverses each smoothing step and preserves its unoriented component. -/
def smoothingComponentReverseEquiv : W.reverse.SmoothingComponent ≃ W.SmoothingComponent where
  toFun := Quot.lift W.smoothingComponent fun e g h ↦
    ((W.smoothsTo_reverse_iff e g).mp h).smoothingComponent_eq.symm
  invFun := Quot.lift W.reverse.smoothingComponent fun e g h ↦
    ((W.smoothsTo_reverse_iff g e).mpr h).smoothingComponent_eq.symm
  left_inv := by
    intro c
    induction c using Quot.inductionOn
    rfl
  right_inv := by
    intro c
    induction c using Quot.inductionOn
    rfl

@[simp] theorem smoothingComponentReverseEquiv_smoothingComponent (e : W.PositiveEdge) :
    W.smoothingComponentReverseEquiv (W.reverse.smoothingComponent e) =
      W.smoothingComponent e := (rfl)

@[simp] theorem hasSmoothingEndpoint_reverse (c : W.reverse.SmoothingComponent) (b : Bool) :
    W.reverse.HasSmoothingEndpoint c b ↔
      W.HasSmoothingEndpoint (W.smoothingComponentReverseEquiv c) (!b) := by
  simp only [hasSmoothingEndpoint_iff, ClosedWeb.incident_reverse, isRetainedVertex_reverse]
  refine exists_congr fun e ↦ ?_
  rw [← W.smoothingComponentReverseEquiv.injective.eq_iff,
    smoothingComponentReverseEquiv_smoothingComponent]

@[simp] theorem smoothingLabel_reverse (c : W.reverse.SmoothingComponent) :
    W.reverse.smoothingLabel c = W.smoothingLabel (W.smoothingComponentReverseEquiv c) := by
  induction c using Quot.inductionOn
  rfl

/-- Zero-label erasure commutes with orientation reversal, reversing the smoothed paths
and retaining their labels. -/
def eraseZeroLabelsReverseIso : W.reverse.eraseZeroLabels.Iso W.eraseZeroLabels.reverse where
  vertex := Equiv.subtypeEquivRight W.isRetainedVertex_reverse
  edge := W.smoothingComponentReverseEquiv.subtypeEquiv fun c ↦
    (W.hasSmoothingEndpoint_reverse c false).trans (W.hasSmoothingEndpoint_false_iff_true _).symm
  circle := Equiv.sumCongr (Equiv.refl _) (W.smoothingComponentReverseEquiv.subtypeEquiv fun c ↦
    ((W.hasSmoothingEndpoint_reverse c false).trans
      (W.hasSmoothingEndpoint_false_iff_true _).symm).not)
  map_ends := by
    rintro ⟨v, i⟩
    rw [ClosedWeb.reverse_ends_apply W.eraseZeroLabels.toClosedWeb]
    have h := ClosedWeb.reverse_ends_apply W.toClosedWeb (v.val, i)
    apply Prod.ext
    · apply Subtype.ext
      simp only [Equiv.subtypeEquiv_apply, erasureEnds_apply_edge,
        smoothingComponentReverseEquiv_smoothingComponent]
      exact congrArg W.smoothingComponent (Subtype.ext (congrArg Prod.fst h).symm)
    · simp only [erasureEnds_apply_orientation]
      exact (congrArg Prod.snd h).symm
  edgeLabel_edge c := (W.smoothingLabel_reverse c.val).symm
  circleLabel_circle := by
    rintro (c | c)
    · rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, reverse_circleLabel]
      apply PNat.coe_inj.mp
      rw [W.eraseZeroLabels_circleLabel_inl, W.reverse.eraseZeroLabels_circleLabel_inl,
        W.reverse_circleLabel]
    · rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.subtypeEquiv_apply]
      exact (W.smoothingLabel_reverse c.val).symm

theorem eraseZeroLabelsReverseIso_vertex (v : W.reverse.ErasedVertex) :
    (W.eraseZeroLabelsReverseIso.vertex v).val = v.val := (rfl)

theorem eraseZeroLabelsReverseIso_edge (c : W.reverse.ErasedEdge) :
    (W.eraseZeroLabelsReverseIso.edge c).val = W.smoothingComponentReverseEquiv c.val := (rfl)

/-- Reversal fixes the original positive circle occurrences. -/
theorem eraseZeroLabelsReverseIso_circle_inl (c : {c : W.Circle // 0 < W.circleLabel c}) :
    W.eraseZeroLabelsReverseIso.circle (Sum.inl c) = Sum.inl c := (rfl)

/-- Reversal sends a circle created by smoothing to the component with reversed steps. -/
theorem eraseZeroLabelsReverseIso_circle_inr
    (c : {c : W.reverse.SmoothingComponent // ¬ W.reverse.HasSmoothingEndpoint c false}) :
    W.eraseZeroLabelsReverseIso.circle (Sum.inr c) =
      Sum.inr ⟨W.smoothingComponentReverseEquiv c.val, by
        exact fun h ↦ c.property ((W.hasSmoothingEndpoint_reverse c.val false).mpr
          ((W.hasSmoothingEndpoint_false_iff_true _).mp h))⟩ := (rfl)

end TauCeti.LabeledClosedWeb
