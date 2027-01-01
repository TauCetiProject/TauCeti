/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.CategoryTheory.PathCategory.Basic
public import TauCeti.Combinatorics.Quiver.Symmetric
public import TauCeti.KnotTheory.PDCode.Oriented.Mark
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Component

/-!
# Marked Reidemeister moves

When a move cuts an arc, keep the mark on the piece incident to the old outgoing half-edge.
When it consumes one or two labelled circles, use the distinguished outgoing slots of
the new strands from the corresponding component bijections. These conventions specify a
forward move at every mark. To undo a move from a different piece one first slides the mark
along its component.

`ReidemeisterPath.exists_basedReidemeisterPath_iff` characterizes the words admitting a lift
between prescribed marks. It uses `ReidemeisterPath.componentEquiv` for the exact underlying
word. This lets a comparison of marked complexes distinguish two sequences of moves between
the same diagrams.
-/

public noncomputable section

namespace TauCeti.OrientedPDCode

open PDCode Mark

variable {x y z : Σ n, OrientedPDCode n}

namespace ReidemeisterMove

/-- Transport an arc mark using its outgoing endpoint. A cut arc retains its initial piece.
In the third move the outgoing endpoint follows the local rewire. -/
def mapArcMark : ∀ {x y : Σ n, OrientedPDCode n}, ReidemeisterMove x y →
    {a // x.2.orientation a = true} → y.2.Mark
  | _, _, .relabel D half cross, a =>
    onArc _ (half a.val)
  | _, _, .rotateCrossing D i, a =>
    onArc _ a.val
  | _, _, .reidemeisterOne D h b, a =>
    onArc _ (halfEdgeSuccEquiv _ (.inl a.val))
  | _, _, .adjoinKink D o b, a =>
    onArc _ (halfEdgeSuccEquiv _ (.inl a.val))
  | _, _, .insertClasp D p q b hqp hqe _, a =>
    onArc _ (halfEdgeSuccEquiv _ (.inl (halfEdgeSuccEquiv _ (.inl a.val))))
  | _, _, .insertCircleClasp D p o b, a =>
    onArc _ (halfEdgeSuccEquiv _ (.inl (halfEdgeSuccEquiv _ (.inl a.val))))
  | _, _, .adjoinTwoCircleClasp D o₁ o₂ b, a =>
    onArc _ (disjointUnionHalfEdgeEquiv _ 2 (.inl a.val))
  | _, _, .reidemeisterThree D c _, a =>
    onArc _ (D.reidemeisterThreePerm c a.val)

attribute [simp] mapArcMark.eq_1 mapArcMark.eq_2 mapArcMark.eq_3 mapArcMark.eq_4
  mapArcMark.eq_5 mapArcMark.eq_6 mapArcMark.eq_7 mapArcMark.eq_8

/-- Transport a labelled circle mark. The final label in a circle kink or circle-arc clasp,
and the final two labels in a two-circle clasp, follow their new crossing-bearing strands.
Earlier labels keep their indices even when their orientation bits agree. -/
def mapCircleMark : ∀ {x y : Σ n, OrientedPDCode n}, ReidemeisterMove x y →
    Fin x.2.crossinglessComponentCount → y.2.Mark
  | _, _, .relabel D half cross, j => onCircle _ (Fin.cast (by simp) j)
  | _, _, .rotateCrossing D i, j => onCircle _ (Fin.cast (by simp) j)
  | _, _, .reidemeisterOne D h b, j => onCircle _ (Fin.cast (by simp) j)
  | _, _, .adjoinKink D o b, j =>
    Fin.lastCases (motive := fun _ ↦ (D.adjoinKink o b).Mark)
      (onArc _ (halfEdgeSuccEquiv _ (.inr (if o then 1 else 0))))
      (fun i ↦ onCircle _ (Fin.cast (by simp) i))
      (Fin.cast (show _ = D.crossinglessComponentCount + 1 by simp) j)
  | _, _, .insertClasp D p q b hqp hqe _, j => onCircle _ (Fin.cast (by simp) j)
  | _, _, .insertCircleClasp D p o b, j =>
    Fin.lastCases (motive := fun _ ↦ (D.insertCircleClasp p o b).Mark)
      (onArc _ (halfEdgeSuccEquiv _ (.inl (halfEdgeSuccEquiv _ (.inr (if o then 3 else 1))))))
      (fun i ↦ onCircle _ (Fin.cast (by simp) i))
      (Fin.cast (show _ = D.crossinglessComponentCount + 1 by simp) j)
  | _, _, .adjoinTwoCircleClasp D o₁ o₂ b, j =>
    Fin.lastCases (motive := fun _ ↦ (D.adjoinTwoCircleClasp o₁ o₂ b).Mark)
      (onArc _ (crossingSlotEquiv _ (Fin.natAdd _ 0, if o₂ then 3 else 1)))
      (Fin.lastCases (motive := fun _ ↦ (D.adjoinTwoCircleClasp o₁ o₂ b).Mark)
        (onArc _ (crossingSlotEquiv _ (Fin.natAdd _ 0, if o₁ then 2 else 0)))
        (fun i ↦ onCircle _ (Fin.cast (by simp) i)))
      (Fin.cast (show _ = D.crossinglessComponentCount + 2 by simp) j)
  | _, _, .reidemeisterThree D c _, j => onCircle _ (Fin.cast (by simp) j)

attribute [simp] mapCircleMark.eq_1 mapCircleMark.eq_2 mapCircleMark.eq_3 mapCircleMark.eq_4
  mapCircleMark.eq_5 mapCircleMark.eq_6 mapCircleMark.eq_7 mapCircleMark.eq_8

/-- The target mark for the based move with source mark `p`. -/
def mapMark (e : ReidemeisterMove x y) (p : x.2.Mark) : y.2.Mark :=
  Sum.elim e.mapArcMark e.mapCircleMark (x.2.markEquiv.symm p)

section

variable {n : ℕ} {D : OrientedPDCode n} (e : ReidemeisterMove ⟨n, D⟩ y)

@[simp] theorem mapMark_onArc_of_outgoing (a : Fin (4 * n)) (ha : D.orientation a = true) :
    e.mapMark (onArc D.toPDCode a) = e.mapArcMark ⟨a, ha⟩ := by
  rw [mapMark, markEquiv_symm_onArc_of_outgoing _ _ ha, Sum.elim_inl]

@[simp] theorem mapMark_onArc_of_incoming (a : Fin (4 * n)) (ha : D.orientation a = false) :
    e.mapMark (onArc D.toPDCode a) = e.mapArcMark ⟨D.edgePair.val a, by simp [ha]⟩ := by
  rw [← onArc_edgePair a, mapMark_onArc_of_outgoing _ _ (by simp [ha])]

@[simp] theorem mapMark_onCircle (i : Fin D.crossinglessComponentCount) :
    e.mapMark (onCircle D.toPDCode i) = e.mapCircleMark i := by
  simp [mapMark]

end

@[simp] theorem componentOfMark_mapArcMark (e : ReidemeisterMove x y)
    (a : {a // x.2.orientation a = true}) :
    y.2.componentOfMark (e.mapArcMark a) = e.componentEquiv (x.2.componentOfOutgoing a) := by
  cases e with
  | adjoinKink D o b =>
    rw [componentEquiv_adjoinKink, adjoinKinkComponentEquiv_componentOfOutgoing]
    simp [← inl_crossingComponentOfHalfEdge]
  | reidemeisterThree D c h =>
    rw [componentEquiv_reidemeisterThree, reidemeisterThreeComponentEquiv_componentOfOutgoing]
    simp [← inl_crossingComponentOfHalfEdge]
  | _ => simp [← inl_crossingComponentOfHalfEdge]

@[simp] theorem componentOfMark_mapCircleMark (e : ReidemeisterMove x y)
    (i : Fin x.2.crossinglessComponentCount) :
    y.2.componentOfMark (e.mapCircleMark i) = e.componentEquiv (.inr i) := by
  cases e with
  | adjoinKink D o b =>
    obtain ⟨j, rfl⟩ := (finCongr (show D.crossinglessComponentCount + 1 =
      (D.adjoinCircle o).crossinglessComponentCount by simp)).surjective i
    cases j using Fin.lastCases
    all_goals simp [finCongr_apply, ← inl_crossingComponentOfHalfEdge]
  | insertCircleClasp D p o b =>
    obtain ⟨j, rfl⟩ := (finCongr (show D.crossinglessComponentCount + 1 =
      (D.adjoinCircle o).crossinglessComponentCount by simp)).surjective i
    cases j using Fin.lastCases
    all_goals simp [finCongr_apply, ← inl_crossingComponentOfHalfEdge,
      insertCircleClaspComponentEquiv_inr_last, insertCircleClaspComponentEquiv_inr_castSucc]
  | adjoinTwoCircleClasp D o₁ o₂ b =>
    obtain ⟨j, rfl⟩ := (finCongr (show D.crossinglessComponentCount + 2 =
      ((D.adjoinCircle o₁).adjoinCircle o₂).crossinglessComponentCount by simp)).surjective i
    cases j using Fin.lastCases
    case' cast j => cases j using Fin.lastCases
    all_goals simp [finCongr_apply, ← inl_crossingComponentOfHalfEdge,
      adjoinTwoCircleClaspComponentEquiv_inr_last,
      adjoinTwoCircleClaspComponentEquiv_inr_castSucc_last,
      adjoinTwoCircleClaspComponentEquiv_inr_castSucc_castSucc]
  | _ => simp [insertClaspComponentEquiv_inr, finCongr_apply]

/-- The chosen piece of a subdivided arc and each consumed circle label follow the
component bijection of the underlying move. -/
@[simp] theorem componentOfMark_mapMark (e : ReidemeisterMove x y) (p : x.2.Mark) :
    y.2.componentOfMark (e.mapMark p) = e.componentEquiv (x.2.componentOfMark p) := by
  obtain ⟨n, D⟩ := x
  obtain ⟨a | i, rfl⟩ := D.markEquiv.surjective p
  · rw [markEquiv_inl, mapMark_onArc_of_outgoing _ _ a.property, componentOfMark_mapArcMark,
      componentOfMark_onArc, inl_crossingComponentOfHalfEdge]
  · rw [markEquiv_inr, mapMark_onCircle, componentOfMark_mapCircleMark, componentOfMark_onCircle]

end ReidemeisterMove

/-- The vertices of the based move quiver are oriented diagrams equipped with a mark. -/
@[ext]
structure BasedReidemeisterQuiver where
  /-- The diagram, with its crossing count. -/
  diagram : Σ n, OrientedPDCode n
  /-- The marked arc or crossing-free label. -/
  mark : diagram.2.Mark

/-- A based move, its inverse, or a slide. Inverse moves start on the specified piece.
Keeping slides as separate letters records the route to that piece. -/
inductive BasedStep : BasedReidemeisterQuiver → BasedReidemeisterQuiver → Type
  /-- A move together with the source mark and its specified transport. -/
  | forward {x y : Σ n, OrientedPDCode n} (e : ReidemeisterMove x y) (p : x.2.Mark) :
    BasedStep ⟨x, p⟩ ⟨y, e.mapMark p⟩
  /-- Undo the same based move. -/
  | backward {x y : Σ n, OrientedPDCode n} (e : ReidemeisterMove x y) (p : x.2.Mark) :
    BasedStep ⟨y, e.mapMark p⟩ ⟨x, p⟩
  /-- Slide through a crossing without changing the diagram. -/
  | slide {x : Σ n, OrientedPDCode n} {p q : x.2.Mark} (e : x.2.MarkSlide p q) :
    BasedStep ⟨x, p⟩ ⟨x, q⟩

instance : Quiver BasedReidemeisterQuiver := ⟨BasedStep⟩

/-- A word of based moves and slides. The empty word, concatenation and reversal are
`Quiver.Path.nil`, `Quiver.Path.comp` and `Quiver.Path.reverse`. -/
abbrev BasedReidemeisterPath (a b : BasedReidemeisterQuiver) := Quiver.Path a b

variable {a b c : BasedReidemeisterQuiver}

namespace BasedStep

/-- Reverse a move or slide, retaining its parameters. -/
def symm : ∀ {a b}, BasedStep a b → BasedStep b a
  | _, _, .forward e p => .backward e p
  | _, _, .backward e p => .forward e p
  | _, _, .slide e => .slide e.symm

attribute [simp] symm.eq_1 symm.eq_2 symm.eq_3

@[simp] theorem symm_symm (e : BasedStep a b) : e.symm.symm = e := by
  cases e <;> simp

instance : Quiver.HasInvolutiveReverse BasedReidemeisterQuiver where
  reverse' := symm
  inv' := symm_symm

@[simp] theorem reverse_eq_symm (e : BasedStep a b) :
    Quiver.reverse (V := BasedReidemeisterQuiver) e = e.symm := (rfl)

/-- A slide contributes the empty word to the unmarked path. -/
def forget : ∀ {a b}, BasedStep a b → ReidemeisterPath a.diagram b.diagram
  | _, _, .forward e _ => e.toPath
  | _, _, .backward e _ => e.toPath.reverse
  | _, _, .slide _ => .nil

attribute [simp] forget.eq_1 forget.eq_2 forget.eq_3

/-- Forgetting the mark respects reversal of a letter. -/
@[simp] theorem forget_symm (e : BasedStep a b) : e.symm.forget = e.forget.reverse := by
  cases e <;> simp only [symm, forget, Quiver.Path.reverse]
  exact (Quiver.Path.reverse_reverse (V := Quiver.Symmetrify ReidemeisterQuiver) _).symm

/-- Each based step carries the selected component to the selected component. -/
@[simp] theorem componentEquiv_forget_apply (e : BasedStep a b) :
    e.forget.componentEquiv (a.diagram.2.componentOfMark a.mark) =
      b.diagram.2.componentOfMark b.mark := by
  cases e with
  | forward e p => simp
  | backward e p => simp
  | slide e => simpa using componentOfMark_eq_of_markSlide _ e

end BasedStep

namespace BasedReidemeisterPath

open CategoryTheory (Paths)

private def forgetPrefunctor :
    BasedReidemeisterQuiver ⥤q Paths (Quiver.Symmetrify ReidemeisterQuiver) where
  obj a := a.diagram
  map e := BasedStep.forget e

/-- Remove the marks and slides, retaining the exact unmarked word. -/
def forget (w : BasedReidemeisterPath a b) : ReidemeisterPath a.diagram b.diagram :=
  (Paths.lift forgetPrefunctor).map w

/-- Forgetting the empty word gives the identity word. -/
@[simp] theorem forget_nil (a : BasedReidemeisterQuiver) :
    forget (.nil : BasedReidemeisterPath a a) = .nil := (rfl)

@[simp] theorem forget_cons (w : BasedReidemeisterPath a b) (e : BasedStep b c) :
    forget (w.cons e) = (forget w).comp e.forget := (rfl)

@[simp] theorem forget_toPath (e : BasedStep a b) :
    forget (Quiver.Hom.toPath (V := BasedReidemeisterQuiver) e) = e.forget :=
  Paths.lift_toPath forgetPrefunctor e

/-- Forgetting marks respects concatenation. -/
@[simp] theorem forget_comp (w : BasedReidemeisterPath a b) (v : BasedReidemeisterPath b c) :
    forget (w.comp v) = (forget w).comp (forget v) :=
  (Paths.lift forgetPrefunctor).map_comp w v

/-- Forgetting marks respects reversal. -/
@[simp] theorem forget_reverse (w : BasedReidemeisterPath a b) :
    forget w.reverse = (forget w).reverse := by
  induction w with
  | nil => simp
  | cons w e ih =>
    simpa [ih] using (Quiver.Path.reverse_comp (V := Quiver.Symmetrify ReidemeisterQuiver)
      (forget w) (BasedStep.forget e)).symm

/-- The selected component follows the component bijection of the entire word. -/
@[simp] theorem componentEquiv_forget_apply (w : BasedReidemeisterPath a b) :
    (forget w).componentEquiv (a.diagram.2.componentOfMark a.mark) =
      b.diagram.2.componentOfMark b.mark := by
  induction w with
  | nil => simp
  | cons w e ih =>
    rw [forget_cons, ReidemeisterPath.componentEquiv_comp, Equiv.trans_apply, ih,
      BasedStep.componentEquiv_forget_apply]

end BasedReidemeisterPath

/-- Include slides in the based move quiver. The object map is exposed so that
`Prefunctor.mapPath` gives a based word with the original marks as endpoints. -/
@[expose] def slidePrefunctor (x : Σ n, OrientedPDCode n) :
    x.2.MarkSlideQuiver ⥤q BasedReidemeisterQuiver where
  obj p := ⟨x, p⟩
  map e := BasedStep.slide e

@[simp] theorem slidePrefunctor_obj (x : Σ n, OrientedPDCode n) (p : x.2.Mark) :
    (slidePrefunctor x).obj p = ⟨x, p⟩ := (rfl)

@[simp] theorem slidePrefunctor_map (x : Σ n, OrientedPDCode n) {p q : x.2.Mark}
    (e : x.2.MarkSlide p q) :
    (slidePrefunctor x).map e = BasedStep.slide (x := x) e := (rfl)

/-- Including slides commutes with reversal, also on words by `Prefunctor.mapPath_reverse`. -/
instance (x : Σ n, OrientedPDCode n) : (slidePrefunctor x).MapReverse where
  map_reverse' _ := rfl

/-- A word consisting only of slides projects to the empty word. -/
@[simp] theorem BasedReidemeisterPath.forget_slidePrefunctor_mapPath
    {p q : x.2.Mark} (w : x.2.MarkSlidePath p q) :
    BasedReidemeisterPath.forget ((slidePrefunctor x).mapPath w) = .nil := by
  induction w with
  | nil => rfl
  | cons w e ih =>
    erw [Prefunctor.mapPath_cons, BasedReidemeisterPath.forget_cons, ih]
    rfl

/-- A prescribed word of moves lifts to the chosen endpoint marks, allowing interspersed
slides, exactly when its component bijection takes the first marked component to the second.
This preserves every move parameter and the order and directions of the moves. -/
theorem ReidemeisterPath.exists_basedReidemeisterPath_iff (w : ReidemeisterPath x y)
    (p : x.2.Mark) (q : y.2.Mark) :
    (∃ v : BasedReidemeisterPath ⟨x, p⟩ ⟨y, q⟩, v.forget = w) ↔
      w.componentEquiv (x.2.componentOfMark p) = y.2.componentOfMark q := by
  constructor
  · rintro ⟨v, rfl⟩
    exact v.componentEquiv_forget_apply
  · -- Path induction exposes the underlying sigma type of the symmetrized quiver.
    -- Use erw to match the component laws through the quiver type synonyms.
    induction w with
    | nil =>
      intro h
      erw [ReidemeisterPath.componentEquiv_nil, Equiv.refl_apply] at h
      obtain ⟨s⟩ := (x.2.nonempty_markSlidePath_iff p q).mpr h
      exact ⟨(slidePrefunctor x).mapPath s, BasedReidemeisterPath.forget_slidePrefunctor_mapPath s⟩
    | @cons y z w f ih =>
      rcases f with e | e
      · intro h
        obtain ⟨r, hr⟩ := y.2.componentOfMark_surjective
          ((ReidemeisterPath.componentEquiv w) (x.2.componentOfMark p))
        obtain ⟨v, hv⟩ := ih r hr.symm
        have he : z.2.componentOfMark (e.mapMark r) = z.2.componentOfMark q := by
          rw [ReidemeisterMove.componentOfMark_mapMark, hr]
          erw [ReidemeisterPath.componentEquiv_cons_toPos, Equiv.trans_apply] at h
          exact h
        obtain ⟨s⟩ := (z.2.nonempty_markSlidePath_iff _ _).mpr he
        refine ⟨(v.cons (BasedStep.forward e r)).comp ((slidePrefunctor z).mapPath s), ?_⟩
        erw [BasedReidemeisterPath.forget_comp,
          BasedReidemeisterPath.forget_slidePrefunctor_mapPath,
          BasedReidemeisterPath.forget_cons, hv, BasedStep.forget, ReidemeisterMove.toPath_def]
        rfl
      · intro h
        have he : ReidemeisterPath.componentEquiv w (x.2.componentOfMark p) =
            y.2.componentOfMark (e.mapMark q) := by
          rw [ReidemeisterMove.componentOfMark_mapMark, ← Equiv.symm_apply_eq]
          erw [ReidemeisterPath.componentEquiv_cons_toNeg, Equiv.trans_apply] at h
          exact h
        obtain ⟨v, hv⟩ := ih (e.mapMark q) he
        refine ⟨v.cons (BasedStep.backward e q), ?_⟩
        rw [BasedReidemeisterPath.forget_cons, hv, BasedStep.forget, ReidemeisterMove.toPath_def]
        rfl

end TauCeti.OrientedPDCode
