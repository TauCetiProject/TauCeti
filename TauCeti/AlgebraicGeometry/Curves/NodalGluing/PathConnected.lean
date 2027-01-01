/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Connected

/-!
# Path-connected glued curves

The glued curve of a `FlagPairData` identifies the two points of each flag pair in the disjoint
union of its normalization components. `Connected.lean` characterizes its connected components by
the dual graph; this file gives the corresponding path-connectedness criterion. If `ι` is
nonempty, every normalization component is path-connected, and every two component indices are
joined by a chain of flag pairs (in either direction), then the glued curve is path-connected.

## Main results

* `TauCeti.NodalGluing.exists_path_gluedCurve`: any two points of the glued curve are joined by a
  path under the component and dual-graph hypotheses.
* `TauCeti.NodalGluing.pathConnectedSpace_gluedCurve`: the resulting `PathConnectedSpace` instance
  criterion.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  (d : FlagPairData ι Flag X)

/-- The relation on component indices: `i` is the first and `j` the second index of a flag pair. -/
def componentRel (i j : ι) : Prop := ∃ f : Flag, i = d.fst f ∧ j = d.snd f

/-- A path inside one normalization component, pushed to the glued curve. -/
private def componentPath (i : ι) [PathConnectedSpace (X i)] (x y : X i) :
    Path (Quotient.mk (gluedRelSetoid d) ⟨i, x⟩)
      (Quotient.mk (gluedRelSetoid d) ⟨i, y⟩) :=
  (PathConnectedSpace.somePath x y).map
    ((continuous_quotient_mk' (s := gluedRelSetoid d)).comp
      (continuous_sigmaMk (σ := X) (i := i)))

/-- A path through a flag pair: inside the first component to the first flag point, then inside
the second component from the second flag point. -/
private lemma exists_path_of_flag [∀ i, PathConnectedSpace (X i)] (f : Flag)
    (x : X (d.fst f)) (y : X (d.snd f)) :
    Nonempty (Path (Quotient.mk (gluedRelSetoid d) ⟨d.fst f, x⟩)
      (Quotient.mk (gluedRelSetoid d) ⟨d.snd f, y⟩)) := by
  let p₁ : Path (Quotient.mk (gluedRelSetoid d) ⟨d.fst f, x⟩)
      (Quotient.mk (gluedRelSetoid d) (fstPoint d f)) :=
    (componentPath d (d.fst f) x (d.fstPt f)).cast rfl (by simp [fstPoint_def])
  let p₂ : Path (Quotient.mk (gluedRelSetoid d) (sndPoint d f))
      (Quotient.mk (gluedRelSetoid d) ⟨d.snd f, y⟩) :=
    (componentPath d (d.snd f) (d.sndPt f) y).cast
      (by simp [sndPoint_def]) rfl
  have hnode : Quotient.mk (gluedRelSetoid d) (fstPoint d f) =
      Quotient.mk (gluedRelSetoid d) (sndPoint d f) :=
    Quotient.sound (gluedRelSetoid_fstPoint_sndPoint d f)
  exact ⟨p₁.trans (p₂.cast hnode rfl)⟩

/-- **Any two points of the glued curve are joined by a path** when the components are
path-connected and the dual graph (with undirected edges) is connected. -/
theorem exists_path_gluedCurve [Nonempty ι] [∀ i, PathConnectedSpace (X i)]
    (hconn : ∀ i j, Relation.EqvGen (componentRel d) i j)
    (x y : GluedCurve d) : Nonempty (Path x y) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      have hpath : ∀ {i j : ι}, Relation.EqvGen (componentRel d) i j →
          ∀ (a : X i) (b : X j),
            Nonempty (Path (Quotient.mk (gluedRelSetoid d) ⟨i, a⟩)
              (Quotient.mk (gluedRelSetoid d) ⟨j, b⟩)) := by
        intro i j h
        induction h with
        | rel i j h =>
            rcases h with ⟨f, rfl, rfl⟩
            intro a b
            exact exists_path_of_flag d f a b
        | refl i =>
            intro a b
            exact ⟨componentPath d i a b⟩
        | symm i j _ ih =>
            intro a b
            rcases ih b a with ⟨γ⟩
            exact ⟨γ.symm⟩
        | trans i j k _ _ ih₁ ih₂ =>
            intro a b
            let z : X j := (PathConnectedSpace.nonempty (X := X j)).some
            rcases ih₁ a z with ⟨γ₁⟩
            rcases ih₂ z b with ⟨γ₂⟩
            exact ⟨γ₁.trans γ₂⟩
      exact hpath (hconn x.1 y.1) x.2 y.2

/-- **Path-connectedness criterion for the glued curve.** If `ι` is nonempty, every normalization
component is path-connected, and any two component indices are joined by a chain of flag pairs in
either direction, then the glued curve is path-connected. -/
theorem pathConnectedSpace_gluedCurve [Nonempty ι] [∀ i, PathConnectedSpace (X i)]
    (hconn : ∀ i j, Relation.EqvGen (componentRel d) i j) :
    PathConnectedSpace (GluedCurve d) where
  nonempty :=
    ⟨Quotient.mk (gluedRelSetoid d)
      ⟨Classical.choice ‹Nonempty ι›, (PathConnectedSpace.nonempty (X := X _)).some⟩⟩
  joined x y := exists_path_gluedCurve d hconn x y

end TauCeti.NodalGluing
