/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.WebExpr.Basic
public import TauCeti.KnotTheory.Foam.WebWithBoundary.Composition

/-!
# The finite-incidence interpretation of web expressions

`WebExpr.toWeb` interprets a raw web expression `WebExpr Λ s t` as the finite labelled web
`WebWithBoundary Λ s t` it describes. Identity strands, cups, caps, merges and splits become the
corresponding elementary webs, side-by-side placement becomes `WebWithBoundary.tensor`, and
stacking becomes `WebWithBoundary.comp`, which joins edges across the middle word and turns the
edges closing up there into vertex-free circles. A closed expression thus gives a labelled closed
web, `WebExpr.toClosedWeb`.

The interpretation keeps exactly the trivalent vertices of the expression: their number is
`WebExpr.vertexCount`. The planar positions of the generators are forgotten, except through the
cyclic orders at the vertices. In particular a cup followed by a cap is a single vertex-free
circle with the label of its strand, rather than the empty web.

The generators and their composition follow Goertz–Marino–Wedrich, *Monoidal 2-categories from
foam evaluation*, arXiv:2602.11120v1, Definition 4.2 and Construction 4.6, with the finite
incidence records of their Definition 3.4.
-/

public section

namespace TauCeti

universe u

namespace WebExpr

variable {Λ : Type u} [Add Λ] {s t r : WebBoundary Λ}

/-- The finite labelled web described by a raw web expression. -/
noncomputable def toWeb : {s t : WebBoundary Λ} → WebExpr Λ s t → WebWithBoundary Λ s t
  | _, _, .id s => .id s
  | _, _, .cup a b => .cup a b
  | _, _, .cap a b => .cap a b
  | _, _, .merge h => .merge h
  | _, _, .split h => .split h
  | _, _, .comp f g => f.toWeb.comp g.toWeb
  | _, _, .tensor f g => f.toWeb.tensor g.toWeb

@[simp] theorem toWeb_id (s : WebBoundary Λ) : (id s).toWeb = .id s := (rfl)

@[simp] theorem toWeb_cup (a : Λ) (b : Bool) : (cup a b).toWeb = .cup a b := (rfl)

@[simp] theorem toWeb_cap (a : Λ) (b : Bool) : (cap a b).toWeb = .cap a b := (rfl)

@[simp] theorem toWeb_merge {a b c : Λ} (h : a + b = c) : (merge h).toWeb = .merge h := (rfl)

@[simp] theorem toWeb_split {a b c : Λ} (h : a + b = c) : (split h).toWeb = .split h := (rfl)

@[simp] theorem toWeb_comp (f : WebExpr Λ s t) (g : WebExpr Λ t r) :
    (comp f g).toWeb = f.toWeb.comp g.toWeb := (rfl)

@[simp] theorem toWeb_tensor {s' t'} (f : WebExpr Λ s t) (g : WebExpr Λ s' t') :
    (tensor f g).toWeb = f.toWeb.tensor g.toWeb := (rfl)

/-- Transporting an expression along equalities of its boundary words transports its web. -/
theorem toWeb_cast_heq {s' t' : WebBoundary Λ} (hs : s = s') (ht : t = t') (f : WebExpr Λ s t) :
    HEq (f.cast hs ht).toWeb f.toWeb := by
  subst hs ht
  rw [cast_rfl]

/-- **The interpretation keeps the trivalent vertices.** The merges and splits of the web of
an expression are its vertex occurrences. -/
theorem card_merge_add_card_split_toWeb (f : WebExpr Λ s t) :
    Nat.card f.toWeb.Merge + Nat.card f.toWeb.Split = f.vertexCount := by
  induction f with
  | id s => simp
  | cup a b => simp
  | cap a b => simp
  | merge h => simp
  | split h => simp
  | comp f g hf hg => simp only [toWeb_comp, WebWithBoundary.card_merge_comp,
      WebWithBoundary.card_split_comp, vertexCount_comp, ← hf, ← hg]; omega
  | tensor f g hf hg => simp only [toWeb_tensor, WebWithBoundary.card_merge_tensor,
      WebWithBoundary.card_split_tensor, vertexCount_tensor, ← hf, ← hg]; omega

/-- The labelled closed web described by a closed web expression. -/
noncomputable def toClosedWeb (f : WebExpr Λ [] []) : LabeledClosedWeb.{0} Λ :=
  f.toWeb.toClosedWeb

theorem toClosedWeb_def (f : WebExpr Λ [] []) : f.toClosedWeb = f.toWeb.toClosedWeb := (rfl)

/-- The closed web of a closed expression has one vertex for each trivalent vertex
occurrence. -/
theorem card_vertex_toClosedWeb (f : WebExpr Λ [] []) :
    Nat.card f.toClosedWeb.Vertex = f.vertexCount := by
  rw [toClosedWeb_def, WebWithBoundary.card_vertex_toClosedWeb, card_merge_add_card_split_toWeb]

/-- **A cup followed by a cap is one circle.** The closed web of `WebExpr.circle a b` is a
single vertex-free circle labelled `a`, not the empty web. -/
theorem nonempty_iso_toClosedWeb_circle_circle (a : Λ) (b : Bool) :
    Nonempty ((circle a b).toClosedWeb.Iso (LabeledClosedWeb.circle.{0} a)) := by
  rw [toClosedWeb_def, circle_def, toWeb_comp, toWeb_cup, toWeb_cap]
  exact WebWithBoundary.nonempty_iso_toClosedWeb_comp_cup_cap_circle a b

/-- The closed webs of a circle and of the empty expression are not isomorphic. -/
theorem not_nonempty_iso_toClosedWeb_circle_id (a : Λ) (b : Bool) :
    ¬Nonempty ((circle a b).toClosedWeb.Iso (id ([] : WebBoundary Λ)).toClosedWeb) := by
  rintro ⟨e⟩
  obtain ⟨c⟩ := nonempty_iso_toClosedWeb_circle_circle a b
  simp only [toClosedWeb_def, toWeb_id] at e
  exact isEmptyElim (e.circle (c.symm.circle PUnit.unit))

end WebExpr

end TauCeti
