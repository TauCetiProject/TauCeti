/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Reduce
public import TauCeti.KnotTheory.Foam.WebExpr.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Word duals and closure of web expressions

The dual of a signed boundary word, given by `FreeGroup.invRev`, reverses its order
and every strand direction.
`WebExpr.cupWord` and `WebExpr.capWord` join a word to its dual by nested, crossing-free
cups and caps. They are explicit raw expressions, with no categorical or skein relations
imposed. `WebExpr.closure f g` closes two parallel expressions by reflecting the second,
stacking, and joining the matching boundary ends. Thus open boundaries never serve as
closed webs merely by taking their disjoint union.

The vertex and extremum counts record precisely the generators introduced by closure.
For one identity strand on each side there are no vertices and exactly two extrema;
for empty boundaries no cups or caps are inserted. Incidence interpretation and passage
from these expressions to abstract closed webs are separate constructions.

The nested cups and caps follow H. Goertz, L. Marino and P. Wedrich,
*Monoidal 2-categories from foam evaluation*, arXiv:2602.11120v1, Construction 4.9.
-/

public section

namespace TauCeti

universe u

namespace WebBoundary

variable {Λ : Type u}

/-- Duality negates the signed label weight. -/
@[simp] theorem weight_invRev [AddGroup Λ] (s : WebBoundary Λ) :
    weight (FreeGroup.invRev s) = -weight s := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rcases x with ⟨a, b⟩
    rw [FreeGroup.invRev_cons, weight_append, ih]
    cases b <;> simp [FreeGroup.invRev, neg_add_rev]

end WebBoundary

namespace WebExpr

variable {Λ : Type u} [Add Λ] {s t : WebBoundary Λ}

/-- Nested cups join an arbitrary word to its reversed, oppositely directed dual. -/
def cupWord : (s : WebBoundary Λ) → WebExpr Λ [] (s ++ FreeGroup.invRev s)
  | [] => (id []).cast rfl (by simp)
  | (a, b) :: s =>
    comp (cup a b) (((cupWord s).inContext [(a, b)] [(a, !b)]).cast
      (by simp) (by simp [FreeGroup.invRev, List.append_assoc]))

/-- The empty word requires no cup. -/
theorem cupWord_nil : cupWord ([] : WebBoundary Λ) = (id []).cast rfl (by simp) := (rfl)

/-- The first strand gives the outer cup; the remaining cups lie between its two ends. -/
theorem cupWord_cons (a : Λ) (b : Bool) (s : WebBoundary Λ) :
    cupWord ((a, b) :: s) =
      comp (cup a b) (((cupWord s).inContext [(a, b)] [(a, !b)]).cast
        (by simp) (by simp [FreeGroup.invRev, List.append_assoc])) := (rfl)

/-- Nested caps close a word followed by its dual. -/
def capWord (s : WebBoundary Λ) : WebExpr Λ (s ++ FreeGroup.invRev s) [] := (cupWord s).flip

/-- Word caps are the reflection of the chosen word cups. -/
theorem capWord_def (s : WebBoundary Λ) : capWord s = (cupWord s).flip := (rfl)

/-- Word cups have no trivalent vertices. -/
@[simp] theorem vertexCount_cupWord (s : WebBoundary Λ) : (cupWord s).vertexCount = 0 := by
  induction s with
  | nil => simp [cupWord]
  | cons x s ih =>
    rcases x with ⟨a, b⟩
    simp [cupWord, ih]

/-- There is one cup for each strand of the word. -/
@[simp] theorem extremumCount_cupWord (s : WebBoundary Λ) :
    (cupWord s).extremumCount = s.length := by
  induction s with
  | nil => simp [cupWord]
  | cons x s ih =>
    rcases x with ⟨a, b⟩
    simp [cupWord, ih, Nat.add_comm]

@[simp] theorem vertexCount_capWord (s : WebBoundary Λ) : (capWord s).vertexCount = 0 := by
  simp [capWord]

@[simp] theorem extremumCount_capWord (s : WebBoundary Λ) :
    (capWord s).extremumCount = s.length := by simp [capWord]

/-- The edge labels of the word cups are the labels of the word. -/
@[simp] theorem mem_labels_cupWord {a : Λ} (s : WebBoundary Λ) :
    a ∈ (cupWord s).labels ↔ a ∈ s.map Prod.fst := by
  induction s with
  | nil => simp [cupWord]
  | cons x s ih =>
    rcases x with ⟨c, b⟩
    simp only [cupWord_cons, inContext_def, labels_comp, labels_cast, labels_tensor, labels_cup,
      labels_id, List.mem_append, ih, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    tauto

/-- The edge labels of the word caps are the labels of the word. -/
@[simp] theorem mem_labels_capWord {a : Λ} (s : WebBoundary Λ) :
    a ∈ (capWord s).labels ↔ a ∈ s.map Prod.fst := by
  simp [capWord]

/-- Label transport commutes with word cups, up to the identification of the mapped dual word with
the dual of the mapped word. -/
@[simp] theorem map_cupWord {Λ' : Type*} [Add Λ'] (g : Λ →ₙ+ Λ') (s : WebBoundary Λ) :
    (cupWord s).map g = (cupWord (s.map (Prod.map g _root_.id))).cast List.map_nil.symm
      (by rw [List.map_append, FreeGroup.map_prodMap_invRev]) := by
  rw [← heq_iff_eq, heq_cast_iff]
  induction s with
  | nil =>
    rw [cupWord_nil, map_cast, map_id, cast_heq_iff]
    -- The mapped empty word is the empty word, by definition of `List.map`.
    change _ ≍ cupWord []
    rw [cupWord_nil, heq_cast_iff, List.map_nil]
  | cons x s ih =>
    rcases x with ⟨a, b⟩
    -- The mapped word is the mapped first letter followed by the mapped tail, by definition of
    -- `List.map`.
    change _ ≍ cupWord ((g a, b) :: s.map (Prod.map g _root_.id))
    simp only [cupWord_cons, inContext_def, map_comp, map_cup, map_cast, map_tensor, map_id]
    congr! 1
    · simp
    simp only [cast_heq_iff, heq_cast_iff]
    congr! 1
    · simp
    rw [cast_heq_iff]
    congr! 1
    simp [*]

/-- Label transport commutes with word caps, up to the identification of the mapped dual word with
the dual of the mapped word. -/
@[simp] theorem map_capWord {Λ' : Type*} [Add Λ'] (g : Λ →ₙ+ Λ') (s : WebBoundary Λ) :
    (capWord s).map g = (capWord (s.map (Prod.map g _root_.id))).cast
      (by rw [List.map_append, FreeGroup.map_prodMap_invRev]) List.map_nil.symm := by
  rw [capWord_def, map_flip, map_cupWord, flip_cast, capWord_def]

/-- Close an endomorphism by nested cups, its tensor with straight dual strands, and nested caps.
This is a closed expression, rather than a scalar-valued evaluation. -/
def trace (f : WebExpr Λ s s) : WebExpr Λ [] [] :=
  comp (cupWord s) (comp (tensor f (id (FreeGroup.invRev s))) (capWord s))

/-- The raw expression underlying the closure of an endomorphism. -/
theorem trace_def (f : WebExpr Λ s s) :
    trace f = comp (cupWord s) (comp (tensor f (id (FreeGroup.invRev s))) (capWord s)) := (rfl)

/-- Closing an endomorphism adds no trivalent vertices. -/
@[simp] theorem vertexCount_trace (f : WebExpr Λ s s) : (trace f).vertexCount = f.vertexCount := by
  simp [trace]

/-- Closing an endomorphism adds one cup and one cap for each boundary strand. -/
@[simp] theorem extremumCount_trace (f : WebExpr Λ s s) :
    (trace f).extremumCount = f.extremumCount + 2 * s.length := by
  simp [trace]
  omega

/-- Close a pair of parallel expressions, keeping both diagrams and joining matching ends.
The second expression is reflected, giving a composable endomorphism of the source word. -/
def closure (f g : WebExpr Λ s t) : WebExpr Λ [] [] := trace (comp f g.flip)

/-- The raw closure uses reflection and the trace connectors, retaining both expressions. -/
theorem closure_def (f g : WebExpr Λ s t) : closure f g = trace (comp f g.flip) := (rfl)

/-- The closure retains all the vertices of both expressions. -/
@[simp] theorem vertexCount_closure (f g : WebExpr Λ s t) :
    (closure f g).vertexCount = f.vertexCount + g.vertexCount := by
  simp [closure]

/-- Only the source closure connectors add extrema; reflection retains the extrema of `g`. -/
@[simp] theorem extremumCount_closure (f g : WebExpr Λ s t) :
    (closure f g).extremumCount = f.extremumCount + g.extremumCount + 2 * s.length := by
  simp [closure]

end WebExpr

end TauCeti
