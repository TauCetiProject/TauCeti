/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.WebExpr.Closure
public import TauCeti.KnotTheory.Foam.WebExpr.EraseZero
public import Mathlib.Algebra.Group.Defs

/-!
# Mirror reflection and rotation of web expressions

Besides the height reflection `WebExpr.flip`, planar webs have two further symmetries that are
used to state skein relations.

* The **mirror image** `WebExpr.mirror` reflects an expression left to right. It reverses the
  order of every boundary word while keeping all strand directions, reverses the order of the
  tensor factors, exchanges the two orientations of cups and caps, and exchanges the two small
  legs of every trivalent vertex. Since a vertex records the ordered equation `a + b = c` of its
  labels, the mirror image of `merge (h : a + b = c)` is `merge (h' : b + a = c)`, so labels
  are taken in a commutative additive magma.
* The **rotation by a half turn** `WebExpr.rotate` sends `f : s → t` to the expression
  `invRev t → invRev s` obtained by bending the source of `f` up with nested cups on the left
  and its target down with nested caps on the right. Twice this rotation is the full turn
  `WebExpr.fullTurn f : s → t`. No relation is imposed on raw expressions. In a rigid monoidal
  category the full turn of a morphism need not be the morphism itself; requiring
  `fullTurn f = f` for the generating vertices is the pivotal compatibility imposed in oriented
  web categories.

The mirror image is involutive up to the boundary equalities (`WebExpr.mirror_mirror`), and it
commutes with the height reflection (`WebExpr.mirror_flip`), with label transport
(`WebExpr.map_mirror`) and with zero-label erasure (`WebExpr.toPNat_mirror`). The rotations commute
with label transport as well (`WebExpr.map_rotate`, `WebExpr.map_fullTurn`).

The pivotal rotation relation is that of H. Queffelec and A. Sartori, *Mixed quantum skew Howe
duality and link invariants of type A*, arXiv:1504.01225v2, (6.4)–(6.5).
-/

public section

namespace TauCeti

universe u

namespace WebExpr

open FreeGroup

variable {Λ : Type u}

section Mirror

variable [AddCommMagma Λ] {s t r : WebBoundary Λ}

/-- The **mirror image** of a web expression: its left-right reflection. Boundary words are
reversed, strand directions are kept, tensor factors are exchanged, cups and caps change
orientation, and the two small legs of each trivalent vertex are exchanged. -/
def mirror : {s t : WebBoundary Λ} → WebExpr Λ s t → WebExpr Λ s.reverse t.reverse
  | _, _, .id s => .id s.reverse
  | _, _, .cup a b => (cup a (!b)).cast List.reverse_nil.symm (by simp)
  | _, _, .cap a b => (cap a (!b)).cast (by simp) List.reverse_nil.symm
  | _, _, .merge (a := a) (b := b) h =>
    (merge ((add_comm b a).trans h)).cast (by simp) List.reverse_singleton.symm
  | _, _, .split (a := a) (b := b) h =>
    (split ((add_comm b a).trans h)).cast List.reverse_singleton.symm (by simp)
  | _, _, .comp f g => comp f.mirror g.mirror
  | _, _, .tensor f g => (tensor g.mirror f.mirror).cast List.reverse_append.symm
      List.reverse_append.symm

@[simp] theorem mirror_id (s : WebBoundary Λ) : (id s).mirror = id s.reverse := (rfl)

@[simp] theorem mirror_cup (a : Λ) (b : Bool) :
    (cup a b).mirror = (cup a (!b)).cast List.reverse_nil.symm (by simp) := (rfl)

@[simp] theorem mirror_cap (a : Λ) (b : Bool) :
    (cap a b).mirror = (cap a (!b)).cast (by simp) List.reverse_nil.symm := (rfl)

@[simp] theorem mirror_merge {a b c : Λ} (h : a + b = c) :
    (merge h).mirror =
      (merge ((add_comm b a).trans h)).cast (by simp) List.reverse_singleton.symm := (rfl)

@[simp] theorem mirror_split {a b c : Λ} (h : a + b = c) :
    (split h).mirror =
      (split ((add_comm b a).trans h)).cast List.reverse_singleton.symm (by simp) := (rfl)

@[simp] theorem mirror_comp (f : WebExpr Λ s t) (g : WebExpr Λ t r) :
    (comp f g).mirror = comp f.mirror g.mirror := (rfl)

@[simp] theorem mirror_tensor {s' t'} (f : WebExpr Λ s t) (g : WebExpr Λ s' t') :
    (tensor f g).mirror =
      (tensor g.mirror f.mirror).cast List.reverse_append.symm List.reverse_append.symm := (rfl)

@[simp] theorem mirror_cast {s' t' : WebBoundary Λ} (hs : s = s') (ht : t = t')
    (f : WebExpr Λ s t) :
    (f.cast hs ht).mirror =
      f.mirror.cast (congrArg List.reverse hs) (congrArg List.reverse ht) := by
  subst hs ht
  simp

/-- The mirror image commutes with the height reflection. -/
@[simp] theorem mirror_flip (f : WebExpr Λ s t) : f.flip.mirror = f.mirror.flip := by
  induction f with
  | cup a b => rw [flip_cup, mirror_cap, mirror_cup, flip_cast, flip_cup]
  | cap a b => rw [flip_cap, mirror_cup, mirror_cap, flip_cast, flip_cap]
  | merge h => rw [flip_merge, mirror_split, mirror_merge, flip_cast, flip_merge]
  | split h => rw [flip_split, mirror_merge, mirror_split, flip_cast, flip_split]
  | _ => simp_all

/-- The mirror image is involutive, up to the identification of a twice reversed word with the
original word. -/
@[simp] theorem mirror_mirror (f : WebExpr Λ s t) :
    f.mirror.mirror = f.cast (List.reverse_reverse _).symm (List.reverse_reverse _).symm := by
  rw [← heq_iff_eq, heq_cast_iff]
  induction f with
  | id s => simp only [mirror_id]; congr 1; simp
  | cup a b =>
    rw [mirror_cup, mirror_cast, mirror_cup, cast_heq_iff, cast_heq_iff, Bool.not_not]
  | cap a b =>
    rw [mirror_cap, mirror_cast, mirror_cap, cast_heq_iff, cast_heq_iff, Bool.not_not]
  | merge h => rw [mirror_merge, mirror_cast, mirror_merge, cast_heq_iff, cast_heq_iff]
  | split h => rw [mirror_split, mirror_cast, mirror_split, cast_heq_iff, cast_heq_iff]
  | comp f g ihf ihg =>
    simp only [mirror_comp]
    congr 1 <;> simp
  | tensor f g ihf ihg =>
    simp only [mirror_tensor, mirror_cast, cast_heq_iff]
    congr 1 <;> simp

/-- The mirror image has the same edge labels. -/
@[simp] theorem mem_labels_mirror {a : Λ} (f : WebExpr Λ s t) :
    a ∈ f.mirror.labels ↔ a ∈ f.labels := by
  induction f with
  | cup a b => rw [mirror_cup, labels_cast, labels_cup, labels_cup]
  | cap a b => rw [mirror_cap, labels_cast, labels_cap, labels_cap]
  | merge h =>
    rw [mirror_merge, labels_cast, labels_merge, labels_merge]
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_left_comm]
  | split h =>
    rw [mirror_split, labels_cast, labels_split, labels_split]
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_left_comm]
  | _ => simp_all [or_comm]

/-- The mirror image has the same number of trivalent vertices. -/
@[simp] theorem vertexCount_mirror (f : WebExpr Λ s t) :
    f.mirror.vertexCount = f.vertexCount := by
  induction f with
  | cup a b => rw [mirror_cup, vertexCount_cast, vertexCount_cup, vertexCount_cup]
  | cap a b => rw [mirror_cap, vertexCount_cast, vertexCount_cap, vertexCount_cap]
  | merge h => rw [mirror_merge, vertexCount_cast, vertexCount_merge, vertexCount_merge]
  | split h => rw [mirror_split, vertexCount_cast, vertexCount_split, vertexCount_split]
  | _ => simp_all [Nat.add_comm]

/-- The mirror image has the same total number of cups and caps. -/
@[simp] theorem extremumCount_mirror (f : WebExpr Λ s t) :
    f.mirror.extremumCount = f.extremumCount := by
  induction f with
  | cup a b => rw [mirror_cup, extremumCount_cast, extremumCount_cup, extremumCount_cup]
  | cap a b => rw [mirror_cap, extremumCount_cast, extremumCount_cap, extremumCount_cap]
  | merge h => rw [mirror_merge, extremumCount_cast, extremumCount_merge, extremumCount_merge]
  | split h => rw [mirror_split, extremumCount_cast, extremumCount_split, extremumCount_split]
  | _ => simp_all [Nat.add_comm]

/-- Label transport commutes with the mirror image, up to the identification of a mapped reversed
word with the reversed mapped word. -/
@[simp] theorem map_mirror {Λ' : Type*} [AddCommMagma Λ'] (g : Λ →ₙ+ Λ') (f : WebExpr Λ s t) :
    f.mirror.map g =
      (f.map g).mirror.cast List.map_reverse.symm List.map_reverse.symm := by
  rw [← heq_iff_eq, heq_cast_iff]
  refine HEq.symm ?_
  induction f with
  | id s => simp only [map_id, mirror_id]; congr 1; simp
  | cup a b =>
    rw [map_cup, mirror_cup, mirror_cup, map_cast, map_cup, cast_heq_iff, heq_cast_iff]
  | cap a b =>
    rw [map_cap, mirror_cap, mirror_cap, map_cast, map_cap, cast_heq_iff, heq_cast_iff]
  | merge h =>
    rw [map_merge, mirror_merge, mirror_merge, map_cast, map_merge, cast_heq_iff, heq_cast_iff]
  | split h =>
    rw [map_split, mirror_split, mirror_split, map_cast, map_split, cast_heq_iff, heq_cast_iff]
  | comp f g ihf ihg =>
    simp only [map_comp, mirror_comp]
    congr 1 <;> simp
  | tensor f g ihf ihg =>
    simp only [map_tensor, mirror_tensor, mirror_cast, map_cast, cast_heq_iff, heq_cast_iff]
    congr 1 <;> simp

end Mirror

section EraseZero

variable {s t : WebBoundary ℕ}

private theorem toPNat_mirror_cup (a : ℕ) (b : Bool) :
    (cup a b).mirror.toPNat = (cup a b).toPNat.mirror.cast (WebBoundary.toPNat_reverse _).symm
      (WebBoundary.toPNat_reverse _).symm := by
  rw [← heq_iff_eq, heq_cast_iff, mirror_cup, toPNat_cast, cast_heq_iff]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [toPNat_cup_zero, toPNat_cup_zero, mirror_cast, cast_heq_iff, heq_cast_iff, mirror_id,
      List.reverse_nil]
  lift a to ℕ+ using Nat.pos_of_ne_zero ha
  rw [toPNat_cup_coe, toPNat_cup_coe, mirror_cast, mirror_cup, cast_heq_iff, heq_cast_iff,
    heq_cast_iff]

private theorem toPNat_mirror_merge {a b c : ℕ} (h : a + b = c) :
    (merge h).mirror.toPNat = (merge h).toPNat.mirror.cast (WebBoundary.toPNat_reverse _).symm
      (WebBoundary.toPNat_reverse _).symm := by
  rw [← heq_iff_eq, heq_cast_iff, mirror_merge, toPNat_cast, cast_heq_iff]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [toPNat_merge_zero_left, toPNat_merge_zero_right, mirror_cast, cast_heq_iff,
      heq_cast_iff, mirror_id, ← WebBoundary.toPNat_reverse, List.reverse_singleton]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [toPNat_merge_zero_left, toPNat_merge_zero_right, mirror_cast, cast_heq_iff,
      heq_cast_iff, mirror_id, ← WebBoundary.toPNat_reverse, List.reverse_singleton]
  lift a to ℕ+ using Nat.pos_of_ne_zero ha
  lift b to ℕ+ using Nat.pos_of_ne_zero hb
  lift c to ℕ+ using h ▸ Nat.add_pos_left a.pos _
  rw [toPNat_merge_coe, toPNat_merge_coe, mirror_cast, mirror_merge, cast_heq_iff,
    heq_cast_iff, heq_cast_iff]

/-- Zero-label erasure commutes with the mirror image, up to the identification of an erased
reversed word with the reversed erased word. -/
@[simp] theorem toPNat_mirror (f : WebExpr ℕ s t) :
    f.mirror.toPNat = f.toPNat.mirror.cast (WebBoundary.toPNat_reverse s).symm
      (WebBoundary.toPNat_reverse t).symm := by
  induction f with
  | id s =>
    rw [← heq_iff_eq, heq_cast_iff, mirror_id, toPNat_id, toPNat_id, mirror_id,
      WebBoundary.toPNat_reverse]
  | cup a b => exact toPNat_mirror_cup a b
  | cap a b =>
    rw [← flip_cup, mirror_flip, toPNat_flip, toPNat_mirror_cup, flip_cast, toPNat_flip,
      mirror_flip]
  | merge h => exact toPNat_mirror_merge h
  | split h =>
    rw [← flip_merge, mirror_flip, toPNat_flip, toPNat_mirror_merge, flip_cast, toPNat_flip,
      mirror_flip]
  | comp f g ihf ihg =>
    rw [← heq_iff_eq, heq_cast_iff]
    simp only [mirror_comp, toPNat_comp]
    congr! 1 <;> simp [*]
  | tensor f g ihf ihg =>
    rw [← heq_iff_eq, heq_cast_iff]
    simp only [mirror_tensor, toPNat_tensor, toPNat_cast, mirror_cast, cast_heq_iff, heq_cast_iff]
    congr! 1 <;> simp [*]

/-- Zero-label erasure with natural labels commutes with the mirror image, up to the
identification of an erased reversed word with the reversed erased word. -/
@[simp] theorem eraseZero_mirror (f : WebExpr ℕ s t) :
    f.mirror.eraseZero = f.eraseZero.mirror.cast (WebBoundary.eraseZero_reverse s).symm
      (WebBoundary.eraseZero_reverse t).symm := by
  rw [← heq_iff_eq, heq_cast_iff, eraseZero_def, eraseZero_def, toPNat_mirror, map_cast,
    map_mirror, mirror_cast]
  simp only [cast_heq_iff, heq_cast_iff, HEq.rfl]

end EraseZero

section Rotation

variable [Add Λ] {s t : WebBoundary Λ}

/-- The **rotation by a half turn** of `f : s → t`, an expression `invRev t → invRev s`: nested
cups on the left create `invRev s` next to the source `s` of `f`, and nested caps on the right
close the target `t` of `f` against the input word `invRev t`. -/
def rotate (f : WebExpr Λ s t) : WebExpr Λ (invRev t) (invRev s) :=
  comp ((tensor (cupWord (invRev s)) (id (invRev t))).cast (List.nil_append _)
      (by rw [invRev_invRev, List.append_assoc]))
    (comp (tensor (id (invRev s)) (tensor f (id (invRev t))))
      ((tensor (id (invRev s)) (capWord t)).cast rfl (List.append_nil _)))

theorem rotate_def (f : WebExpr Λ s t) :
    rotate f = comp ((tensor (cupWord (invRev s)) (id (invRev t))).cast (List.nil_append _)
      (by rw [invRev_invRev, List.append_assoc]))
      (comp (tensor (id (invRev s)) (tensor f (id (invRev t))))
        ((tensor (id (invRev s)) (capWord t)).cast rfl (List.append_nil _))) := (rfl)

/-- The **full turn** of `f : s → t`, the rotation by a half turn applied twice, regarded as an
expression `s → t`. -/
def fullTurn (f : WebExpr Λ s t) : WebExpr Λ s t :=
  f.rotate.rotate.cast invRev_invRev invRev_invRev

theorem fullTurn_def (f : WebExpr Λ s t) :
    fullTurn f = f.rotate.rotate.cast invRev_invRev invRev_invRev := (rfl)

/-- Rotation by a half turn commutes with transport along equalities of the boundary words. -/
@[simp] theorem rotate_cast {s' t' : WebBoundary Λ} (hs : s = s') (ht : t = t')
    (f : WebExpr Λ s t) :
    (f.cast hs ht).rotate = f.rotate.cast (congrArg invRev ht) (congrArg invRev hs) := by
  subst hs ht
  simp

/-- The full turn commutes with transport along equalities of the boundary words. -/
@[simp] theorem fullTurn_cast {s' t' : WebBoundary Λ} (hs : s = s') (ht : t = t')
    (f : WebExpr Λ s t) : (f.cast hs ht).fullTurn = f.fullTurn.cast hs ht := by
  subst hs ht
  simp

/-- Label transport commutes with the rotation by a half turn, up to the identification of a mapped
dual word with the dual of the mapped word. -/
@[simp] theorem map_rotate {Λ' : Type*} [Add Λ'] (g : Λ →ₙ+ Λ') (f : WebExpr Λ s t) :
    f.rotate.map g = (f.map g).rotate.cast (map_prodMap_invRev g t).symm
      (map_prodMap_invRev g s).symm := by
  rw [← heq_iff_eq, heq_cast_iff, rotate_def, rotate_def]
  simp only [map_comp, map_cast, map_tensor, map_id, map_cupWord, map_capWord]
  have hs := map_prodMap_invRev g s
  have ht := map_prodMap_invRev g t
  congr! 1
  · simp
  · simp only [cast_heq_iff, heq_cast_iff]
    congr! 1
    · simp
    · rw [cast_heq_iff, hs]
    · rw [ht]
  · congr! 1
    · simp
    · simp only [cast_heq_iff]
      congr! 1
      · simp
      · simp
      · rw [hs]
      · rw [cast_heq_iff, ht]
    · simp only [cast_heq_iff, heq_cast_iff]
      congr! 1
      · simp
      · rw [hs]
      · rw [cast_heq_iff]

/-- Label transport commutes with the full turn. -/
@[simp] theorem map_fullTurn {Λ' : Type*} [Add Λ'] (g : Λ →ₙ+ Λ') (f : WebExpr Λ s t) :
    f.fullTurn.map g = (f.map g).fullTurn := by
  rw [← heq_iff_eq, fullTurn_def, fullTurn_def, map_cast, map_rotate, map_rotate, rotate_cast]
  simp only [cast_heq_iff, heq_cast_iff, HEq.rfl]

/-- Rotation by a half turn preserves the number of trivalent vertices. -/
@[simp] theorem vertexCount_rotate (f : WebExpr Λ s t) :
    f.rotate.vertexCount = f.vertexCount := by
  simp [rotate]

/-- Rotation by a half turn adds one cup for each source strand and one cap for each target
strand. -/
@[simp] theorem extremumCount_rotate (f : WebExpr Λ s t) :
    f.rotate.extremumCount = f.extremumCount + s.length + t.length := by
  simp [rotate, invRev_length]
  omega

/-- Rotation by a half turn retains the edge labels of the expression. -/
@[simp] theorem mem_labels_rotate {a : Λ} (f : WebExpr Λ s t) :
    a ∈ f.rotate.labels ↔ a ∈ f.labels := by
  have hs : a ∈ s.map Prod.fst → a ∈ f.labels := fun h ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact f.mem_labels_of_mem_source hx
  have ht : a ∈ t.map Prod.fst → a ∈ f.labels := fun h ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact f.mem_labels_of_mem_target hx
  have hinv (u : WebBoundary Λ) : a ∈ (invRev u).map Prod.fst ↔ a ∈ u.map Prod.fst := by
    simp [invRev]
  rw [rotate_def]
  simp only [labels_comp, labels_cast, labels_tensor, labels_id, List.mem_append,
    mem_labels_cupWord, mem_labels_capWord, hinv]
  tauto

/-- The full turn retains the edge labels of the expression. -/
@[simp] theorem mem_labels_fullTurn {a : Λ} (f : WebExpr Λ s t) :
    a ∈ f.fullTurn.labels ↔ a ∈ f.labels := by
  simp [fullTurn_def]

/-- The full turn preserves the number of trivalent vertices. -/
@[simp] theorem vertexCount_fullTurn (f : WebExpr Λ s t) :
    f.fullTurn.vertexCount = f.vertexCount := by
  simp [fullTurn_def]

/-- The full turn adds one cup and one cap for each source strand and for each target strand: the
first half turn adds a cup for each source strand and a cap for each target strand, and the second
one exchanges these roles. -/
@[simp] theorem extremumCount_fullTurn (f : WebExpr Λ s t) :
    f.fullTurn.extremumCount = f.extremumCount + 2 * (s.length + t.length) := by
  simp [fullTurn_def, invRev_length]
  omega

end Rotation

end WebExpr

end TauCeti
