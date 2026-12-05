/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Equidecomp
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Equipartitions: equidecompositions as finite partitions

Mathlib defines an equidecomposition `f : Equidecomp X G` as a partial bijection of `X` moving each
point of its source by an element of a fixed finite subset of `G`. The more familiar definition
partitions the source `A` into finitely many pieces `Aᵢ` and moves each piece by one group element
`gᵢ`, so that the translates `gᵢ • Aᵢ` partition the target `B`. This file proves that the two
definitions agree whenever the action is left-cancellative (`IsLeftCancelSMul G X`), for instance
for a group action.

An *equipartition* `E : Equidecomp.Equipartition X G` is a finite set of pairs `(Aᵢ, gᵢ)` of a
nonempty source piece and a group element, whose source pieces `Aᵢ` are pairwise disjoint and whose
target pieces `gᵢ • Aᵢ` are pairwise disjoint. Its source and target are the unions of these pieces.

## Main definitions

* `Equidecomp.Equipartition X G`: finitely many nonempty source pieces with group elements, with
  pairwise disjoint sources and pairwise disjoint targets.
* `Equidecomp.Equipartition.toEquidecomp`: the equidecomposition of an equipartition, moving each
  source piece `Aᵢ` by its element `gᵢ`.
* `Equidecomp.toEquipartition`: an equipartition of an equidecomposition, with the same source and
  target, whose pieces move points as the equidecomposition does; empty pieces are removed.
* `Equidecomp.Equipartition.sourceFinpartition`, `Equidecomp.Equipartition.targetFinpartition`:
  the finite partitions of the source and of the target into the pieces.
* `Equidecomp.Equipartition.ofFinpartition`: the equipartition moving each part `s` of a finite
  partition by a group element `γ s`, when the translates `γ s • s` are pairwise disjoint.

## Main results

* `Equidecomp.Equipartition.toEquidecomp_apply`,
  `Equidecomp.Equipartition.toEquidecomp_symm_apply`: the equidecomposition of an equipartition
  moves the piece `Aᵢ` by `gᵢ`, and its inverse moves `gᵢ • Aᵢ` by `gᵢ⁻¹`.
* `Equidecomp.toEquidecomp_toEquipartition`: converting an equidecomposition to an equipartition
  and back recovers it on its source.
* `Equidecomp.exists_iff_exists_equipartition`: two sets are related by an equidecomposition
  exactly when they are the source and target of an equipartition.
* `Equidecomp.exists_iff_exists_finpartition`: `A` and `B` are related by an equidecomposition
  exactly when some finite partition of `A`, with one group element for each part, has pairwise
  disjoint translates with union `B`.

## Implementation notes

The name of an equipartition, its description by pieces with independent disjointness conditions
on sources and targets, and the two conversions to and from `Equidecomp` are those proposed in
mathlib4 PR 30330; no code from that PR is used here. This notion is unrelated to
`Finpartition.IsEquipartition`, a partition into parts of almost equal size.

Source pieces are required to be nonempty: an empty piece `(∅, g)` would satisfy both disjointness
conditions for every `g` without contributing to the source, the target or the equidecomposition.
Removing such pieces does not change the relation, and it makes the pieces of an equipartition
determined by its source partition together with the group element of each part.

Only `Equidecomp.Equipartition.toEquidecomp_symm_apply` uses a group action. Elsewhere the action
need only be left-cancellative: without this, a piece `Aᵢ` on which `gᵢ` is not injective gives no
bijection onto `gᵢ • Aᵢ`, and the two definitions no longer agree. The partition description
`Equidecomp.exists_iff_exists_finpartition` also assumes `G` nonempty, since its function
`γ : Set X → G` must exist even when the partition has no parts.

## References

* G. Tomkowicz, S. Wagon, *The Banach–Tarski Paradox*, 2nd ed., Chapter 3.
* A. Garrido, *An introduction to amenable groups*, §1.
-/

public section

open Set Pointwise

variable {X G : Type*}

namespace Equidecomp

section SMul

variable [SMul G X]

variable (X G) in
/-- An *equipartition* of `X` for an action of `G`: a finite set of pairs `(Aᵢ, gᵢ)` of a nonempty
source piece `Aᵢ : Set X` and a group element `gᵢ : G`, such that the source pieces `Aᵢ` are
pairwise disjoint and the target pieces `gᵢ • Aᵢ` are pairwise disjoint. When the action is
left-cancellative, as for a group action, moving each `Aᵢ` by `gᵢ` is then an equidecomposition
of the union of the `Aᵢ` with the union of the `gᵢ • Aᵢ` (see
`Equidecomp.Equipartition.toEquidecomp`). -/
@[ext]
structure Equipartition where
  /-- The pieces, each a source piece together with the group element moving it. -/
  pieces : Finset (Set X × G)
  /-- Every source piece is nonempty. -/
  nonempty_fst : ∀ p ∈ pieces, p.1.Nonempty
  /-- Distinct pieces have disjoint source pieces. -/
  pairwiseDisjoint_fst : (pieces : Set (Set X × G)).PairwiseDisjoint Prod.fst
  /-- Distinct pieces have disjoint target pieces. -/
  pairwiseDisjoint_smul : (pieces : Set (Set X × G)).PairwiseDisjoint fun p ↦ p.2 • p.1

namespace Equipartition

variable (E : Equipartition X G) {p q : Set X × G} {x y : X}

/-- The source of an equipartition: the union of its source pieces. -/
def source : Set X :=
  ⋃ p ∈ E.pieces, p.1

/-- The target of an equipartition: the union of its target pieces `gᵢ • Aᵢ`. -/
def target : Set X :=
  ⋃ p ∈ E.pieces, p.2 • p.1

variable {E}

@[simp]
theorem mem_source : x ∈ E.source ↔ ∃ p ∈ E.pieces, x ∈ p.1 := by
  simp [source]

@[simp]
theorem mem_target : y ∈ E.target ↔ ∃ p ∈ E.pieces, y ∈ p.2 • p.1 := by
  simp [target]

theorem fst_subset_source (hp : p ∈ E.pieces) : p.1 ⊆ E.source :=
  fun _ hx ↦ mem_source.2 ⟨p, hp, hx⟩

theorem smul_subset_target (hp : p ∈ E.pieces) : p.2 • p.1 ⊆ E.target :=
  fun _ hy ↦ mem_target.2 ⟨p, hp, hy⟩

/-- A point of the source lies in only one source piece. -/
theorem eq_of_mem_fst (hp : p ∈ E.pieces) (hq : q ∈ E.pieces) (hxp : x ∈ p.1) (hxq : x ∈ q.1) :
    p = q :=
  E.pairwiseDisjoint_fst.elim hp hq <| not_disjoint_iff.2 ⟨x, hxp, hxq⟩

/-- A point of the target lies in only one target piece. -/
theorem eq_of_mem_smul (hp : p ∈ E.pieces) (hq : q ∈ E.pieces) (hyp : y ∈ p.2 • p.1)
    (hyq : y ∈ q.2 • q.1) : p = q :=
  E.pairwiseDisjoint_smul.elim hp hq <| not_disjoint_iff.2 ⟨y, hyp, hyq⟩

open scoped Classical in
private theorem dite_mem_fst (hp : p ∈ E.pieces) (hx : x ∈ p.1) :
    (if h : ∃ q ∈ E.pieces, x ∈ q.1 then h.choose.2 • x else x) = p.2 • x := by
  have h : ∃ q ∈ E.pieces, x ∈ q.1 := ⟨p, hp, hx⟩
  rw [dite_eq_left h, E.eq_of_mem_fst h.choose_spec.1 hp h.choose_spec.2 hx]

open scoped Classical in
/-- The finite partition of the source of an equipartition into its source pieces. -/
noncomputable def sourceFinpartition (E : Equipartition X G) : Finpartition E.source where
  parts := E.pieces.image Prod.fst
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 <| by
    rw [Finset.coe_image]; exact E.pairwiseDisjoint_fst.image
  sup_parts := by rw [Finset.sup_image, Finset.sup_set_eq_biUnion]; rfl
  bot_notMem h := by
    obtain ⟨p, hp, hp0⟩ := Finset.mem_image.1 h
    exact (E.nonempty_fst p hp).ne_empty hp0

open scoped Classical in
/-- The finite partition of the target of an equipartition into its target pieces. -/
noncomputable def targetFinpartition (E : Equipartition X G) : Finpartition E.target where
  parts := E.pieces.image fun p ↦ p.2 • p.1
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 <| by
    rw [Finset.coe_image]; exact E.pairwiseDisjoint_smul.image
  sup_parts := by rw [Finset.sup_image, Finset.sup_set_eq_biUnion]; rfl
  bot_notMem h := by
    obtain ⟨p, hp, hp0⟩ := Finset.mem_image.1 h
    exact (E.nonempty_fst p hp).smul_set.ne_empty hp0

@[simp]
theorem mem_sourceFinpartition_parts {s : Set X} :
    s ∈ E.sourceFinpartition.parts ↔ ∃ p ∈ E.pieces, p.1 = s := by
  classical
  simp [sourceFinpartition]

@[simp]
theorem mem_targetFinpartition_parts {s : Set X} :
    s ∈ E.targetFinpartition.parts ↔ ∃ p ∈ E.pieces, p.2 • p.1 = s := by
  classical
  simp [targetFinpartition]

/-- Each part of `E.sourceFinpartition` can be assigned the group element of its piece,
so that the translated parts are pairwise disjoint with union the target of `E`. -/
theorem exists_pairwiseDisjoint_smul_sourceFinpartition [Nonempty G] (E : Equipartition X G) :
    ∃ γ : Set X → G,
      (E.sourceFinpartition.parts : Set (Set X)).PairwiseDisjoint (fun s ↦ γ s • s) ∧
        ⋃ s ∈ E.sourceFinpartition.parts, γ s • s = E.target := by
  classical
  set γ : Set X → G := fun s ↦
    if h : ∃ p ∈ E.pieces, p.1 = s then h.choose.2 else Classical.arbitrary G
  -- A source piece determines its piece, hence its group element.
  have hγ : ∀ p ∈ E.pieces, γ p.1 = p.2 := by
    intro p hp
    obtain ⟨x, hx⟩ := E.nonempty_fst p hp
    have h : ∃ q ∈ E.pieces, q.1 = p.1 := ⟨p, hp, rfl⟩
    simp only [γ]
    rw [dite_eq_left h]
    exact congrArg Prod.snd <| E.eq_of_mem_fst h.choose_spec.1 hp (by rwa [h.choose_spec.2]) hx
  refine ⟨γ, ?_, ?_⟩
  · rintro _ hs _ ht hst
    obtain ⟨p, hp, rfl⟩ := mem_sourceFinpartition_parts.1 hs
    obtain ⟨q, hq, rfl⟩ := mem_sourceFinpartition_parts.1 ht
    simp only [Function.onFun, hγ p hp, hγ q hq]
    exact E.pairwiseDisjoint_smul hp hq fun hpq ↦ hst (congrArg Prod.fst hpq)
  · ext y
    simp only [mem_iUnion, mem_sourceFinpartition_parts, mem_target]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩
      exact ⟨p, hp, hγ p hp ▸ hy⟩
    · rintro ⟨p, hp, hy⟩
      exact ⟨p.1, ⟨p, hp, rfl⟩, (hγ p hp).symm ▸ hy⟩

section ofFinpartition

variable {A : Set X} (P : Finpartition A) (γ : Set X → G)
  (hγ : (P.parts : Set (Set X)).PairwiseDisjoint fun s ↦ γ s • s)

open scoped Classical in
/-- The equipartition whose source pieces are the parts `s` of a finite partition `P`, each moved
by `γ s`, provided these translates are pairwise disjoint. -/
noncomputable def ofFinpartition : Equipartition X G where
  pieces := P.parts.image fun s ↦ (s, γ s)
  nonempty_fst p hp := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
    exact Set.ne_empty_iff_nonempty.1 (P.ne_bot hs)
  pairwiseDisjoint_fst := by
    rw [Finset.coe_image]; exact Set.Pairwise.image (f := fun s ↦ (s, γ s)) P.disjoint
  pairwiseDisjoint_smul := by
    rw [Finset.coe_image]; exact Set.Pairwise.image (f := fun s ↦ (s, γ s)) hγ

@[simp]
theorem mem_ofFinpartition_pieces {p : Set X × G} :
    p ∈ (ofFinpartition P γ hγ).pieces ↔ p.1 ∈ P.parts ∧ γ p.1 = p.2 := by
  classical
  obtain ⟨s, g⟩ := p
  simp [ofFinpartition, and_comm]

@[simp]
theorem ofFinpartition_source : (ofFinpartition P γ hγ).source = A := by
  classical
  refine Eq.trans ?_ ((Finset.sup_set_eq_biUnion _ _).symm.trans P.sup_parts)
  ext x
  simp [source, ofFinpartition]

@[simp]
theorem ofFinpartition_target : (ofFinpartition P γ hγ).target = ⋃ s ∈ P.parts, γ s • s := by
  classical
  ext y
  simp [target, ofFinpartition]

end ofFinpartition

end Equipartition

/-- The piece of an equidecomposition `f` attached to `g`: the points `a` of the source for which
`g` is the chosen witness of `f a ∈ f.witness • a`. -/
private def piece (f : Equidecomp X G) (g : G) : Set X :=
  {a | ∃ h : a ∈ f.source, (f.isDecompOn a h).choose = g}

private theorem eq_of_mem_piece {f : Equidecomp X G} {g g' : G} {a : X} (ha : a ∈ piece f g)
    (ha' : a ∈ piece f g') : g = g' := by
  obtain ⟨h, rfl⟩ := ha
  obtain ⟨_, rfl⟩ := ha'
  rfl

private theorem apply_eq_smul_of_mem_piece {f : Equidecomp X G} {g : G} {a : X}
    (ha : a ∈ piece f g) : f a = g • a := by
  obtain ⟨h, rfl⟩ := ha
  exact (f.isDecompOn a h).choose_spec.2

open scoped Classical in
/-- An equipartition of an equidecomposition `f`: for each element `g` of its witness set, the
points of the source that `f` moves by the chosen element `g` form a piece moved by `g`, and the
empty pieces are removed. -/
noncomputable def toEquipartition (f : Equidecomp X G) : Equipartition X G where
  pieces := (f.witness.filter fun g ↦ (piece f g).Nonempty).image fun g ↦ (piece f g, g)
  nonempty_fst p hp := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
    exact (Finset.mem_filter.1 hg).2
  pairwiseDisjoint_fst := by
    rw [Finset.coe_image]
    refine Set.Pairwise.image fun g _ g' _ hgg' ↦ Set.disjoint_left.2 fun a ha ha' ↦ ?_
    exact hgg' (eq_of_mem_piece ha ha')
  pairwiseDisjoint_smul := by
    rw [Finset.coe_image]
    refine Set.Pairwise.image fun g _ g' _ hgg' ↦ Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    obtain rfl : b = a := f.toPartialEquiv.injOn hb.1 ha.1 <|
      (apply_eq_smul_of_mem_piece hb).trans <| hba.trans (apply_eq_smul_of_mem_piece ha).symm
    exact hgg' (eq_of_mem_piece ha hb)

private theorem mem_toEquipartition_pieces {f : Equidecomp X G} {p : Set X × G} :
    p ∈ f.toEquipartition.pieces ↔ ∃ g ∈ f.witness, (piece f g).Nonempty ∧ (piece f g, g) = p := by
  classical
  simp [toEquipartition, and_assoc]

/-- Each piece of `f.toEquipartition` is moved by an element of the witness set of `f`. -/
theorem snd_mem_witness_of_mem_toEquipartition {f : Equidecomp X G} {p : Set X × G}
    (hp : p ∈ f.toEquipartition.pieces) : p.2 ∈ f.witness := by
  obtain ⟨g, hg, -, rfl⟩ := mem_toEquipartition_pieces.1 hp
  exact hg

/-- On each piece of `f.toEquipartition`, the equidecomposition `f` acts by the piece's group
element. -/
theorem apply_eq_smul_of_mem_toEquipartition {f : Equidecomp X G} {p : Set X × G} {x : X}
    (hp : p ∈ f.toEquipartition.pieces) (hx : x ∈ p.1) : f x = p.2 • x := by
  obtain ⟨g, -, -, rfl⟩ := mem_toEquipartition_pieces.1 hp
  exact apply_eq_smul_of_mem_piece hx

/-- A point of the source of `f` lies in the piece of the element chosen for it. -/
private theorem mem_piece_choose {f : Equidecomp X G} {a : X} (ha : a ∈ f.source) :
    a ∈ piece f (f.isDecompOn a ha).choose :=
  ⟨ha, rfl⟩

private theorem mk_piece_choose_mem {f : Equidecomp X G} {a : X} (ha : a ∈ f.source) :
    (piece f (f.isDecompOn a ha).choose, (f.isDecompOn a ha).choose) ∈
      f.toEquipartition.pieces :=
  mem_toEquipartition_pieces.2 ⟨_, (f.isDecompOn a ha).choose_spec.1, ⟨a, mem_piece_choose ha⟩, rfl⟩

@[simp]
theorem toEquipartition_source (f : Equidecomp X G) : f.toEquipartition.source = f.source := by
  ext a
  refine ⟨fun ha ↦ ?_, fun ha ↦ Equipartition.mem_source.2 ⟨_, mk_piece_choose_mem ha,
    mem_piece_choose ha⟩⟩
  obtain ⟨p, hp, hap⟩ := Equipartition.mem_source.1 ha
  obtain ⟨g, -, -, rfl⟩ := mem_toEquipartition_pieces.1 hp
  exact hap.1

@[simp]
theorem toEquipartition_target (f : Equidecomp X G) : f.toEquipartition.target = f.target := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨p, hp, a, ha, rfl⟩ := Equipartition.mem_target.1 hy
    obtain ⟨g, -, -, rfl⟩ := mem_toEquipartition_pieces.1 hp
    simpa only [apply_eq_smul_of_mem_piece ha] using apply_mem_target ha.1
  · have ha := f.toPartialEquiv.map_target hy
    refine Equipartition.mem_target.2 ⟨_, mk_piece_choose_mem ha, _, mem_piece_choose ha, ?_⟩
    exact (apply_eq_smul_of_mem_piece (mem_piece_choose ha)).symm.trans
      (f.toPartialEquiv.right_inv hy)

end SMul

section IsLeftCancelSMul

variable [SMul G X] [IsLeftCancelSMul G X]

namespace Equipartition

variable {E : Equipartition X G} {p : Set X × G} {x y : X}

open scoped Classical in
private theorem dite_mem_smul (hp : p ∈ E.pieces) (hx : x ∈ p.1) :
    (if h : ∃ q ∈ E.pieces, p.2 • x ∈ q.2 • q.1 then (mem_smul_set.1 h.choose_spec.2).choose
      else p.2 • x) = x := by
  have h : ∃ q ∈ E.pieces, p.2 • x ∈ q.2 • q.1 := ⟨p, hp, smul_mem_smul_set hx⟩
  rw [dite_eq_left h]
  -- The chosen preimage lies in the piece of `p`, which `p.2` moves injectively.
  have hq := E.eq_of_mem_smul h.choose_spec.1 hp h.choose_spec.2 (smul_mem_smul_set hx)
  exact IsLeftCancelSMul.left_cancel p.2 _ _ <|
    (congrArg (· • _) (congrArg Prod.snd hq)).symm.trans
      (mem_smul_set.1 h.choose_spec.2).choose_spec.2

open scoped Classical in
/-- The equidecomposition of an equipartition: each source piece `Aᵢ` is moved by its group
element `gᵢ`, giving a bijection from the source onto the target, whose inverse sends a point of
`gᵢ • Aᵢ` to its unique preimage in `Aᵢ`. The map fixes the points outside the source, and its
inverse those outside the target. -/
noncomputable def toEquidecomp (E : Equipartition X G) : Equidecomp X G where
  toFun x := if h : ∃ p ∈ E.pieces, x ∈ p.1 then h.choose.2 • x else x
  invFun y := if h : ∃ p ∈ E.pieces, y ∈ p.2 • p.1 then (mem_smul_set.1 h.choose_spec.2).choose
    else y
  source := E.source
  target := E.target
  map_source' x hx := by
    obtain ⟨p, hp, hx⟩ := mem_source.1 hx
    rw [dite_mem_fst hp hx]
    exact smul_subset_target hp (smul_mem_smul_set hx)
  map_target' y hy := by
    obtain ⟨p, hp, x, hx, rfl⟩ := mem_target.1 hy
    rw [dite_mem_smul hp hx]
    exact fst_subset_source hp hx
  left_inv' x hx := by
    obtain ⟨p, hp, hx⟩ := mem_source.1 hx
    simp only [dite_mem_fst hp hx, dite_mem_smul hp hx]
  right_inv' y hy := by
    obtain ⟨p, hp, x, hx, rfl⟩ := mem_target.1 hy
    simp only [dite_mem_smul hp hx, dite_mem_fst hp hx]
  isDecompOn' := by
    refine ⟨E.pieces.image Prod.snd, fun x hx ↦ ?_⟩
    obtain ⟨p, hp, hx⟩ := mem_source.1 hx
    exact ⟨p.2, Finset.mem_image_of_mem _ hp, dite_mem_fst hp hx⟩

@[simp]
theorem toEquidecomp_source (E : Equipartition X G) : E.toEquidecomp.source = E.source :=
  (rfl)

@[simp]
theorem toEquidecomp_target (E : Equipartition X G) : E.toEquidecomp.target = E.target :=
  (rfl)

/-- The equidecomposition of an equipartition moves each source piece by its group element. -/
theorem toEquidecomp_apply (hp : p ∈ E.pieces) (hx : x ∈ p.1) : E.toEquidecomp x = p.2 • x :=
  dite_mem_fst hp hx

/-- The equidecomposition of an equipartition only uses the group elements of its pieces. -/
theorem isDecompOn_toEquidecomp [DecidableEq G] (E : Equipartition X G) :
    IsDecompOn E.toEquidecomp E.source (E.pieces.image Prod.snd) := fun x hx ↦ by
  obtain ⟨p, hp, hx⟩ := mem_source.1 hx
  exact ⟨p.2, Finset.mem_image_of_mem _ hp, toEquidecomp_apply hp hx⟩

end Equipartition

/-- Converting an equidecomposition to an equipartition and back recovers it on its source. -/
theorem toEquidecomp_toEquipartition (f : Equidecomp X G) :
    f.toEquipartition.toEquidecomp.toPartialEquiv ≈ f.toPartialEquiv := by
  refine ⟨by simp, fun x hx ↦ ?_⟩
  obtain ⟨p, hp, hx⟩ := Equipartition.mem_source.1 hx
  exact (Equipartition.toEquidecomp_apply hp hx).trans
    (apply_eq_smul_of_mem_toEquipartition hp hx).symm

/-- Two sets are related by an equidecomposition exactly when they are the source and the target
of an equipartition. -/
theorem exists_iff_exists_equipartition {A B : Set X} :
    (∃ f : Equidecomp X G, f.source = A ∧ f.target = B) ↔
      ∃ E : Equipartition X G, E.source = A ∧ E.target = B :=
  ⟨fun ⟨f, hA, hB⟩ ↦ ⟨f.toEquipartition, f.toEquipartition_source.trans hA,
    f.toEquipartition_target.trans hB⟩, fun ⟨E, hA, hB⟩ ↦ ⟨E.toEquidecomp, hA, hB⟩⟩

/-- **Equidecompositions as partitions.** Two sets `A` and `B` are related by an
equidecomposition exactly when there are a finite partition of `A` and a group element `γ s` for
each part `s`, such that the translates `γ s • s` are pairwise disjoint with union `B`. -/
theorem exists_iff_exists_finpartition [Nonempty G] {A B : Set X} :
    (∃ f : Equidecomp X G, f.source = A ∧ f.target = B) ↔
      ∃ (P : Finpartition A) (γ : Set X → G),
        (P.parts : Set (Set X)).PairwiseDisjoint (fun s ↦ γ s • s) ∧
          ⋃ s ∈ P.parts, γ s • s = B := by
  rw [exists_iff_exists_equipartition]
  constructor
  · rintro ⟨E, rfl, rfl⟩
    exact ⟨E.sourceFinpartition, E.exists_pairwiseDisjoint_smul_sourceFinpartition⟩
  · rintro ⟨P, γ, hγ, rfl⟩
    exact ⟨.ofFinpartition P γ hγ, by simp, by simp⟩

end IsLeftCancelSMul

section Group

variable [Group G] [MulAction G X] {E : Equipartition X G} {p : Set X × G} {y : X}

/-- The inverse of the equidecomposition of an equipartition moves each target piece `gᵢ • Aᵢ`
by `gᵢ⁻¹`. -/
theorem Equipartition.toEquidecomp_symm_apply (hp : p ∈ E.pieces) (hy : y ∈ p.2 • p.1) :
    E.toEquidecomp.symm y = p.2⁻¹ • y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [inv_smul_smul]
  exact dite_mem_smul hp hx

end Group

end Equidecomp
