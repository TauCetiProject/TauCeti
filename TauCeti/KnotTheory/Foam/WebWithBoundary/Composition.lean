/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.WebWithBoundary.Basic
public import TauCeti.Logic.Equiv.Sum
public import TauCeti.Logic.Equiv.Trace

/-!
# Placing labelled webs side by side and stacking them

`WebWithBoundary.tensor f g` places `f` to the left of `g`: the boundary words are concatenated,
and vertices, edges and circles are the disjoint unions of those of `f` and `g`.

`WebWithBoundary.comp f g` stacks `g` on top of `f` along the target word `t` of `f`, which is
the source word of `g`. Each position of `t` is the target of an edge on one side and the source
of an edge on the other, so stacking gives the equivalence `WebWithBoundary.glueEquiv f g` from
the outer sources and the positions of `t` to the outer targets and the positions of `t`. Its
trace `Equiv.trace` follows an edge across the middle word, possibly several times, until it
reaches an outer target. The edges which never leave the middle word close up into vertex-free
circles, the cycles `Equiv.TraceCycle` of the gluing equivalence. Every edge crossing the middle
word keeps its label, since the two sides of each position carry its label.

No relation such as associativity or interchange is asserted here: these are finite records,
and identifications of isomorphic webs are separate statements.

The composition of webs follows Goertz–Marino–Wedrich, *Monoidal 2-categories from foam
evaluation*, arXiv:2602.11120v1, Construction 4.6.
-/

public section

namespace TauCeti

universe w

variable {Λ : Type w}

open WebBoundary

namespace WebWithBoundary

variable [Add Λ] {s t r s' t' : WebBoundary Λ}

/-! ### Side-by-side placement -/

section Tensor

variable (f : WebWithBoundary Λ s t) (g : WebWithBoundary Λ s' t')

/-- The sources of a side-by-side placement are those of its two factors. -/
def tensorTailEquiv :
    (f.Merge ⊕ g.Merge) ⊕ (f.Split ⊕ g.Split) × Fin 2 ⊕ Port (s ++ s') true ⊕
        Port (t ++ t') false ≃ f.Tail ⊕ g.Tail :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.sumProdDistrib _ _ _)
    (Equiv.sumCongr (portAppendEquiv s s' true) (portAppendEquiv t t' false)))).trans
    (Equiv.sumInterleave _ _ _ _ _ _ _ _)

/-- The targets of a side-by-side placement are those of its two factors. -/
def tensorHeadEquiv :
    (f.Merge ⊕ g.Merge) × Fin 2 ⊕ (f.Split ⊕ g.Split) ⊕ Port (s ++ s') false ⊕
        Port (t ++ t') true ≃ f.Head ⊕ g.Head :=
  (Equiv.sumCongr (Equiv.sumProdDistrib _ _ _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (portAppendEquiv s s' false) (portAppendEquiv t t' true)))).trans
    (Equiv.sumInterleave _ _ _ _ _ _ _ _)

/-- A merge source in the left factor stays in that factor under tensoring. -/
@[simp] theorem tensorTailEquiv_merge_inl (v : f.Merge) :
    tensorTailEquiv f g (.inl (.inl v)) = .inl (.inl v) := by
  simp [tensorTailEquiv]

/-- A merge target in the left factor stays in that factor under tensoring. -/
@[simp] theorem tensorHeadEquiv_merge_inl (v : f.Merge) (j : Fin 2) :
    tensorHeadEquiv f g (.inl (.inl v, j)) = .inl (.inl (v, j)) := by
  simp [tensorHeadEquiv]

/-- A split source in the left factor stays in that factor under tensoring. -/
@[simp] theorem tensorTailEquiv_split_inl (v : f.Split) (j : Fin 2) :
    tensorTailEquiv f g (.inr (.inl (.inl v, j))) = .inl (.inr (.inl (v, j))) := by
  simp [tensorTailEquiv]

/-- A split target in the left factor stays in that factor under tensoring. -/
@[simp] theorem tensorHeadEquiv_split_inl (v : f.Split) :
    tensorHeadEquiv f g (.inr (.inl (.inl v))) = .inl (.inr (.inl v)) := by
  simp [tensorHeadEquiv]

/-- A merge source in the right factor stays in that factor under tensoring. -/
@[simp] theorem tensorTailEquiv_merge_inr (v : g.Merge) :
    tensorTailEquiv f g (.inl (.inr v)) = .inr (.inl v) := by
  simp [tensorTailEquiv]

/-- A merge target in the right factor stays in that factor under tensoring. -/
@[simp] theorem tensorHeadEquiv_merge_inr (v : g.Merge) (j : Fin 2) :
    tensorHeadEquiv f g (.inl (.inr v, j)) = .inr (.inl (v, j)) := by
  simp [tensorHeadEquiv]

/-- A split source in the right factor stays in that factor under tensoring. -/
@[simp] theorem tensorTailEquiv_split_inr (v : g.Split) (j : Fin 2) :
    tensorTailEquiv f g (.inr (.inl (.inr v, j))) = .inr (.inr (.inl (v, j))) := by
  simp [tensorTailEquiv]

/-- A split target in the right factor stays in that factor under tensoring. -/
@[simp] theorem tensorHeadEquiv_split_inr (v : g.Split) :
    tensorHeadEquiv f g (.inr (.inl (.inr v))) = .inr (.inr (.inl v)) := by
  simp [tensorHeadEquiv]

/-- A source port from the left factor stays in that factor under tensoring. -/
@[simp] theorem tensorTailEquiv_source_inl (p : Port s true) :
    tensorTailEquiv f g (.inr (.inr (.inl ((portAppendEquiv s s' true).symm
      (.inl p))))) = .inl (.inr (.inr (.inl p))) := by
  simp [tensorTailEquiv]

/-- A source port from the right factor stays in that factor under tensoring. -/
@[simp] theorem tensorTailEquiv_source_inr (p : Port s' true) :
    tensorTailEquiv f g (.inr (.inr (.inl ((portAppendEquiv s s' true).symm
      (.inr p))))) = .inr (.inr (.inr (.inl p))) := by
  simp [tensorTailEquiv]

/-- A target port from the left factor stays in that factor under tensoring. -/
@[simp] theorem tensorTailEquiv_target_inl (p : Port t false) :
    tensorTailEquiv f g (.inr (.inr (.inr ((portAppendEquiv t t' false).symm
      (.inl p))))) = .inl (.inr (.inr (.inr p))) := by
  simp [tensorTailEquiv]

/-- A target port from the right factor stays in that factor under tensoring. -/
@[simp] theorem tensorTailEquiv_target_inr (p : Port t' false) :
    tensorTailEquiv f g (.inr (.inr (.inr ((portAppendEquiv t t' false).symm
      (.inr p))))) = .inr (.inr (.inr (.inr p))) := by
  simp [tensorTailEquiv]

/-- A source port from the left factor stays in that factor under tensoring. -/
@[simp] theorem tensorHeadEquiv_source_inl (p : Port s false) :
    tensorHeadEquiv f g (.inr (.inr (.inl ((portAppendEquiv s s' false).symm
      (.inl p))))) = .inl (.inr (.inr (.inl p))) := by
  simp [tensorHeadEquiv]

/-- A source port from the right factor stays in that factor under tensoring. -/
@[simp] theorem tensorHeadEquiv_source_inr (p : Port s' false) :
    tensorHeadEquiv f g (.inr (.inr (.inl ((portAppendEquiv s s' false).symm
      (.inr p))))) = .inr (.inr (.inr (.inl p))) := by
  simp [tensorHeadEquiv]

/-- A target port from the left factor stays in that factor under tensoring. -/
@[simp] theorem tensorHeadEquiv_target_inl (p : Port t true) :
    tensorHeadEquiv f g (.inr (.inr (.inr ((portAppendEquiv t t' true).symm
      (.inl p))))) = .inl (.inr (.inr (.inr p))) := by
  simp [tensorHeadEquiv]

/-- A target port from the right factor stays in that factor under tensoring. -/
@[simp] theorem tensorHeadEquiv_target_inr (p : Port t' true) :
    tensorHeadEquiv f g (.inr (.inr (.inr ((portAppendEquiv t t' true).symm
      (.inr p))))) = .inr (.inr (.inr (.inr p))) := by
  simp [tensorHeadEquiv]

private theorem tensorLabel_tensorNext_symm
    (h : (f.Merge ⊕ g.Merge) × Fin 2 ⊕ (f.Split ⊕ g.Split) ⊕ Port (s ++ s') false ⊕
      Port (t ++ t') true) :
    Sum.elim f.label g.label (tensorTailEquiv f g (((tensorTailEquiv f g).trans
      ((f.next.sumCongr g.next).trans (tensorHeadEquiv f g).symm)).symm h)) =
      Sum.elim f.headLabel g.headLabel (tensorHeadEquiv f g h) := by
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rcases tensorHeadEquiv f g h with h | h <;> simp [headLabel_def]

/-- Place `f` to the left of `g`. -/
@[expose] def tensor : WebWithBoundary Λ (s ++ s') (t ++ t') where
  Merge := f.Merge ⊕ g.Merge
  Split := f.Split ⊕ g.Split
  Circle := f.Circle ⊕ g.Circle
  next := (tensorTailEquiv f g).trans ((f.next.sumCongr g.next).trans (tensorHeadEquiv f g).symm)
  label x := Sum.elim f.label g.label (tensorTailEquiv f g x)
  circleLabel := Sum.elim f.circleLabel g.circleLabel
  merge_add := by
    rintro (v | v) <;> rw [tensorLabel_tensorNext_symm, tensorLabel_tensorNext_symm]
    · simpa only [tensorTailEquiv_merge_inl, tensorHeadEquiv_merge_inl, Sum.elim_inl]
        using f.headLabel_add_headLabel v
    · simpa only [tensorTailEquiv_merge_inr, tensorHeadEquiv_merge_inr, Sum.elim_inr]
        using g.headLabel_add_headLabel v
  split_add := by
    rintro (v | v) <;> rw [tensorLabel_tensorNext_symm]
    · simpa only [tensorTailEquiv_split_inl, tensorHeadEquiv_split_inl, Sum.elim_inl]
        using f.label_add_label v
    · simpa only [tensorTailEquiv_split_inr, tensorHeadEquiv_split_inr, Sum.elim_inr]
        using g.label_add_label v
  label_source_up p := by
    obtain ⟨q, rfl⟩ := (portAppendEquiv s s' true).symm.surjective p
    rcases q with q | q
    · simpa only [tensorTailEquiv_source_inl, Sum.elim_inl,
        Fin.getElem_fin, getElem_portAppendEquiv_symm_inl] using f.label_source_up q
    · simpa only [tensorTailEquiv_source_inr, Sum.elim_inr,
        Fin.getElem_fin, getElem_portAppendEquiv_symm_inr] using g.label_source_up q
  label_target_down p := by
    obtain ⟨q, rfl⟩ := (portAppendEquiv t t' false).symm.surjective p
    rcases q with q | q
    · simpa only [tensorTailEquiv_target_inl, Sum.elim_inl,
        Fin.getElem_fin, getElem_portAppendEquiv_symm_inl] using f.label_target_down q
    · simpa only [tensorTailEquiv_target_inr, Sum.elim_inr,
        Fin.getElem_fin, getElem_portAppendEquiv_symm_inr] using g.label_target_down q
  label_source_down p := by
    rw [tensorLabel_tensorNext_symm]
    obtain ⟨q, rfl⟩ := (portAppendEquiv s s' false).symm.surjective p
    rcases q with q | q
    · simpa only [tensorHeadEquiv_source_inl, Sum.elim_inl,
        Fin.getElem_fin, getElem_portAppendEquiv_symm_inl] using f.headLabel_source_down q
    · simpa only [tensorHeadEquiv_source_inr, Sum.elim_inr,
        Fin.getElem_fin, getElem_portAppendEquiv_symm_inr] using g.headLabel_source_down q
  label_target_up p := by
    rw [tensorLabel_tensorNext_symm]
    obtain ⟨q, rfl⟩ := (portAppendEquiv t t' true).symm.surjective p
    rcases q with q | q
    · simpa only [tensorHeadEquiv_target_inl, Sum.elim_inl,
        Fin.getElem_fin, getElem_portAppendEquiv_symm_inl] using f.headLabel_target_up q
    · simpa only [tensorHeadEquiv_target_inr, Sum.elim_inr,
        Fin.getElem_fin, getElem_portAppendEquiv_symm_inr] using g.headLabel_target_up q

/-- Tensoring follows an edge in its factor and transports its target back. -/
@[simp] theorem tensor_next :
    (tensor f g).next =
      (tensorTailEquiv f g).trans ((f.next.sumCongr g.next).trans (tensorHeadEquiv f g).symm) :=
  (rfl)

/-- An edge of a tensor product keeps its label in its factor. -/
@[simp] theorem tensor_label (x : (tensor f g).Tail) :
    (tensor f g).label x = Sum.elim f.label g.label (tensorTailEquiv f g x) := (rfl)

/-- A circle of a tensor product keeps its label in its factor. -/
@[simp] theorem tensor_circleLabel (c : (tensor f g).Circle) :
    (tensor f g).circleLabel c = Sum.elim f.circleLabel g.circleLabel c := (rfl)

/-- An edge of a side-by-side placement has the label of the edge of `f` or `g` at its
target. -/
theorem tensor_headLabel (h : (tensor f g).Head) :
    (tensor f g).headLabel h = Sum.elim f.headLabel g.headLabel (tensorHeadEquiv f g h) := by
  rw [headLabel_def]
  exact tensorLabel_tensorNext_symm f g h

@[simp] theorem card_merge_tensor :
    Nat.card (tensor f g).Merge = Nat.card f.Merge + Nat.card g.Merge :=
  Nat.card_sum

@[simp] theorem card_split_tensor :
    Nat.card (tensor f g).Split = Nat.card f.Split + Nat.card g.Split :=
  Nat.card_sum

end Tensor

/-! ### Stacking -/

section Comp

variable (f : WebWithBoundary Λ s t) (g : WebWithBoundary Λ t r)

/-- The middle positions at which `g` is stacked on `f`: each is the source of an edge on one
side and the target of an edge on the other. -/
abbrev Middle (t : WebBoundary Λ) : Type := Port t false ⊕ Port t true

/-- The sources of `f` and `g` are the outer sources of the stack and its middle positions. -/
def compTailEquiv :
    f.Tail ⊕ g.Tail ≃
      ((f.Merge ⊕ g.Merge) ⊕ (f.Split ⊕ g.Split) × Fin 2 ⊕ Port s true ⊕ Port r false) ⊕
        Middle t where
  toFun
    | .inl (.inl v) => .inl (.inl (.inl v))
    | .inl (.inr (.inl (v, j))) => .inl (.inr (.inl (.inl v, j)))
    | .inl (.inr (.inr (.inl p))) => .inl (.inr (.inr (.inl p)))
    | .inl (.inr (.inr (.inr q))) => .inr (.inl q)
    | .inr (.inl v) => .inl (.inl (.inr v))
    | .inr (.inr (.inl (v, j))) => .inl (.inr (.inl (.inr v, j)))
    | .inr (.inr (.inr (.inl q))) => .inr (.inr q)
    | .inr (.inr (.inr (.inr p))) => .inl (.inr (.inr (.inr p)))
  invFun
    | .inl (.inl (.inl v)) => .inl (.inl v)
    | .inl (.inl (.inr v)) => .inr (.inl v)
    | .inl (.inr (.inl (.inl v, j))) => .inl (.inr (.inl (v, j)))
    | .inl (.inr (.inl (.inr v, j))) => .inr (.inr (.inl (v, j)))
    | .inl (.inr (.inr (.inl p))) => .inl (.inr (.inr (.inl p)))
    | .inl (.inr (.inr (.inr p))) => .inr (.inr (.inr (.inr p)))
    | .inr (.inl q) => .inl (.inr (.inr (.inr q)))
    | .inr (.inr q) => .inr (.inr (.inr (.inl q)))
  left_inv := by
    rintro ((v | ⟨v, j⟩ | p | q) | (v | ⟨v, j⟩ | q | p)) <;> rfl
  right_inv := by
    rintro (((v | v) | ⟨v | v, j⟩ | p | p) | q | q) <;> rfl

/-- The targets of `f` and `g` are the outer targets of the stack and its middle positions. -/
def compHeadEquiv :
    f.Head ⊕ g.Head ≃
      ((f.Merge ⊕ g.Merge) × Fin 2 ⊕ (f.Split ⊕ g.Split) ⊕ Port s false ⊕ Port r true) ⊕
        Middle t where
  toFun
    | .inl (.inl (v, j)) => .inl (.inl (.inl v, j))
    | .inl (.inr (.inl v)) => .inl (.inr (.inl (.inl v)))
    | .inl (.inr (.inr (.inl p))) => .inl (.inr (.inr (.inl p)))
    | .inl (.inr (.inr (.inr q))) => .inr (.inr q)
    | .inr (.inl (v, j)) => .inl (.inl (.inr v, j))
    | .inr (.inr (.inl v)) => .inl (.inr (.inl (.inr v)))
    | .inr (.inr (.inr (.inl q))) => .inr (.inl q)
    | .inr (.inr (.inr (.inr p))) => .inl (.inr (.inr (.inr p)))
  invFun
    | .inl (.inl (.inl v, j)) => .inl (.inl (v, j))
    | .inl (.inl (.inr v, j)) => .inr (.inl (v, j))
    | .inl (.inr (.inl (.inl v))) => .inl (.inr (.inl v))
    | .inl (.inr (.inl (.inr v))) => .inr (.inr (.inl v))
    | .inl (.inr (.inr (.inl p))) => .inl (.inr (.inr (.inl p)))
    | .inl (.inr (.inr (.inr p))) => .inr (.inr (.inr (.inr p)))
    | .inr (.inl q) => .inr (.inr (.inr (.inl q)))
    | .inr (.inr q) => .inl (.inr (.inr (.inr q)))
  left_inv := by
    rintro ((⟨v, j⟩ | v | p | q) | (⟨v, j⟩ | v | q | p)) <;> rfl
  right_inv := by
    rintro ((⟨v | v, j⟩ | (v | v) | p | p) | q | q) <;> rfl

/-- The source of a merge in the left factor, read in the stack. -/
@[simp] theorem compTailEquiv_merge_inl (v : f.Merge) :
    compTailEquiv f g (.inl (.inl v)) = .inl (.inl (.inl v)) := (rfl)

/-- The source of a split in the left factor, read in the stack. -/
@[simp] theorem compTailEquiv_split_inl (v : f.Split) (j : Fin 2) :
    compTailEquiv f g (.inl (.inr (.inl (v, j)))) = .inl (.inr (.inl (.inl v, j))) := (rfl)

/-- The source of a source boundary strand in the left factor, read in the stack. -/
@[simp] theorem compTailEquiv_source_inl (p : Port s true) :
    compTailEquiv f g (.inl (.inr (.inr (.inl p)))) = .inl (.inr (.inr (.inl p))) := (rfl)

/-- The source of a target boundary strand in the left factor, read in the stack. -/
@[simp] theorem compTailEquiv_target_inl (p : Port t false) :
    compTailEquiv f g (.inl (.inr (.inr (.inr p)))) = .inr (.inl p) := (rfl)

/-- The source of a merge in the right factor, read in the stack. -/
@[simp] theorem compTailEquiv_merge_inr (v : g.Merge) :
    compTailEquiv f g (.inr (.inl v)) = .inl (.inl (.inr v)) := (rfl)

/-- The source of a split in the right factor, read in the stack. -/
@[simp] theorem compTailEquiv_split_inr (v : g.Split) (j : Fin 2) :
    compTailEquiv f g (.inr (.inr (.inl (v, j)))) = .inl (.inr (.inl (.inr v, j))) := (rfl)

/-- The source of a source boundary strand in the right factor, read in the stack. -/
@[simp] theorem compTailEquiv_source_inr (p : Port t true) :
    compTailEquiv f g (.inr (.inr (.inr (.inl p)))) = .inr (.inr p) := (rfl)

/-- The source of a target boundary strand in the right factor, read in the stack. -/
@[simp] theorem compTailEquiv_target_inr (p : Port r false) :
    compTailEquiv f g (.inr (.inr (.inr (.inr p)))) = .inl (.inr (.inr (.inr p))) := (rfl)

/-- The target of a merge in the left factor, read in the stack. -/
@[simp] theorem compHeadEquiv_merge_inl (v : f.Merge) (j : Fin 2) :
    compHeadEquiv f g (.inl (.inl (v, j))) = .inl (.inl (.inl v, j)) := (rfl)

/-- The target of a split in the left factor, read in the stack. -/
@[simp] theorem compHeadEquiv_split_inl (v : f.Split) :
    compHeadEquiv f g (.inl (.inr (.inl v))) = .inl (.inr (.inl (.inl v))) := (rfl)

/-- The target of a source boundary strand in the left factor, read in the stack. -/
@[simp] theorem compHeadEquiv_source_inl (p : Port s false) :
    compHeadEquiv f g (.inl (.inr (.inr (.inl p)))) = .inl (.inr (.inr (.inl p))) := (rfl)

/-- The target of a target boundary strand in the left factor, read in the stack. -/
@[simp] theorem compHeadEquiv_target_inl (p : Port t true) :
    compHeadEquiv f g (.inl (.inr (.inr (.inr p)))) = .inr (.inr p) := (rfl)

/-- The target of a merge in the right factor, read in the stack. -/
@[simp] theorem compHeadEquiv_merge_inr (v : g.Merge) (j : Fin 2) :
    compHeadEquiv f g (.inr (.inl (v, j))) = .inl (.inl (.inr v, j)) := (rfl)

/-- The target of a split in the right factor, read in the stack. -/
@[simp] theorem compHeadEquiv_split_inr (v : g.Split) :
    compHeadEquiv f g (.inr (.inr (.inl v))) = .inl (.inr (.inl (.inr v))) := (rfl)

/-- The target of a source boundary strand in the right factor, read in the stack. -/
@[simp] theorem compHeadEquiv_source_inr (p : Port t false) :
    compHeadEquiv f g (.inr (.inr (.inr (.inl p)))) = .inr (.inl p) := (rfl)

/-- The target of a target boundary strand in the right factor, read in the stack. -/
@[simp] theorem compHeadEquiv_target_inr (p : Port r true) :
    compHeadEquiv f g (.inr (.inr (.inr (.inr p)))) = .inl (.inr (.inr (.inr p))) := (rfl)

/-- The gluing equivalence of a stack: from the outer sources and middle positions to the
outer targets and middle positions, following the edges of `f` and `g`. -/
def glueEquiv :
    ((f.Merge ⊕ g.Merge) ⊕ (f.Split ⊕ g.Split) × Fin 2 ⊕ Port s true ⊕ Port r false) ⊕
        Middle t ≃
      ((f.Merge ⊕ g.Merge) × Fin 2 ⊕ (f.Split ⊕ g.Split) ⊕ Port s false ⊕ Port r true) ⊕
        Middle t :=
  (compTailEquiv f g).symm.trans ((f.next.sumCongr g.next).trans (compHeadEquiv f g))

/-- Gluing follows an edge in its factor and reads its target in the stack. -/
theorem glueEquiv_apply (x) :
    glueEquiv f g x =
      compHeadEquiv f g ((f.next.sumCongr g.next) ((compTailEquiv f g).symm x)) := (rfl)

/-- Labels at the sources of the two webs, read through the stack. -/
def glueTailLabel
    (x : ((f.Merge ⊕ g.Merge) ⊕ (f.Split ⊕ g.Split) × Fin 2 ⊕ Port s true ⊕ Port r false) ⊕
      Middle t) : Λ :=
  Sum.elim f.label g.label ((compTailEquiv f g).symm x)

/-- A merge source in the left factor keeps its label in the stack. -/
@[simp] theorem glueTailLabel_inl_merge_inl (v : f.Merge) :
    glueTailLabel f g (.inl (.inl (.inl v))) = f.label (.inl v) := (rfl)

/-- A merge source in the right factor keeps its label in the stack. -/
@[simp] theorem glueTailLabel_inl_merge_inr (v : g.Merge) :
    glueTailLabel f g (.inl (.inl (.inr v))) = g.label (.inl v) := (rfl)

/-- A split source in the left factor keeps its label in the stack. -/
@[simp] theorem glueTailLabel_inl_split_inl (v : f.Split) (j : Fin 2) :
    glueTailLabel f g (.inl (.inr (.inl (.inl v, j)))) = f.label (.inr (.inl (v, j))) := (rfl)

/-- A split source in the right factor keeps its label in the stack. -/
@[simp] theorem glueTailLabel_inl_split_inr (v : g.Split) (j : Fin 2) :
    glueTailLabel f g (.inl (.inr (.inl (.inr v, j)))) = g.label (.inr (.inl (v, j))) := (rfl)

/-- Reading a boundary edge label through the stack keeps its label in its factor. -/
@[simp] theorem glueTailLabel_inl_source (p : Port s true) :
    glueTailLabel f g (.inl (.inr (.inr (.inl p)))) = f.label (.inr (.inr (.inl p))) := (rfl)

/-- Reading a boundary edge label through the stack keeps its label in its factor. -/
@[simp] theorem glueTailLabel_inl_target (p : Port r false) :
    glueTailLabel f g (.inl (.inr (.inr (.inr p)))) = g.label (.inr (.inr (.inr p))) := (rfl)

/-- Reading a middle edge label through the stack keeps its label in its factor. -/
@[simp] theorem glueTailLabel_inr_inl (p : Port t false) :
    glueTailLabel f g (.inr (.inl p)) = f.label (.inr (.inr (.inr p))) := (rfl)

/-- Reading a middle edge label through the stack keeps its label in its factor. -/
@[simp] theorem glueTailLabel_inr_inr (p : Port t true) :
    glueTailLabel f g (.inr (.inr p)) = g.label (.inr (.inr (.inl p))) := (rfl)

/-- Labels at the targets of the two webs, read through the stack. -/
def glueHeadLabel
    (x : ((f.Merge ⊕ g.Merge) × Fin 2 ⊕ (f.Split ⊕ g.Split) ⊕ Port s false ⊕ Port r true) ⊕
      Middle t) : Λ :=
  Sum.elim f.headLabel g.headLabel ((compHeadEquiv f g).symm x)

/-- A merge target in the left factor keeps its label in the stack. -/
@[simp] theorem glueHeadLabel_inl_merge_inl (v : f.Merge) (j : Fin 2) :
    glueHeadLabel f g (.inl (.inl (.inl v, j))) = f.headLabel (.inl (v, j)) := (rfl)

/-- A merge target in the right factor keeps its label in the stack. -/
@[simp] theorem glueHeadLabel_inl_merge_inr (v : g.Merge) (j : Fin 2) :
    glueHeadLabel f g (.inl (.inl (.inr v, j))) = g.headLabel (.inl (v, j)) := (rfl)

/-- A split target in the left factor keeps its label in the stack. -/
@[simp] theorem glueHeadLabel_inl_split_inl (v : f.Split) :
    glueHeadLabel f g (.inl (.inr (.inl (.inl v)))) = f.headLabel (.inr (.inl v)) := (rfl)

/-- A split target in the right factor keeps its label in the stack. -/
@[simp] theorem glueHeadLabel_inl_split_inr (v : g.Split) :
    glueHeadLabel f g (.inl (.inr (.inl (.inr v)))) = g.headLabel (.inr (.inl v)) := (rfl)

/-- An outer source boundary target keeps its label in the left factor. -/
@[simp] theorem glueHeadLabel_inl_source (p : Port s false) :
    glueHeadLabel f g (.inl (.inr (.inr (.inl p)))) = f.headLabel (.inr (.inr (.inl p))) := (rfl)

/-- An outer target boundary target keeps its label in the right factor. -/
@[simp] theorem glueHeadLabel_inl_target (p : Port r true) :
    glueHeadLabel f g (.inl (.inr (.inr (.inr p)))) = g.headLabel (.inr (.inr (.inr p))) := (rfl)

/-- A downward middle target keeps its label in the right factor. -/
@[simp] theorem glueHeadLabel_inr_inl (p : Port t false) :
    glueHeadLabel f g (.inr (.inl p)) = g.headLabel (.inr (.inr (.inl p))) := (rfl)

/-- An upward middle target keeps its label in the left factor. -/
@[simp] theorem glueHeadLabel_inr_inr (p : Port t true) :
    glueHeadLabel f g (.inr (.inr p)) = f.headLabel (.inr (.inr (.inr p))) := (rfl)

theorem glueHeadLabel_glueEquiv (x) :
    glueHeadLabel f g (glueEquiv f g x) = glueTailLabel f g x := by
  simp only [glueHeadLabel, glueEquiv, glueTailLabel, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases (compTailEquiv f g).symm x with y | y <;> simp

/-- Both sides of a middle position carry its label. -/
theorem glueTailLabel_inr (u : Middle t) :
    glueTailLabel f g (.inr u) = glueHeadLabel f g (.inr u) := by
  rcases u with q | q
  · exact (f.label_target_down q).trans (g.headLabel_source_down q).symm
  · exact (g.label_source_up q).trans (f.headLabel_target_up q).symm

/-- An edge of a stack has the label of the edge of `f` or `g` at its outer target. -/
private theorem glueTailLabel_trace_symm
    (h : (f.Merge ⊕ g.Merge) × Fin 2 ⊕ (f.Split ⊕ g.Split) ⊕ Port s false ⊕ Port r true) :
    glueTailLabel f g (.inl ((glueEquiv f g).trace.symm h)) = glueHeadLabel f g (.inl h) := by
  rw [← Equiv.apply_inl_trace _ _ _ (glueHeadLabel_glueEquiv f g)
    (glueTailLabel_inr f g), Equiv.apply_symm_apply]

/-- The label of a circle closing up in the middle of a stack. -/
noncomputable def middleCircleLabel : (glueEquiv f g).TraceCycle → Λ :=
  Equiv.TraceCycle.lift _ (fun u ↦ glueTailLabel f g (.inr u)) fun u u' h ↦ by
    rw [glueTailLabel_inr, ← h, glueHeadLabel_glueEquiv]

@[simp] theorem middleCircleLabel_mk (u : (glueEquiv f g).traceLoop) :
    middleCircleLabel f g ⟦u⟧ = glueTailLabel f g (.inr u.val) :=
  Equiv.TraceCycle.lift_mk _ _ _ u

/-- Stack `g` on top of `f`. Edges are joined across the middle word by `Equiv.trace`, and the
edges closing up in the middle become vertex-free circles. -/
@[expose] noncomputable def comp : WebWithBoundary Λ s r where
  Merge := f.Merge ⊕ g.Merge
  Split := f.Split ⊕ g.Split
  Circle := f.Circle ⊕ g.Circle ⊕ (glueEquiv f g).TraceCycle
  next := (glueEquiv f g).trace
  label x := glueTailLabel f g (.inl x)
  circleLabel := Sum.elim f.circleLabel (Sum.elim g.circleLabel (middleCircleLabel f g))
  merge_add := by
    rintro (v | v) <;> rw [glueTailLabel_trace_symm, glueTailLabel_trace_symm]
    · exact f.headLabel_add_headLabel v
    · exact g.headLabel_add_headLabel v
  split_add := by
    rintro (v | v) <;> rw [glueTailLabel_trace_symm]
    · exact f.label_add_label v
    · exact g.label_add_label v
  label_source_up p := by
    simpa only [glueTailLabel_inl_source] using f.label_source_up p
  label_target_down p := by
    simpa only [glueTailLabel_inl_target] using g.label_target_down p
  label_source_down p := by
    rw [glueTailLabel_trace_symm]
    exact f.headLabel_source_down p
  label_target_up p := by
    rw [glueTailLabel_trace_symm]
    exact g.headLabel_target_up p

/-- Stacking follows an edge through the middle word until it reaches an outer target. -/
@[simp] theorem comp_next : (comp f g).next = (glueEquiv f g).trace := (rfl)

/-- An edge of a stack keeps its label at its outer source. -/
@[simp] theorem comp_label (x : (comp f g).Tail) :
    (comp f g).label x = glueTailLabel f g (.inl x) := (rfl)

/-- Circles keep their labels in each factor or acquire their middle-loop label. -/
@[simp] theorem comp_circleLabel (c : (comp f g).Circle) :
    (comp f g).circleLabel c =
      Sum.elim f.circleLabel (Sum.elim g.circleLabel (middleCircleLabel f g)) c := (rfl)

/-- An edge of a stack has the label of the edge of `f` or `g` at its outer target. -/
theorem comp_headLabel (h : (comp f g).Head) :
    (comp f g).headLabel h = glueHeadLabel f g (.inl h) := by
  rw [headLabel_def]
  exact glueTailLabel_trace_symm f g h

@[simp] theorem card_merge_comp :
    Nat.card (comp f g).Merge = Nat.card f.Merge + Nat.card g.Merge :=
  Nat.card_sum

@[simp] theorem card_split_comp :
    Nat.card (comp f g).Split = Nat.card f.Split + Nat.card g.Split :=
  Nat.card_sum

instance isEmpty_merge_comp [IsEmpty f.Merge] [IsEmpty g.Merge] : IsEmpty (comp f g).Merge :=
  inferInstanceAs (IsEmpty (f.Merge ⊕ g.Merge))

instance isEmpty_split_comp [IsEmpty f.Split] [IsEmpty g.Split] : IsEmpty (comp f g).Split :=
  inferInstanceAs (IsEmpty (f.Split ⊕ g.Split))

/-- A middle position which is a downward strand is reached from the edge of `f` through it. -/
theorem glueEquiv_inr_inl (q : Port t false) :
    glueEquiv f g (.inr (.inl q)) = compHeadEquiv f g (.inl (f.next (.inr (.inr (.inr q))))) :=
  (rfl)

/-- A middle position which is an upward strand is reached from the edge of `g` through it. -/
theorem glueEquiv_inr_inr (q : Port t true) :
    glueEquiv f g (.inr (.inr q)) = compHeadEquiv f g (.inr (g.next (.inr (.inr (.inl q))))) :=
  (rfl)

end Comp

/-! ### Closing a cup by a cap -/

section CupCap

variable (a : Λ) (b : Bool)

/-- The loop permutation of a cup closed by a cap sends the downward middle position to the
upward one. -/
theorem traceLoopPerm_glueEquiv_cup_cap {x : (glueEquiv (cup a b) (cap a b)).traceLoop}
    {q : Port ([(a, b), (a, !b)] : WebBoundary Λ) false}
    (q' : Port ([(a, b), (a, !b)] : WebBoundary Λ) true) (hx : x.val = .inl q) :
    ((glueEquiv (cup a b) (cap a b)).traceLoopPerm x).val = .inr q' := by
  have h := (glueEquiv (cup a b) (cap a b)).apply_inr_eq_inr_traceLoopPerm x
  rw [hx, glueEquiv_inr_inl, cup_next, compHeadEquiv_target_inl] at h
  exact (Sum.inr_injective h).symm.trans (congrArg Sum.inr (Subsingleton.elim _ _))

/-- In a cup closed by a cap, the two middle positions lie on one loop. -/
theorem sameCycle_glueEquiv_cup_cap (x y : (glueEquiv (cup a b) (cap a b)).traceLoop) :
    (glueEquiv (cup a b) (cap a b)).traceLoopPerm.SameCycle x y := by
  rcases hx : x.val with q | q <;> rcases hy : y.val with q' | q'
  · obtain rfl : x = y := Subtype.ext (by rw [hx, hy, Subsingleton.elim q q'])
    exact .refl _ _
  · exact ⟨1, Subtype.ext ((traceLoopPerm_glueEquiv_cup_cap a b q' hx).trans hy.symm)⟩
  · exact Equiv.Perm.SameCycle.symm
      ⟨1, Subtype.ext ((traceLoopPerm_glueEquiv_cup_cap a b q hy).trans hx.symm)⟩
  · obtain rfl : x = y := Subtype.ext (by rw [hx, hy, Subsingleton.elim q q'])
    exact .refl _ _

/-- Every middle position of a cup closed by a cap carries the label `a`. -/
theorem glueTailLabel_cup_cap (u : Middle ([(a, b), (a, !b)] : WebBoundary Λ)) :
    glueTailLabel (cup a b) (cap a b) (.inr u) = a := by
  rcases u with q | q <;> simp only [glueTailLabel_inr_inl, glueTailLabel_inr_inr,
    cup_label, cap_label]

/-- **Closing a cup by a cap gives one circle**, labelled `a`, with no vertices or interval
edges. -/
theorem nonempty_iso_toClosedWeb_comp_cup_cap_circle :
    Nonempty (((cup a b).comp (cap a b)).toClosedWeb.Iso (LabeledClosedWeb.circle.{0} a)) := by
  obtain ⟨e⟩ := ((cup a b).comp (cap a b)).nonempty_iso_toClosedWeb_circles
  have hloop := (glueEquiv (cup a b) (cap a b)).mem_traceLoop_of_isEmpty
  let q₀ : Port ([(a, b), (a, !b)] : WebBoundary Λ) false :=
    ⟨if b then 1 else 0, by cases b <;> rfl⟩
  have : Subsingleton (glueEquiv (cup a b) (cap a b)).TraceCycle :=
    ⟨Quotient.ind₂ fun x y ↦ Quotient.sound (sameCycle_glueEquiv_cup_cap a b x y)⟩
  have : Unique ((cup a b).comp (cap a b)).Circle :=
    @Unique.mk' _ ⟨.inr (.inr ⟦⟨.inl q₀, hloop _⟩⟧)⟩ <|
      ⟨by rintro (c | c | c) (d | d | d) <;> first | exact isEmptyElim c | exact isEmptyElim d |
        exact congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim c d)⟩
  refine ⟨e.trans
    { vertex := Equiv.equivOfIsEmpty _ _
      edge := Equiv.equivOfIsEmpty _ _
      circle := Equiv.ofUnique _ _
      map_ends := fun x ↦ isEmptyElim x.1
      edgeLabel_edge := fun e ↦ isEmptyElim e
      circleLabel_circle := ?_ }⟩
  rintro (c | c | c)
  · exact isEmptyElim c
  · exact isEmptyElim c
  · induction c using Quotient.ind with
    | _ u =>
      have h := glueTailLabel_cup_cap a b u.val
      rw [← middleCircleLabel_mk] at h
      exact h.symm

end CupCap

end WebWithBoundary

end TauCeti
