/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.WebExpr.Basic
public import Mathlib.Algebra.Order.Monoid.Multiset
public import Mathlib.Data.PNat.Basic

/-!
# Erasing the zero-labelled edges of web expressions

In the diagrammatic calculus of `gl(N)` webs an edge labelled `0` is deleted. This file
implements that convention on raw expressions with natural labels.

* `WebBoundary.eraseZero` deletes the `0`-labelled strands of a signed word.
* `WebExpr.labels` is the multiset of labels of the generator occurrences of an expression.
  Every edge of the described web is a segment of a strand of some generator occurrence, so a
  label lies in `labels` exactly when some edge carries it.
* `WebExpr.eraseZero` deletes the `0`-labelled edges of an expression: a cup or cap labelled `0`
  becomes the empty web, and a trivalent vertex with a leg labelled `0` becomes a straight strand.
  It acts componentwise on stacking and side-by-side placement, commutes with reflection
  (`WebExpr.eraseZero_flip`), leaves expressions without `0`-labelled edges unchanged
  (`WebExpr.eraseZero_heq_self`), and is therefore idempotent (`WebExpr.eraseZero_eraseZero`).
* `WebExpr.toPNat` reads an expression without `0`-labelled edges as an expression with labels
  in `ℕ+`. It is a two-sided inverse of relabelling along `PNat.coeAddHom`, up to the equalities
  of boundary words (`WebExpr.map_toPNat_heq` and `WebExpr.toPNat_map_heq`), and that relabelling
  is injective (`WebExpr.map_coe_injective`). So an expression without `0`-labelled edges is the
  image of a unique expression with positive labels; in particular every erasure is one.

The convention that `0`-labelled edges are erased, and that a vertex with a `0`-labelled leg
is a straight strand, is that of S. Cautis, J. Kamnitzer and S. Morrison, *Webs and quantum
skew Howe duality*, Math. Ann. 360 (2014), §2.1.
-/

public section

namespace TauCeti

namespace WebBoundary

/-- The word obtained by deleting the strands labelled `0`. -/
def eraseZero (s : WebBoundary ℕ) : WebBoundary ℕ := s.filter fun x ↦ x.1 ≠ 0

@[simp] theorem eraseZero_nil : eraseZero [] = [] := (rfl)

theorem eraseZero_cons (a : ℕ) (b : Bool) (s : WebBoundary ℕ) :
    eraseZero ((a, b) :: s) = if a = 0 then eraseZero s else (a, b) :: eraseZero s := by
  by_cases ha : a = 0 <;> simp [eraseZero, ha]

@[simp] theorem eraseZero_cons_zero (b : Bool) (s : WebBoundary ℕ) :
    eraseZero ((0, b) :: s) = eraseZero s := by
  simp [eraseZero_cons]

@[simp] theorem eraseZero_cons_of_ne_zero {a : ℕ} (ha : a ≠ 0) (b : Bool) (s : WebBoundary ℕ) :
    eraseZero ((a, b) :: s) = (a, b) :: eraseZero s := by
  simp [eraseZero_cons, ha]

@[simp] theorem eraseZero_append (s s' : WebBoundary ℕ) :
    eraseZero (s ++ s') = eraseZero s ++ eraseZero s' := by
  simp [eraseZero, List.filter_append]

@[simp] theorem mem_eraseZero {x : ℕ × Bool} {s : WebBoundary ℕ} :
    x ∈ eraseZero s ↔ x ∈ s ∧ x.1 ≠ 0 := by
  simp [eraseZero]

/-- A word is its own erasure exactly when it has no strand labelled `0`. -/
theorem eraseZero_eq_self_iff {s : WebBoundary ℕ} : eraseZero s = s ↔ ∀ x ∈ s, x.1 ≠ 0 := by
  simp [eraseZero, List.filter_eq_self]

/-- Erasing the `0`-labelled strands of a word is idempotent. -/
@[simp] theorem eraseZero_eraseZero (s : WebBoundary ℕ) :
    eraseZero (eraseZero s) = eraseZero s :=
  eraseZero_eq_self_iff.2 fun _ hx ↦ (mem_eraseZero.1 hx).2

/-- A word without `0`-labelled strands is recovered from its labels read in `ℕ+`. -/
theorem map_coe_map_toPNat' {s : WebBoundary ℕ} (hs : ∀ x ∈ s, x.1 ≠ 0) :
    (s.map (Prod.map Nat.toPNat' id)).map (Prod.map PNat.coeAddHom id) = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.mem_cons, forall_eq_or_imp] at hs
    simp [ih hs.2, Nat.toPNat'_coe, Nat.pos_of_ne_zero hs.1]

/-- Reading a word with positive labels in `ℕ` and back in `ℕ+` recovers it. -/
theorem map_toPNat'_map_coe (s : WebBoundary ℕ+) :
    (s.map (Prod.map PNat.coeAddHom id)).map (Prod.map Nat.toPNat' id) = s := by
  induction s with
  | nil => rfl
  | cons x s ih => obtain ⟨a, b⟩ := x; simp [ih]

end WebBoundary

namespace WebExpr

universe u

variable {Λ : Type u} [Add Λ] {s t r : WebBoundary Λ}

/-- The labels of the generator occurrences of an expression, with multiplicity: the labels of
the identity strands, the label of each cup and cap, and the three labels of each trivalent
vertex. Every edge of the described web is a segment of a strand of some generator occurrence,
so a label lies in `labels` exactly when some edge of the web carries it. -/
def labels : {s t : WebBoundary Λ} → WebExpr Λ s t → Multiset Λ
  | _, _, .id s => (s.map Prod.fst : Multiset Λ)
  | _, _, .cup a _ | _, _, .cap a _ => {a}
  | _, _, .merge (a := a) (b := b) (c := c) _ | _, _, .split (a := a) (b := b) (c := c) _ =>
    {a, b, c}
  | _, _, .comp f g | _, _, .tensor f g => f.labels + g.labels

@[simp] theorem labels_id (s : WebBoundary Λ) :
    (id s).labels = (s.map Prod.fst : Multiset Λ) := (rfl)

@[simp] theorem labels_cup (a : Λ) (b : Bool) : (cup a b).labels = {a} := (rfl)

@[simp] theorem labels_cap (a : Λ) (b : Bool) : (cap a b).labels = {a} := (rfl)

@[simp] theorem labels_merge {a b c : Λ} (h : a + b = c) : (merge h).labels = {a, b, c} := (rfl)

@[simp] theorem labels_split {a b c : Λ} (h : a + b = c) : (split h).labels = {a, b, c} := (rfl)

@[simp] theorem labels_comp (f : WebExpr Λ s t) (g : WebExpr Λ t r) :
    (comp f g).labels = f.labels + g.labels := (rfl)

@[simp] theorem labels_tensor {s' t'} (f : WebExpr Λ s t) (g : WebExpr Λ s' t') :
    (tensor f g).labels = f.labels + g.labels := (rfl)

@[simp] theorem labels_cast {s' t' : WebBoundary Λ} (hs : s = s') (ht : t = t')
    (f : WebExpr Λ s t) : (f.cast hs ht).labels = f.labels := by
  subst hs ht
  simp

/-- Reflection keeps the labels of every generator occurrence. -/
@[simp] theorem labels_flip (f : WebExpr Λ s t) : f.flip.labels = f.labels := by
  induction f <;> simp_all [add_comm]

/-- Changing labels along an addition-preserving map changes the labels of every generator
occurrence accordingly. -/
@[simp] theorem labels_map {Λ' : Type*} [Add Λ'] (φ : Λ →ₙ+ Λ') (f : WebExpr Λ s t) :
    (f.map φ).labels = f.labels.map φ := by
  induction f <;> simp_all [Function.comp_def]

/-- Every label of the source word is the label of an edge. -/
theorem fst_mem_labels_of_mem_source (f : WebExpr Λ s t) {x : Λ × Bool} (hx : x ∈ s) :
    x.1 ∈ f.labels := by
  induction f with
  | id s => exact Multiset.mem_coe.2 (List.mem_map_of_mem hx)
  | cup a b => simp at hx
  | cap a b | merge h =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> simp
  | split h => simp only [List.mem_singleton] at hx; subst hx; simp
  | comp f g ihf _ => exact Multiset.mem_add.2 (.inl (ihf hx))
  | tensor f g ihf ihg =>
    rcases List.mem_append.1 hx with hx | hx
    · exact Multiset.mem_add.2 (.inl (ihf hx))
    · exact Multiset.mem_add.2 (.inr (ihg hx))

/-- Every label of the target word is the label of an edge. -/
theorem fst_mem_labels_of_mem_target (f : WebExpr Λ s t) {x : Λ × Bool} (hx : x ∈ t) :
    x.1 ∈ f.labels := by
  simpa using f.flip.fst_mem_labels_of_mem_source hx

/-! ### Erasure of `0`-labelled edges -/

/-- Erase the `0`-labelled edges of an expression with natural labels. A cup or cap labelled `0`
becomes the empty web, and a trivalent vertex with a small label `0` becomes the straight strand
of its large label. Stacking and side-by-side placement are erased componentwise. -/
def eraseZero : {s t : WebBoundary ℕ} → WebExpr ℕ s t →
    WebExpr ℕ s.eraseZero t.eraseZero
  | _, _, .id s => .id _
  | _, _, .cup a b =>
    if ha : a = 0 then (id []).cast (by simp) (by simp [ha])
    else (cup a b).cast (by simp) (by simp [ha])
  | _, _, .cap a b =>
    if ha : a = 0 then (id []).cast (by simp [ha]) (by simp)
    else (cap a b).cast (by simp [ha]) (by simp)
  | _, _, .merge (a := a) (b := b) (c := c) h =>
    if ha : a = 0 then (id (WebBoundary.eraseZero [(c, true)])).cast (by subst ha h; simp) rfl
    else if hb : b = 0 then
      (id (WebBoundary.eraseZero [(c, true)])).cast (by subst hb h; simp [ha]) rfl
    else (merge h).cast (by simp [ha, hb]) (by simp [← h, ha])
  | _, _, .split (a := a) (b := b) (c := c) h =>
    if ha : a = 0 then (id (WebBoundary.eraseZero [(c, true)])).cast rfl (by subst ha h; simp)
    else if hb : b = 0 then
      (id (WebBoundary.eraseZero [(c, true)])).cast rfl (by subst hb h; simp [ha])
    else (split h).cast (by simp [← h, ha]) (by simp [ha, hb])
  | _, _, .comp f g => f.eraseZero.comp g.eraseZero
  | _, _, .tensor f g =>
    (f.eraseZero.tensor g.eraseZero).cast (WebBoundary.eraseZero_append _ _).symm
      (WebBoundary.eraseZero_append _ _).symm

@[simp] theorem eraseZero_id (s : WebBoundary ℕ) : (id s).eraseZero = id s.eraseZero := (rfl)

@[simp] theorem eraseZero_comp {s t r : WebBoundary ℕ} (f : WebExpr ℕ s t)
    (g : WebExpr ℕ t r) : (comp f g).eraseZero = f.eraseZero.comp g.eraseZero := (rfl)

@[simp] theorem eraseZero_tensor {s t s' t' : WebBoundary ℕ} (f : WebExpr ℕ s t)
    (g : WebExpr ℕ s' t') :
    (tensor f g).eraseZero = (f.eraseZero.tensor g.eraseZero).cast
      (WebBoundary.eraseZero_append _ _).symm (WebBoundary.eraseZero_append _ _).symm := (rfl)

/-- A `0`-labelled cup is erased to the empty web. -/
theorem eraseZero_cup_zero (b : Bool) :
    (cup 0 b).eraseZero = (id []).cast (by simp) (by simp) := by simp [eraseZero]

/-- A cup with a nonzero label is unchanged by erasure. -/
theorem eraseZero_cup_of_ne_zero {a : ℕ} (ha : a ≠ 0) (b : Bool) :
    (cup a b).eraseZero = (cup a b).cast (by simp) (by simp [ha]) := by simp [eraseZero, ha]

/-- A `0`-labelled cap is erased to the empty web. -/
theorem eraseZero_cap_zero (b : Bool) :
    (cap 0 b).eraseZero = (id []).cast (by simp) (by simp) := by simp [eraseZero]

/-- A cap with a nonzero label is unchanged by erasure. -/
theorem eraseZero_cap_of_ne_zero {a : ℕ} (ha : a ≠ 0) (b : Bool) :
    (cap a b).eraseZero = (cap a b).cast (by simp [ha]) (by simp) := by simp [eraseZero, ha]

/-- A merge with a `0`-labelled leg is erased to the strand of its large label. -/
theorem eraseZero_merge_of_eq_zero_or_eq_zero {a b c : ℕ} (h : a + b = c)
    (hab : a = 0 ∨ b = 0) :
    (merge h).eraseZero = (id (WebBoundary.eraseZero [(c, true)])).cast
      (by rcases hab with rfl | rfl <;> subst h <;> simp [WebBoundary.eraseZero_cons]) rfl := by
  by_cases ha : a = 0
  · simp only [eraseZero, ha, ↓reduceDIte]
  · simp only [eraseZero, ha, ↓reduceDIte, hab.resolve_left ha]

/-- A merge with nonzero small labels is unchanged by erasure. -/
theorem eraseZero_merge_of_ne_zero {a b c : ℕ} (h : a + b = c) (ha : a ≠ 0) (hb : b ≠ 0) :
    (merge h).eraseZero = (merge h).cast (by simp [ha, hb]) (by simp [← h, ha]) := by
  simp only [eraseZero, ha, hb, ↓reduceDIte]

/-- A split with a `0`-labelled leg is erased to the strand of its large label. -/
theorem eraseZero_split_of_eq_zero_or_eq_zero {a b c : ℕ} (h : a + b = c)
    (hab : a = 0 ∨ b = 0) :
    (split h).eraseZero = (id (WebBoundary.eraseZero [(c, true)])).cast rfl
      (by rcases hab with rfl | rfl <;> subst h <;> simp [WebBoundary.eraseZero_cons]) := by
  by_cases ha : a = 0
  · simp only [eraseZero, ha, ↓reduceDIte]
  · simp only [eraseZero, ha, ↓reduceDIte, hab.resolve_left ha]

/-- A split with nonzero small labels is unchanged by erasure. -/
theorem eraseZero_split_of_ne_zero {a b c : ℕ} (h : a + b = c) (ha : a ≠ 0) (hb : b ≠ 0) :
    (split h).eraseZero = (split h).cast (by simp [← h, ha]) (by simp [ha, hb]) := by
  simp only [eraseZero, ha, hb, ↓reduceDIte]

@[simp] theorem eraseZero_cast {s t s' t' : WebBoundary ℕ} (hs : s = s') (ht : t = t')
    (f : WebExpr ℕ s t) :
    (f.cast hs ht).eraseZero = f.eraseZero.cast (congrArg _ hs) (congrArg _ ht) := by
  subst hs ht
  simp

/-- Erasure of `0`-labelled edges commutes with reflection. -/
theorem eraseZero_flip {s t : WebBoundary ℕ} (f : WebExpr ℕ s t) :
    f.flip.eraseZero = f.eraseZero.flip := by
  induction f with
  | id s => simp
  | cup a b => by_cases ha : a = 0 <;> simp [eraseZero, ha]
  | cap a b => by_cases ha : a = 0 <;> simp [eraseZero, ha]
  | merge h => simp only [flip_merge, eraseZero]; split_ifs <;> simp
  | split h => simp only [flip_split, eraseZero]; split_ifs <;> simp
  | comp f g ihf ihg => simp [ihf, ihg]
  | tensor f g ihf ihg => simp [ihf, ihg]

/-- Erasure removes every label `0`. -/
theorem zero_notMem_labels_eraseZero {s t : WebBoundary ℕ} (f : WebExpr ℕ s t) :
    0 ∉ f.eraseZero.labels := by
  induction f with
  | id s => simp [WebBoundary.eraseZero, List.mem_filter]
  | cup a b => by_cases ha : a = 0 <;> simp [eraseZero, ha, eq_comm]
  | cap a b => by_cases ha : a = 0 <;> simp [eraseZero, ha, eq_comm]
  | merge h | split h =>
    simp only [eraseZero]
    split_ifs
    all_goals simp [WebBoundary.eraseZero_cons, eq_comm, *]
    omega
  | comp f g ihf ihg => simp [ihf, ihg]
  | tensor f g ihf ihg => simp [ihf, ihg]

/-- Erasure only deletes edges: the labels of the erasure occur among the original labels. -/
theorem labels_eraseZero_le {s t : WebBoundary ℕ} (f : WebExpr ℕ s t) :
    f.eraseZero.labels ≤ f.labels := by
  induction f with
  | id s =>
    simpa [WebBoundary.eraseZero, List.map_filter] using
      ((List.filter_sublist (p := fun x : ℕ × Bool ↦ decide (x.1 ≠ 0)) (l := s)).map
        Prod.fst).subperm
  | cup a b => by_cases ha : a = 0 <;> simp [eraseZero, ha]
  | cap a b => by_cases ha : a = 0 <;> simp [eraseZero, ha]
  | @merge a b c h | @split a b c h =>
    simp only [eraseZero]
    by_cases hc : c = 0 <;> split_ifs <;>
      simp [WebBoundary.eraseZero_cons, hc, Multiset.singleton_le]
  | comp f g ihf ihg => exact add_le_add ihf ihg
  | tensor f g ihf ihg => simpa using add_le_add ihf ihg

private theorem fst_ne_zero_of_mem_source {s t : WebBoundary ℕ} {f : WebExpr ℕ s t}
    (hf : 0 ∉ f.labels) : ∀ x ∈ s, x.1 ≠ 0 :=
  fun _ hx h ↦ hf (h ▸ f.fst_mem_labels_of_mem_source hx)

private theorem fst_ne_zero_of_mem_target {s t : WebBoundary ℕ} {f : WebExpr ℕ s t}
    (hf : 0 ∉ f.labels) : ∀ x ∈ t, x.1 ≠ 0 :=
  fun _ hx h ↦ hf (h ▸ f.fst_mem_labels_of_mem_target hx)

private theorem eraseZero_source_eq_self {s t : WebBoundary ℕ} {f : WebExpr ℕ s t}
    (hf : 0 ∉ f.labels) : s.eraseZero = s :=
  WebBoundary.eraseZero_eq_self_iff.2 (fst_ne_zero_of_mem_source hf)

private theorem eraseZero_target_eq_self {s t : WebBoundary ℕ} {f : WebExpr ℕ s t}
    (hf : 0 ∉ f.labels) : t.eraseZero = t :=
  WebBoundary.eraseZero_eq_self_iff.2 (fst_ne_zero_of_mem_target hf)

/-- An expression without `0`-labelled edges is its own erasure. -/
theorem eraseZero_heq_self {s t : WebBoundary ℕ} {f : WebExpr ℕ s t} (hf : 0 ∉ f.labels) :
    HEq f.eraseZero f := by
  induction f with
  | id s => rw [eraseZero_id, eraseZero_source_eq_self hf]
  | cup a b =>
    rw [eraseZero_cup_of_ne_zero (by simpa [eq_comm] using hf)]
    exact cast_heq_iff _ _ _ _ |>.2 HEq.rfl
  | cap a b =>
    rw [eraseZero_cap_of_ne_zero (by simpa [eq_comm] using hf)]
    exact cast_heq_iff _ _ _ _ |>.2 HEq.rfl
  | merge h =>
    simp only [labels_merge, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton, not_or] at hf
    rw [eraseZero_merge_of_ne_zero h (Ne.symm hf.1) (Ne.symm hf.2.1)]
    exact cast_heq_iff _ _ _ _ |>.2 HEq.rfl
  | split h =>
    simp only [labels_split, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton, not_or] at hf
    rw [eraseZero_split_of_ne_zero h (Ne.symm hf.1) (Ne.symm hf.2.1)]
    exact cast_heq_iff _ _ _ _ |>.2 HEq.rfl
  | comp f g ihf ihg =>
    have hf' := hf
    simp only [labels_comp, Multiset.mem_add, not_or] at hf'
    rw [eraseZero_comp]
    congr! 1
    · exact eraseZero_source_eq_self hf'.1
    · exact eraseZero_target_eq_self hf'.1
    · exact eraseZero_target_eq_self hf'.2
    · exact ihf hf'.1
    · exact ihg hf'.2
  | tensor f g ihf ihg =>
    have hf' := hf
    simp only [labels_tensor, Multiset.mem_add, not_or] at hf'
    rw [eraseZero_tensor, cast_heq_iff]
    congr! 1
    · exact eraseZero_source_eq_self hf'.1
    · exact eraseZero_target_eq_self hf'.1
    · exact eraseZero_source_eq_self hf'.2
    · exact eraseZero_target_eq_self hf'.2
    · exact ihf hf'.1
    · exact ihg hf'.2

/-- Erasure of `0`-labelled edges is idempotent. -/
@[simp] theorem eraseZero_eraseZero {s t : WebBoundary ℕ} (f : WebExpr ℕ s t) :
    f.eraseZero.eraseZero = f.eraseZero.cast (WebBoundary.eraseZero_eraseZero s).symm
      (WebBoundary.eraseZero_eraseZero t).symm :=
  eq_of_heq <| (eraseZero_heq_self f.zero_notMem_labels_eraseZero).trans
    ((cast_heq_iff _ _ _ _).2 HEq.rfl).symm

/-! ### Positive labels -/

private theorem toPNat'_add_toPNat' {a b c : ℕ} (h : a + b = c)
    (hf : 0 ∉ ({a, b, c} : Multiset ℕ)) : a.toPNat' + b.toPNat' = c.toPNat' := by
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or] at hf
  apply PNat.coe_inj.1
  simp only [PNat.add_coe, Nat.toPNat'_coe]
  split_ifs <;> omega

/-- Read the labels of an expression without `0`-labelled edges in `ℕ+`. A label `0` of a
boundary word would be read as `1`; this does not occur, since every boundary label is the label
of an edge. -/
def toPNat : {s t : WebBoundary ℕ} → (f : WebExpr ℕ s t) → 0 ∉ f.labels →
    WebExpr ℕ+ (s.map (Prod.map Nat.toPNat' _root_.id)) (t.map (Prod.map Nat.toPNat' _root_.id))
  | _, _, .id _, _ => id _
  | _, _, .cup a b, _ => cup a.toPNat' b
  | _, _, .cap a b, _ => cap a.toPNat' b
  | _, _, .merge h, hf => merge (toPNat'_add_toPNat' h hf)
  | _, _, .split h, hf => split (toPNat'_add_toPNat' h hf)
  | _, _, .comp f g, hf =>
    (f.toPNat fun h ↦ hf (Multiset.mem_add.2 (.inl h))).comp
      (g.toPNat fun h ↦ hf (Multiset.mem_add.2 (.inr h)))
  | _, _, .tensor f g, hf =>
    ((f.toPNat fun h ↦ hf (Multiset.mem_add.2 (.inl h))).tensor
      (g.toPNat fun h ↦ hf (Multiset.mem_add.2 (.inr h)))).cast
      List.map_append.symm List.map_append.symm

@[simp] theorem toPNat_id (s : WebBoundary ℕ) (hf : 0 ∉ (id s).labels) :
    (id s).toPNat hf = id (s.map (Prod.map Nat.toPNat' _root_.id)) := (rfl)

@[simp] theorem toPNat_cup (a : ℕ) (b : Bool) (hf : 0 ∉ (cup a b).labels) :
    (cup a b).toPNat hf = cup a.toPNat' b := (rfl)

@[simp] theorem toPNat_cap (a : ℕ) (b : Bool) (hf : 0 ∉ (cap a b).labels) :
    (cap a b).toPNat hf = cap a.toPNat' b := (rfl)

theorem toPNat_merge {a b c : ℕ} (h : a + b = c) (hf : 0 ∉ (merge h).labels)
    (h' : a.toPNat' + b.toPNat' = c.toPNat') : (merge h).toPNat hf = merge h' := (rfl)

theorem toPNat_split {a b c : ℕ} (h : a + b = c) (hf : 0 ∉ (split h).labels)
    (h' : a.toPNat' + b.toPNat' = c.toPNat') : (split h).toPNat hf = split h' := (rfl)

theorem toPNat_comp {s t r : WebBoundary ℕ} (f : WebExpr ℕ s t) (g : WebExpr ℕ t r)
    (hfg : 0 ∉ (comp f g).labels) (hf : 0 ∉ f.labels) (hg : 0 ∉ g.labels) :
    (comp f g).toPNat hfg = (f.toPNat hf).comp (g.toPNat hg) := (rfl)

theorem toPNat_tensor {s t s' t' : WebBoundary ℕ} (f : WebExpr ℕ s t)
    (g : WebExpr ℕ s' t') (hfg : 0 ∉ (tensor f g).labels) (hf : 0 ∉ f.labels)
    (hg : 0 ∉ g.labels) :
    (tensor f g).toPNat hfg = ((f.toPNat hf).tensor (g.toPNat hg)).cast
      List.map_append.symm List.map_append.symm := (rfl)

/-- Reading labels in `ℕ+` commutes with transport along equalities of boundary words. -/
theorem toPNat_cast_heq {s t s' t' : WebBoundary ℕ} (hs : s = s') (ht : t = t')
    (f : WebExpr ℕ s t) (hf : 0 ∉ (f.cast hs ht).labels) :
    HEq ((f.cast hs ht).toPNat hf) (f.toPNat (by simpa using hf)) := by
  subst hs ht
  simp

/-- Relabelling along `PNat.coeAddHom` undoes `WebExpr.toPNat`, up to the equalities of
boundary words. -/
theorem map_toPNat_heq {s t : WebBoundary ℕ} (f : WebExpr ℕ s t) (hf : 0 ∉ f.labels) :
    HEq ((f.toPNat hf).map PNat.coeAddHom) f := by
  induction f with
  | id s => rw [toPNat_id, map_id, WebBoundary.map_coe_map_toPNat' (fst_ne_zero_of_mem_source hf)]
  | cup a b =>
    have ha : 0 < a := Nat.pos_of_ne_zero (by simpa [eq_comm] using hf)
    rw [toPNat_cup, map_cup]
    congr! 1
    simp [Nat.toPNat'_coe, ha]
  | cap a b =>
    have ha : 0 < a := Nat.pos_of_ne_zero (by simpa [eq_comm] using hf)
    rw [toPNat_cap, map_cap]
    congr! 1
    simp [Nat.toPNat'_coe, ha]
  | @merge a b c h | @split a b c h =>
    have hf' := hf
    simp only [labels_merge, labels_split, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton, not_or] at hf'
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    first
      | rw [toPNat_merge h hf (toPNat'_add_toPNat' h hf), map_merge]
      | rw [toPNat_split h hf (toPNat'_add_toPNat' h hf), map_split]
    congr! 1 <;> simp [Nat.toPNat'_coe, ha, hb, hc]
  | comp f g ihf ihg =>
    have hf' := hf
    simp only [labels_comp, Multiset.mem_add, not_or] at hf'
    rw [toPNat_comp _ _ _ hf'.1 hf'.2, map_comp]
    congr! 1
    · exact WebBoundary.map_coe_map_toPNat' (fst_ne_zero_of_mem_source hf)
    · exact WebBoundary.map_coe_map_toPNat' (fst_ne_zero_of_mem_target hf'.1)
    · exact WebBoundary.map_coe_map_toPNat' (fst_ne_zero_of_mem_target hf)
    · exact ihf hf'.1
    · exact ihg hf'.2
  | tensor f g ihf ihg =>
    have hf' := hf
    simp only [labels_tensor, Multiset.mem_add, not_or] at hf'
    rw [toPNat_tensor _ _ _ hf'.1 hf'.2, map_cast, cast_heq_iff, map_tensor, cast_heq_iff]
    congr! 1
    · exact WebBoundary.map_coe_map_toPNat' (fst_ne_zero_of_mem_source hf'.1)
    · exact WebBoundary.map_coe_map_toPNat' (fst_ne_zero_of_mem_target hf'.1)
    · exact WebBoundary.map_coe_map_toPNat' (fst_ne_zero_of_mem_source hf'.2)
    · exact WebBoundary.map_coe_map_toPNat' (fst_ne_zero_of_mem_target hf'.2)
    · exact ihf hf'.1
    · exact ihg hf'.2

/-- Relabelling along `PNat.coeAddHom` creates no `0`-labelled edge. -/
theorem zero_notMem_labels_map_coe {s t : WebBoundary ℕ+} (g : WebExpr ℕ+ s t) :
    0 ∉ (g.map PNat.coeAddHom).labels := by
  simp

/-- `WebExpr.toPNat` undoes relabelling along `PNat.coeAddHom`, up to the equalities of boundary
words. -/
theorem toPNat_map_heq {s t : WebBoundary ℕ+} (g : WebExpr ℕ+ s t)
    (hg : 0 ∉ (g.map PNat.coeAddHom).labels) :
    HEq ((g.map PNat.coeAddHom).toPNat hg) g := by
  induction g with
  | id s =>
    simp only [map_id] at hg ⊢
    rw [toPNat_id, WebBoundary.map_toPNat'_map_coe]
  | cup a b => simp only [map_cup, toPNat_cup] at hg ⊢; congr! 1; simp
  | cap a b => simp only [map_cap, toPNat_cap] at hg ⊢; congr! 1; simp
  | merge h =>
    simp only [map_merge] at hg ⊢
    rw [toPNat_merge _ _ (toPNat'_add_toPNat' (by simp [← h]) hg)]
    congr! 1 <;> simp
  | split h =>
    simp only [map_split] at hg ⊢
    rw [toPNat_split _ _ (toPNat'_add_toPNat' (by simp [← h]) hg)]
    congr! 1 <;> simp
  | comp f g ihf ihg =>
    simp only [map_comp] at hg ⊢
    rw [toPNat_comp _ _ _ (zero_notMem_labels_map_coe f) (zero_notMem_labels_map_coe g)]
    congr! 1
    · exact WebBoundary.map_toPNat'_map_coe _
    · exact WebBoundary.map_toPNat'_map_coe _
    · exact WebBoundary.map_toPNat'_map_coe _
    · exact ihf _
    · exact ihg _
  | tensor f g ihf ihg =>
    simp only [map_tensor] at hg ⊢
    refine (toPNat_cast_heq _ _ _ hg).trans ?_
    rw [toPNat_tensor _ _ _ (zero_notMem_labels_map_coe f) (zero_notMem_labels_map_coe g),
      cast_heq_iff]
    congr! 1
    · exact WebBoundary.map_toPNat'_map_coe _
    · exact WebBoundary.map_toPNat'_map_coe _
    · exact WebBoundary.map_toPNat'_map_coe _
    · exact WebBoundary.map_toPNat'_map_coe _
    · exact ihf _
    · exact ihg _

/-- Relabelling along `PNat.coeAddHom` is injective: an expression with natural labels is the
image of at most one expression with positive labels. -/
theorem map_coe_injective {s t : WebBoundary ℕ+} :
    Function.Injective (map PNat.coeAddHom : WebExpr ℕ+ s t → _) := by
  intro g₁ g₂ h
  have h₁ := toPNat_map_heq g₁ (zero_notMem_labels_map_coe g₁)
  have h₂ := toPNat_map_heq g₂ (zero_notMem_labels_map_coe g₂)
  have : (g₁.map PNat.coeAddHom).toPNat (zero_notMem_labels_map_coe g₁) =
      (g₂.map PNat.coeAddHom).toPNat (zero_notMem_labels_map_coe g₂) := by
    simp only [h]
  exact eq_of_heq (h₁.symm.trans ((heq_of_eq this).trans h₂))

end WebExpr

end TauCeti
