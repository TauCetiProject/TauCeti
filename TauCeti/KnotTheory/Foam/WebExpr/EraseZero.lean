/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.WebExpr.Basic
public import Mathlib.Data.PNat.Basic

/-!
# Zero-label erasure of web expressions

In webs with natural labels an edge labelled `0` is deleted. On raw expressions this is the
following rewriting: a `0`-labelled cup or cap becomes the empty web, a vertex with a
`0`-labelled small leg becomes a straight strand carrying the other two labels (which are
equal), and `0`-labelled identity strands are dropped. Stacking and side-by-side placement are
erased factorwise.

Every surviving label is positive, so the erasure is naturally valued in expressions with
labels in `ℕ+`. We construct it as `WebExpr.toPNat`, on words as `WebBoundary.toPNat`, and
recover the erasure `WebExpr.eraseZero` with natural labels by transport along
`PNat.coeAddHom`. The main results are:

* `WebExpr.toPNat_map_coeAddHom`: erasure is a left inverse of the transport from `ℕ+` to `ℕ`;
  in particular that transport is injective (`WebExpr.map_coeAddHom_injective`).
* `WebExpr.range_map_coeAddHom`: an expression with natural labels between words coming from
  `ℕ+` comes from `ℕ+` exactly when it has no `0`-labelled edge. Together with injectivity, such
  an expression is the transport of a unique expression with positive labels. The same holds for
  words (`WebBoundary.range_map_coeAddHom`), with no restriction.
* `WebExpr.eraseZero_comp`, `WebExpr.eraseZero_tensor`, `WebExpr.eraseZero_flip`: erasure
  commutes with stacking, side-by-side placement and reflection.
* `WebExpr.eraseZero_eraseZero`: erasure is idempotent, and it fixes expressions without
  `0`-labelled edges (`WebExpr.eraseZero_eq_cast`).

The convention that `0`-labelled edges are deleted is that of S. Cautis, J. Kamnitzer and
S. Morrison, *Webs and quantum skew Howe duality*, Math. Ann. 360 (2014), §2.1.
-/

public section

namespace TauCeti

namespace WebBoundary

/-- Delete the `0`-labelled strands of a word with natural labels. -/
def eraseZero (s : WebBoundary ℕ) : WebBoundary ℕ := s.filter fun x ↦ x.1 ≠ 0

/-- Delete the `0`-labelled strands of a word and regard the remaining labels as positive. -/
def toPNat (s : WebBoundary ℕ) : WebBoundary ℕ+ :=
  s.filterMap fun x ↦ if h : x.1 = 0 then none else some (⟨x.1, Nat.pos_of_ne_zero h⟩, x.2)

@[simp] theorem eraseZero_nil : eraseZero [] = [] := (rfl)

@[simp] theorem eraseZero_cons_zero (b : Bool) (s : WebBoundary ℕ) :
    eraseZero ((0, b) :: s) = eraseZero s := by
  simp [eraseZero]

@[simp] theorem eraseZero_cons_of_ne_zero {a : ℕ} (ha : a ≠ 0) (b : Bool)
    (s : WebBoundary ℕ) :
    eraseZero ((a, b) :: s) = (a, b) :: eraseZero s := by
  simp [eraseZero, ha]

@[simp] theorem eraseZero_append (s s' : WebBoundary ℕ) :
    eraseZero (s ++ s') = eraseZero s ++ eraseZero s' := by
  simp [eraseZero]

@[simp] theorem eraseZero_reverse (s : WebBoundary ℕ) :
    eraseZero s.reverse = (eraseZero s).reverse := by
  simp [eraseZero]

/-- A `0`-labelled strand in second position is deleted. -/
@[simp] theorem eraseZero_cons_cons_zero (x : ℕ × Bool) (b : Bool) (s : WebBoundary ℕ) :
    eraseZero (x :: (0, b) :: s) = eraseZero (x :: s) := by
  rw [← List.singleton_append, eraseZero_append, eraseZero_cons_zero, ← eraseZero_append,
    List.singleton_append]

/-- A word is unchanged by erasure exactly when it has no `0`-labelled strand. -/
theorem eraseZero_eq_self {s : WebBoundary ℕ} : eraseZero s = s ↔ ∀ x ∈ s, x.1 ≠ 0 := by
  simp [eraseZero]

@[simp] theorem mem_eraseZero {s : WebBoundary ℕ} {x : ℕ × Bool} :
    x ∈ eraseZero s ↔ x ∈ s ∧ x.1 ≠ 0 := by
  simp [eraseZero]

@[simp] theorem eraseZero_eraseZero (s : WebBoundary ℕ) : eraseZero (eraseZero s) = eraseZero s :=
  eraseZero_eq_self.2 fun _ hx ↦ (mem_eraseZero.1 hx).2

@[simp] theorem toPNat_nil : toPNat [] = [] := (rfl)

@[simp] theorem toPNat_cons_zero (b : Bool) (s : WebBoundary ℕ) :
    toPNat ((0, b) :: s) = toPNat s := by
  simp [toPNat]

theorem toPNat_cons_of_ne_zero {a : ℕ} (ha : a ≠ 0) (b : Bool) (s : WebBoundary ℕ) :
    toPNat ((a, b) :: s) = (⟨a, Nat.pos_of_ne_zero ha⟩, b) :: toPNat s := by
  simp [toPNat, ha]

@[simp] theorem toPNat_cons_coe (a : ℕ+) (b : Bool) (s : WebBoundary ℕ) :
    toPNat (((a : ℕ), b) :: s) = (a, b) :: toPNat s := by
  rw [toPNat_cons_of_ne_zero a.ne_zero]
  -- The erased label is `⟨(a : ℕ), _⟩`, which is `a` by structure eta. `Subtype.coe_eta` does
  -- not rewrite here, because `ℕ+` is not reducibly a subtype.
  rfl

@[simp] theorem toPNat_append (s s' : WebBoundary ℕ) :
    toPNat (s ++ s') = toPNat s ++ toPNat s' := by
  simp [toPNat]

@[simp] theorem toPNat_reverse (s : WebBoundary ℕ) :
    toPNat s.reverse = (toPNat s).reverse := by
  simp [toPNat]

/-- A `0`-labelled strand in second position is deleted. -/
@[simp] theorem toPNat_cons_cons_zero (x : ℕ × Bool) (b : Bool) (s : WebBoundary ℕ) :
    toPNat (x :: (0, b) :: s) = toPNat (x :: s) := by
  rw [← List.singleton_append, toPNat_append, toPNat_cons_zero, ← toPNat_append,
    List.singleton_append]

@[simp] theorem mem_toPNat {s : WebBoundary ℕ} {x : ℕ+ × Bool} :
    x ∈ toPNat s ↔ ((x.1 : ℕ), x.2) ∈ s := by
  obtain ⟨a, b⟩ := x
  simp only [toPNat, List.mem_filterMap]
  constructor
  · rintro ⟨⟨n, c⟩, hy, h⟩
    by_cases hn : n = 0
    · simp [hn] at h
    · simp only [hn, ↓reduceDIte, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hy
  · intro h
    -- The label `⟨(a : ℕ), _⟩` produced by the filter is `a` by structure eta.
    exact ⟨_, h, by simp [a.ne_zero]; rfl⟩

/-- Zero-label erasure keeps every strand labelled above `N`: the erased word has such a strand
exactly when the original word does. -/
theorem exists_mem_toPNat_lt {s : WebBoundary ℕ} {N : ℕ} :
    (∃ y ∈ toPNat s, N < (y.1 : ℕ)) ↔ ∃ x ∈ s, N < x.1 :=
  ⟨fun ⟨y, hy, hN⟩ ↦ ⟨(y.1, y.2), mem_toPNat.1 hy, hN⟩,
    fun ⟨x, hx, hN⟩ ↦ ⟨(⟨x.1, by omega⟩, x.2), mem_toPNat.2 hx, hN⟩⟩

/-- Transporting the positive part back to natural labels gives the erasure. -/
@[simp] theorem map_coeAddHom_toPNat (s : WebBoundary ℕ) :
    (toPNat s).map (Prod.map PNat.coeAddHom _root_.id) = eraseZero s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨a, b⟩ := x
    by_cases ha : a = 0
    · subst ha
      simpa using ih
    · rw [toPNat_cons_of_ne_zero ha, eraseZero_cons_of_ne_zero ha, List.map_cons, ih]
      exact congrArg (· :: eraseZero s) (Prod.ext (PNat.coeAddHom_apply _) rfl)

/-- Erasure is a left inverse of the transport of words from `ℕ+` to `ℕ`. -/
@[simp] theorem toPNat_map_coeAddHom (s : WebBoundary ℕ+) :
    toPNat (s.map (Prod.map PNat.coeAddHom _root_.id)) = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨a, b⟩ := x
    simpa using ih

@[simp] theorem toPNat_eraseZero (s : WebBoundary ℕ) : toPNat (eraseZero s) = toPNat s := by
  rw [← map_coeAddHom_toPNat, toPNat_map_coeAddHom]

/-- The transport of words from `ℕ+` to `ℕ` is injective. -/
theorem map_coeAddHom_injective :
    Function.Injective (List.map (Prod.map PNat.coeAddHom (_root_.id : Bool → Bool))) :=
  Function.LeftInverse.injective toPNat_map_coeAddHom

/-- A word with natural labels comes from `ℕ+` exactly when it has no `0`-labelled strand.
That word is unique by `WebBoundary.map_coeAddHom_injective`. -/
theorem range_map_coeAddHom :
    Set.range (List.map (Prod.map PNat.coeAddHom _root_.id)) =
      {s : WebBoundary ℕ | ∀ x ∈ s, x.1 ≠ 0} := by
  ext s
  refine ⟨?_, fun hs ↦ ⟨toPNat s, by simpa using eraseZero_eq_self.2 hs⟩⟩
  rintro ⟨s, rfl⟩ x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  simpa only [Prod.map_fst, PNat.coeAddHom_apply] using y.1.ne_zero

end WebBoundary

namespace WebExpr

open WebBoundary

variable {s t r : WebBoundary ℕ}

/-- Zero-label erasure of an expression, with the remaining labels regarded as positive.
A `0`-labelled cup or cap becomes the empty web, a vertex whose left or right small leg is
labelled `0` becomes a straight strand, and stacking and side-by-side placement are erased
factorwise. -/
def toPNat : {s t : WebBoundary ℕ} → WebExpr ℕ s t → WebExpr ℕ+ s.toPNat t.toPNat
  | _, _, .id s => .id _
  | _, _, .cup a b =>
    if ha : a = 0 then (id []).cast (by simp) (by simp [ha])
    else (cup ⟨a, Nat.pos_of_ne_zero ha⟩ b).cast (by simp) (by simp [toPNat_cons_of_ne_zero ha])
  | _, _, .cap a b =>
    if ha : a = 0 then (id []).cast (by simp [ha]) (by simp)
    else (cap ⟨a, Nat.pos_of_ne_zero ha⟩ b).cast (by simp [toPNat_cons_of_ne_zero ha]) (by simp)
  | _, _, .merge (a := a) (b := b) (c := c) h =>
    if ha : a = 0 then (id _).cast (by subst ha; simp only [Nat.zero_add] at h; simp [h]) rfl
    else if hb : b = 0 then (id _).cast (by subst hb; simp [← h]) rfl
    else (merge (a := ⟨a, Nat.pos_of_ne_zero ha⟩) (b := ⟨b, Nat.pos_of_ne_zero hb⟩)
        (c := ⟨c, by omega⟩)
        (PNat.eq ((PNat.add_coe _ _).trans
          (by rw [PNat.mk_coe, PNat.mk_coe, PNat.mk_coe]; exact h)))).cast
      (by simp [toPNat_cons_of_ne_zero ha, toPNat_cons_of_ne_zero hb])
      (by simp [toPNat_cons_of_ne_zero (show c ≠ 0 by omega)])
  | _, _, .split (a := a) (b := b) (c := c) h =>
    if ha : a = 0 then (id _).cast rfl (by subst ha; simp only [Nat.zero_add] at h; simp [h])
    else if hb : b = 0 then (id _).cast rfl (by subst hb; simp [← h])
    else (split (a := ⟨a, Nat.pos_of_ne_zero ha⟩) (b := ⟨b, Nat.pos_of_ne_zero hb⟩)
        (c := ⟨c, by omega⟩)
        (PNat.eq ((PNat.add_coe _ _).trans
          (by rw [PNat.mk_coe, PNat.mk_coe, PNat.mk_coe]; exact h)))).cast
      (by simp [toPNat_cons_of_ne_zero (show c ≠ 0 by omega)])
      (by simp [toPNat_cons_of_ne_zero ha, toPNat_cons_of_ne_zero hb])
  | _, _, .comp f g => comp f.toPNat g.toPNat
  | _, _, .tensor f g => (tensor f.toPNat g.toPNat).cast (toPNat_append _ _).symm
      (toPNat_append _ _).symm

@[simp] theorem toPNat_id (s : WebBoundary ℕ) : (id s).toPNat = id s.toPNat := (rfl)

@[simp] theorem toPNat_comp (f : WebExpr ℕ s t) (g : WebExpr ℕ t r) :
    (comp f g).toPNat = comp f.toPNat g.toPNat := (rfl)

@[simp] theorem toPNat_tensor {s' t'} (f : WebExpr ℕ s t) (g : WebExpr ℕ s' t') :
    (tensor f g).toPNat =
      (tensor f.toPNat g.toPNat).cast (toPNat_append _ _).symm (toPNat_append _ _).symm := (rfl)

@[simp] theorem toPNat_cup_zero (b : Bool) :
    (cup 0 b).toPNat = (id []).cast (by simp) (by simp) := by
  simp [toPNat]

@[simp] theorem toPNat_cup_coe (a : ℕ+) (b : Bool) :
    (cup (a : ℕ) b).toPNat = (cup a b).cast (by simp) (by simp) := by
  simp [toPNat, a.ne_zero]
  -- The erased generator has label `⟨(a : ℕ), _⟩`, which is `a` by structure eta.
  rfl

@[simp] theorem toPNat_cap_zero (b : Bool) :
    (cap 0 b).toPNat = (id []).cast (by simp) (by simp) := by
  simp [toPNat]

@[simp] theorem toPNat_cap_coe (a : ℕ+) (b : Bool) :
    (cap (a : ℕ) b).toPNat = (cap a b).cast (by simp) (by simp) := by
  simp [toPNat, a.ne_zero]
  -- The erased generator has label `⟨(a : ℕ), _⟩`, which is `a` by structure eta.
  rfl

@[simp] theorem toPNat_merge_zero_left {b c : ℕ} (h : 0 + b = c) :
    (merge h).toPNat = (id (WebBoundary.toPNat [(c, true)])).cast (by simp [← h]) rfl := by
  simp [toPNat]

@[simp] theorem toPNat_merge_zero_right {a c : ℕ} (h : a + 0 = c) :
    (merge h).toPNat = (id (WebBoundary.toPNat [(c, true)])).cast (by simp [← h]) rfl := by
  by_cases ha : a = 0
  · subst ha
    simp only [Nat.add_zero] at h
    subst h
    simp [toPNat]
  · simp [toPNat, ha]

@[simp] theorem toPNat_merge_coe {a b c : ℕ+} (h : (a : ℕ) + b = c) :
    (merge h).toPNat = (merge (PNat.eq ((PNat.add_coe _ _).trans h))).cast (by simp) (by simp) := by
  simp [toPNat, a.ne_zero, b.ne_zero]
  -- The erased generator has label `⟨(a : ℕ), _⟩`, which is `a` by structure eta.
  rfl

@[simp] theorem toPNat_split_zero_left {b c : ℕ} (h : 0 + b = c) :
    (split h).toPNat = (id (WebBoundary.toPNat [(c, true)])).cast rfl (by simp [← h]) := by
  simp [toPNat]

@[simp] theorem toPNat_split_zero_right {a c : ℕ} (h : a + 0 = c) :
    (split h).toPNat = (id (WebBoundary.toPNat [(c, true)])).cast rfl (by simp [← h]) := by
  by_cases ha : a = 0
  · subst ha
    simp only [Nat.add_zero] at h
    subst h
    simp [toPNat]
  · simp [toPNat, ha]

@[simp] theorem toPNat_split_coe {a b c : ℕ+} (h : (a : ℕ) + b = c) :
    (split h).toPNat = (split (PNat.eq ((PNat.add_coe _ _).trans h))).cast (by simp) (by simp) := by
  simp [toPNat, a.ne_zero, b.ne_zero]
  -- The erased generator has label `⟨(a : ℕ), _⟩`, which is `a` by structure eta.
  rfl

@[simp] theorem toPNat_cast {s' t' : WebBoundary ℕ} (hs : s = s') (ht : t = t')
    (f : WebExpr ℕ s t) :
    (f.cast hs ht).toPNat = f.toPNat.cast (congrArg WebBoundary.toPNat hs)
      (congrArg WebBoundary.toPNat ht) := by
  subst hs ht
  simp

/-- Erasure commutes with reflection. -/
@[simp] theorem toPNat_flip (f : WebExpr ℕ s t) : f.flip.toPNat = f.toPNat.flip := by
  induction f with
  | id => simp
  | cup a b | cap a b =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    lift a to ℕ+ using Nat.pos_of_ne_zero ha
    simp
  | merge h | split h =>
    rename_i a b c
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    lift a to ℕ+ using Nat.pos_of_ne_zero ha
    lift b to ℕ+ using Nat.pos_of_ne_zero hb
    lift c to ℕ+ using h ▸ Nat.add_pos_left a.pos _
    simp
  | comp f g ihf ihg => simp [ihf, ihg]
  | tensor f g ihf ihg => simp [ihf, ihg]

/-- Erasure is a left inverse of the transport of expressions from `ℕ+` to `ℕ`. -/
@[simp] theorem toPNat_map_coeAddHom {s t : WebBoundary ℕ+} (g : WebExpr ℕ+ s t) :
    (g.map PNat.coeAddHom).toPNat =
      g.cast (WebBoundary.toPNat_map_coeAddHom s).symm
        (WebBoundary.toPNat_map_coeAddHom t).symm := by
  rw [← heq_iff_eq, heq_cast_iff]
  induction g with
  | id s => rw [map_id, toPNat_id, WebBoundary.toPNat_map_coeAddHom]
  -- `PNat.coeAddHom a` is `(a : ℕ)` by definition; the generator lemmas use the latter form.
  | cup a b =>
    rw [map_cup]
    exact (heq_of_eq (toPNat_cup_coe a b)).trans ((cast_heq_iff _ _ _ _).2 .rfl)
  | cap a b =>
    rw [map_cap]
    exact (heq_of_eq (toPNat_cap_coe a b)).trans ((cast_heq_iff _ _ _ _).2 .rfl)
  | merge h =>
    rw [map_merge]
    exact (heq_of_eq (toPNat_merge_coe ((PNat.add_coe _ _).symm.trans (congrArg PNat.val h)))).trans
      ((cast_heq_iff _ _ _ _).2 .rfl)
  | split h =>
    rw [map_split]
    exact (heq_of_eq (toPNat_split_coe ((PNat.add_coe _ _).symm.trans (congrArg PNat.val h)))).trans
      ((cast_heq_iff _ _ _ _).2 .rfl)
  | comp f g ihf ihg =>
    simp only [map_comp, toPNat_comp]
    congr! 1 <;> simp [*]
  | tensor f g ihf ihg =>
    simp only [map_tensor, toPNat_cast, toPNat_tensor, cast_heq_iff]
    congr! 1 <;> simp [*]

/-- The positive labels of the erasure are those of the original expression. -/
@[simp] theorem mem_labels_toPNat {a : ℕ+} (f : WebExpr ℕ s t) :
    a ∈ f.toPNat.labels ↔ (a : ℕ) ∈ f.labels := by
  induction f with
  | id s => simp
  | cup a' b | cap a' b =>
    rcases eq_or_ne a' 0 with rfl | ha
    · simp
    lift a' to ℕ+ using Nat.pos_of_ne_zero ha
    simp
  | merge h | split h =>
    rename_i a' b c
    rcases eq_or_ne a' 0 with rfl | ha
    · simp only [Nat.zero_add] at h
      subst h
      simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [Nat.add_zero] at h
      subst h
      simp
    lift a' to ℕ+ using Nat.pos_of_ne_zero ha
    lift b to ℕ+ using Nat.pos_of_ne_zero hb
    lift c to ℕ+ using h ▸ Nat.add_pos_left a'.pos _
    simp
  | comp f g ihf ihg => simp [ihf, ihg]
  | tensor f g ihf ihg => simp [ihf, ihg]

/-- Zero-label erasure of an expression with natural labels: the transport to `ℕ` of
`WebExpr.toPNat`. -/
def eraseZero (f : WebExpr ℕ s t) : WebExpr ℕ s.eraseZero t.eraseZero :=
  (f.toPNat.map PNat.coeAddHom).cast (map_coeAddHom_toPNat s) (map_coeAddHom_toPNat t)

theorem eraseZero_def (f : WebExpr ℕ s t) :
    f.eraseZero =
      (f.toPNat.map PNat.coeAddHom).cast (map_coeAddHom_toPNat s) (map_coeAddHom_toPNat t) :=
  (rfl)

/-- Up to the boundary equalities, erasure is the transport of `WebExpr.toPNat` to `ℕ`. -/
theorem eraseZero_heq_map_toPNat (f : WebExpr ℕ s t) :
    HEq f.eraseZero (f.toPNat.map PNat.coeAddHom) := by
  simp [eraseZero_def]

@[simp] theorem eraseZero_id (s : WebBoundary ℕ) : (id s).eraseZero = id s.eraseZero := by
  rw [← heq_iff_eq]
  refine (eraseZero_heq_map_toPNat _).trans ?_
  rw [toPNat_id, map_id, map_coeAddHom_toPNat]

/-- Erasure commutes with stacking. -/
@[simp] theorem eraseZero_comp (f : WebExpr ℕ s t) (g : WebExpr ℕ t r) :
    (comp f g).eraseZero = comp f.eraseZero g.eraseZero := by
  rw [← heq_iff_eq]
  refine (eraseZero_heq_map_toPNat _).trans ?_
  rw [toPNat_comp, map_comp]
  congr! 1 <;> first | exact (eraseZero_heq_map_toPNat _).symm | simp

/-- Erasure commutes with side-by-side placement, up to the boundary equalities
`WebBoundary.eraseZero_append`. -/
@[simp] theorem eraseZero_tensor {s' t'} (f : WebExpr ℕ s t) (g : WebExpr ℕ s' t') :
    (tensor f g).eraseZero = (tensor f.eraseZero g.eraseZero).cast (eraseZero_append _ _).symm
      (eraseZero_append _ _).symm := by
  rw [← heq_iff_eq, heq_cast_iff]
  refine (eraseZero_heq_map_toPNat _).trans ?_
  simp only [toPNat_tensor, map_cast, map_tensor, cast_heq_iff]
  congr! 1 <;> first | exact (eraseZero_heq_map_toPNat _).symm | simp

@[simp] theorem eraseZero_cast {s' t' : WebBoundary ℕ} (hs : s = s') (ht : t = t')
    (f : WebExpr ℕ s t) :
    (f.cast hs ht).eraseZero = f.eraseZero.cast (congrArg WebBoundary.eraseZero hs)
      (congrArg WebBoundary.eraseZero ht) := by
  subst hs ht
  simp

/-- A `0`-labelled cup is erased to the empty web. -/
@[simp] theorem eraseZero_cup_zero (b : Bool) :
    (cup 0 b).eraseZero = (id []).cast (by simp) (by simp) := by
  rw [← heq_iff_eq, heq_cast_iff]
  refine (eraseZero_heq_map_toPNat _).trans ?_
  rw [toPNat_cup_zero, map_cast, cast_heq_iff, map_id, List.map_nil]

/-- A `0`-labelled cap is erased to the empty web. -/
@[simp] theorem eraseZero_cap_zero (b : Bool) :
    (cap 0 b).eraseZero = (id []).cast (by simp) (by simp) := by
  rw [← heq_iff_eq, heq_cast_iff]
  refine (eraseZero_heq_map_toPNat _).trans ?_
  rw [toPNat_cap_zero, map_cast, cast_heq_iff, map_id, List.map_nil]

/-- A merge whose left leg is labelled `0` is erased to a straight strand. -/
@[simp] theorem eraseZero_merge_zero_left {b c : ℕ} (h : 0 + b = c) :
    (merge h).eraseZero = (id (WebBoundary.eraseZero [(c, true)])).cast (by simp [← h]) rfl := by
  rw [← heq_iff_eq, heq_cast_iff]
  refine (eraseZero_heq_map_toPNat _).trans ?_
  rw [toPNat_merge_zero_left, map_cast, cast_heq_iff, map_id, map_coeAddHom_toPNat]

/-- A merge whose right leg is labelled `0` is erased to a straight strand. -/
@[simp] theorem eraseZero_merge_zero_right {a c : ℕ} (h : a + 0 = c) :
    (merge h).eraseZero = (id (WebBoundary.eraseZero [(c, true)])).cast (by simp [← h]) rfl := by
  rw [← heq_iff_eq, heq_cast_iff]
  refine (eraseZero_heq_map_toPNat _).trans ?_
  rw [toPNat_merge_zero_right, map_cast, cast_heq_iff, map_id, map_coeAddHom_toPNat]

/-- A split whose left leg is labelled `0` is erased to a straight strand. -/
@[simp] theorem eraseZero_split_zero_left {b c : ℕ} (h : 0 + b = c) :
    (split h).eraseZero = (id (WebBoundary.eraseZero [(c, true)])).cast rfl (by simp [← h]) := by
  rw [← heq_iff_eq, heq_cast_iff]
  refine (eraseZero_heq_map_toPNat _).trans ?_
  rw [toPNat_split_zero_left, map_cast, cast_heq_iff, map_id, map_coeAddHom_toPNat]

/-- A split whose right leg is labelled `0` is erased to a straight strand. -/
@[simp] theorem eraseZero_split_zero_right {a c : ℕ} (h : a + 0 = c) :
    (split h).eraseZero = (id (WebBoundary.eraseZero [(c, true)])).cast rfl (by simp [← h]) := by
  rw [← heq_iff_eq, heq_cast_iff]
  refine (eraseZero_heq_map_toPNat _).trans ?_
  rw [toPNat_split_zero_right, map_cast, cast_heq_iff, map_id, map_coeAddHom_toPNat]

/-- Erasure commutes with reflection. -/
@[simp] theorem eraseZero_flip (f : WebExpr ℕ s t) : f.flip.eraseZero = f.eraseZero.flip := by
  simp [eraseZero_def, ← map_flip]

/-- The labels of the erasure are the nonzero labels of the original expression. -/
@[simp] theorem mem_labels_eraseZero {a : ℕ} (f : WebExpr ℕ s t) :
    a ∈ f.eraseZero.labels ↔ a ∈ f.labels ∧ a ≠ 0 := by
  rw [eraseZero_def, labels_cast, labels_map]
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact ⟨(mem_labels_toPNat f).1 hb, b.ne_zero⟩
  · rintro ⟨ha, ha0⟩
    exact List.mem_map.2 ⟨⟨a, Nat.pos_of_ne_zero ha0⟩, (mem_labels_toPNat f).2 ha,
      PNat.coeAddHom_apply _⟩

theorem zero_notMem_labels_eraseZero (f : WebExpr ℕ s t) : 0 ∉ f.eraseZero.labels := by
  simp

/-- The source of an expression without `0`-labelled edges has no `0`-labelled strand. -/
theorem eraseZero_source_eq_self {f : WebExpr ℕ s t} (hf : 0 ∉ f.labels) : s.eraseZero = s :=
  eraseZero_eq_self.2 fun _ hx h0 ↦ hf (h0 ▸ f.mem_labels_of_mem_source hx)

/-- The target of an expression without `0`-labelled edges has no `0`-labelled strand. -/
theorem eraseZero_target_eq_self {f : WebExpr ℕ s t} (hf : 0 ∉ f.labels) : t.eraseZero = t :=
  eraseZero_eq_self.2 fun _ hx h0 ↦ hf (h0 ▸ f.mem_labels_of_mem_target hx)

/-- Erasure fixes an expression without `0`-labelled edges. -/
theorem eraseZero_eq_cast {f : WebExpr ℕ s t} (hf : 0 ∉ f.labels) :
    f.eraseZero = f.cast (eraseZero_source_eq_self hf).symm (eraseZero_target_eq_self hf).symm := by
  rw [← heq_iff_eq, heq_cast_iff]
  refine (eraseZero_heq_map_toPNat _).trans ?_
  induction f with
  | id s =>
    rw [toPNat_id, map_id, map_coeAddHom_toPNat, eraseZero_source_eq_self hf]
  | cup a b | cap a b =>
    have ha : a ≠ 0 := by simpa [eq_comm] using hf
    lift a to ℕ+ using Nat.pos_of_ne_zero ha
    simp only [toPNat_cup_coe, toPNat_cap_coe, map_cast, cast_heq_iff, map_cup, map_cap]
    -- `PNat.coeAddHom a` is `(a : ℕ)` by definition.
    rfl
  | merge h | split h =>
    rename_i a b c
    have hf' : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by simpa [eq_comm] using hf
    obtain ⟨ha, hb, hc⟩ := hf'
    lift a to ℕ+ using Nat.pos_of_ne_zero ha
    lift b to ℕ+ using Nat.pos_of_ne_zero hb
    lift c to ℕ+ using Nat.pos_of_ne_zero hc
    simp only [toPNat_merge_coe, toPNat_split_coe, map_cast, cast_heq_iff, map_merge, map_split]
    -- `PNat.coeAddHom a` is `(a : ℕ)` by definition.
    rfl
  | comp f g ihf ihg =>
    simp only [labels_comp, List.mem_append, not_or] at hf
    rw [toPNat_comp, map_comp]
    congr! 1 <;> first | exact ihf hf.1 | exact ihg hf.2 |
      simp [eraseZero_source_eq_self hf.1, eraseZero_target_eq_self hf.1,
        eraseZero_target_eq_self hf.2]
  | tensor f g ihf ihg =>
    simp only [labels_tensor, List.mem_append, not_or] at hf
    simp only [toPNat_tensor, map_cast, map_tensor, cast_heq_iff]
    congr! 1 <;> first | exact ihf hf.1 | exact ihg hf.2 |
      simp [eraseZero_source_eq_self hf.1, eraseZero_target_eq_self hf.1,
        eraseZero_source_eq_self hf.2, eraseZero_target_eq_self hf.2]

/-- A cup with a positive label is unchanged by erasure. -/
@[simp] theorem eraseZero_cup_of_ne_zero {a : ℕ} (ha : a ≠ 0) (b : Bool) :
    (cup a b).eraseZero = (cup a b).cast (by simp) (by simp [ha]) :=
  eraseZero_eq_cast (by simp [ha.symm])

/-- A cap with a positive label is unchanged by erasure. -/
@[simp] theorem eraseZero_cap_of_ne_zero {a : ℕ} (ha : a ≠ 0) (b : Bool) :
    (cap a b).eraseZero = (cap a b).cast (by simp [ha]) (by simp) :=
  eraseZero_eq_cast (by simp [ha.symm])

/-- A merge with positive labels is unchanged by erasure. -/
@[simp] theorem eraseZero_merge_of_ne_zero {a b c : ℕ} (h : a + b = c) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    (merge h).eraseZero = (merge h).cast (by simp [ha, hb]) (by simp [← h, ha]) :=
  eraseZero_eq_cast (by simp [← h]; omega)

/-- A split with positive labels is unchanged by erasure. -/
@[simp] theorem eraseZero_split_of_ne_zero {a b c : ℕ} (h : a + b = c) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    (split h).eraseZero = (split h).cast (by simp [← h, ha]) (by simp [ha, hb]) :=
  eraseZero_eq_cast (by simp [← h]; omega)

/-- Erasure is idempotent. -/
@[simp] theorem eraseZero_eraseZero (f : WebExpr ℕ s t) :
    f.eraseZero.eraseZero =
      f.eraseZero.cast (eraseZero_eraseZero s).symm (eraseZero_eraseZero t).symm :=
  eraseZero_eq_cast (zero_notMem_labels_eraseZero f)

/-- Erasure with positive labels factors through erasure with natural labels. -/
@[simp] theorem toPNat_eraseZero (f : WebExpr ℕ s t) :
    f.eraseZero.toPNat = f.toPNat.cast (toPNat_eraseZero s).symm (toPNat_eraseZero t).symm := by
  rw [← heq_iff_eq, heq_cast_iff, eraseZero_def, toPNat_cast, cast_heq_iff,
    toPNat_map_coeAddHom, cast_heq_iff]

/-- The transport of expressions from `ℕ+` to `ℕ` is injective. -/
theorem map_coeAddHom_injective {s t : WebBoundary ℕ+} :
    Function.Injective (map PNat.coeAddHom : WebExpr ℕ+ s t → _) := fun g g' h ↦ by
  have h' := congrArg toPNat h
  rw [toPNat_map_coeAddHom, toPNat_map_coeAddHom] at h'
  exact eq_of_heq ((heq_cast_iff _ _ _ _).1 ((cast_heq_iff _ _ _ _).1 (heq_of_eq h')))

/-- An expression with natural labels between words coming from `ℕ+` comes from an expression
with positive labels exactly when it has no `0`-labelled edge. That expression is unique by
`WebExpr.map_coeAddHom_injective`. -/
theorem range_map_coeAddHom {s t : WebBoundary ℕ+} :
    Set.range (map PNat.coeAddHom : WebExpr ℕ+ s t → _) = {f | 0 ∉ f.labels} := by
  ext f
  refine ⟨?_, fun hf ↦ ⟨f.toPNat.cast (WebBoundary.toPNat_map_coeAddHom s)
    (WebBoundary.toPNat_map_coeAddHom t), ?_⟩⟩
  · rintro ⟨g, rfl⟩
    simp
  · rw [← heq_iff_eq, map_cast, cast_heq_iff]
    exact (eraseZero_heq_map_toPNat f).symm.trans
      ((heq_of_eq (eraseZero_eq_cast hf)).trans ((cast_heq_iff _ _ _ _).2 .rfl))

end WebExpr

end TauCeti
