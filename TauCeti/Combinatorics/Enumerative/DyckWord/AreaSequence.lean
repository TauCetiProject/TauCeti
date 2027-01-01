/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.ChainOfFn
import TauCeti.Combinatorics.Enumerative.Composition
import TauCeti.Data.Fin.PrefixCount
import TauCeti.Order.SuccPred.IntermediateValue

/-!
# Area sequences of Dyck paths

A Dyck path of size `n` is a lattice path from `(0, 0)` to `(n, n)` with North and East unit
steps that never goes below the diagonal. Reading its North steps from the bottom row up, the
*area* of row `j` is the number of full cells of that row lying between the path and the diagonal.
The resulting **area sequence** `(a 0, …, a (n - 1))` satisfies `a 0 = 0` and
`a (j + 1) ≤ a j + 1`, and every such sequence comes from exactly one Dyck path. Area sequences
are the native carrier for the statistics of parking functions on Dyck paths: the area, the
columns of the North steps, the touch points with the diagonal and the attack relation used to
define `dinv` are all read off them.

This file defines area sequences, `TauCeti.DyckArea n`, and identifies them with Mathlib's Dyck
words of semilength `n`, North steps being `U` and East steps `D`.

## Main definitions

* `TauCeti.DyckArea n`: sequences `a : Fin n → ℕ` with `a 0 = 0` and `a (j + 1) ≤ a j + 1`.
* `TauCeti.DyckArea.toDyckWord`, `TauCeti.DyckArea.ofDyckWord`: the two directions of the
  correspondence with Dyck words, bundled as `TauCeti.DyckArea.equivDyckWord`.
* `TauCeti.DyckArea.toFin`: the area sequence with values in `Fin n`.
* `TauCeti.DyckArea.area`: the area `∑ j, a j` of the path.
* `TauCeti.DyckArea.coarea`: the column `j - a j` of the `j`-th North step.
* `TauCeti.DyckArea.touchComposition`: the composition of `n` cut at the rows of area `0`.
* `TauCeti.DyckArea.bounceLabel`, `TauCeti.DyckArea.bounce`: the bounce labels and their sum.
* `TauCeti.DyckArea.areaCells`: the cells counted by area.

## Main results

* `TauCeti.DyckArea.exists_level_between`, `TauCeti.DyckArea.exists_prev_level`: a rising
  sequence visits each intermediate level, including the predecessor of any positive area.
* `TauCeti.DyckArea.toList_toDyckWord_eq_flatMap`: the steps of the path in terms of the areas.
* `TauCeti.DyckArea.ofDyckWord_apply`: the area of row `j` is `j` minus the number of East steps
  before the `j`-th North step, that is, the height of the path just before that step.
* `TauCeti.DyckArea.coarea_ofDyckWord`: the coarea `j - a j` is the number of East steps before
  the `j`-th North step.
* `TauCeti.DyckArea.card_eq_catalan`: there are `catalan n` area sequences of size `n`.
* `TauCeti.DyckArea.touchComposition_eq_iff`: a composition is the touch composition exactly when
  its boundaries other than `n` are the rows of area `0`.
* `TauCeti.DyckArea.mem_touchComposition_boundaries_ofDyckWord`: the boundaries of the touch
  composition are exactly the diagonal points `(k, k)` visited by the path.
* `TauCeti.DyckArea.touchComposition_eq_ones_iff` and
  `TauCeti.DyckArea.touchComposition_eq_single_iff`: the touch composition has blocks of size one
  exactly when the path stays on the diagonal, and a single block exactly when it touches the
  diagonal only at its ends.

## Implementation notes

The correspondence is computed on lists. Starting at height `h`, the path with row areas
`a :: l` first descends `h - a` East steps to height `a` and then takes a North step; conversely
the area sequence of a word records the height before each `U`. The heights in between are the
only bookkeeping, and both inverse identities are proved by induction on the list with the
starting height generalised.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*, J. Amer. Math. Soc. 31 (2018),
  arXiv:1508.06239, §2.2 (area sequences, coarea and touch points).
* J. Haglund, *The q,t-Catalan numbers and the space of diagonal harmonics*, AMS University
  Lecture Series 41 (2008), Chapter 1 (area sequences of Dyck paths).
-/

public section

open List DyckStep

namespace TauCeti

/-- An **area sequence** of size `n`: the areas `a j` of the rows of a Dyck path of size `n`,
read from the bottom row up. The bottom row has area `0`, and each row has at most one more full
cell than the row below it. These sequences are in bijection with Dyck paths
(`TauCeti.DyckArea.equivDyckWord`). -/
structure DyckArea (n : ℕ) where
  /-- The area of each row, from the bottom row up. -/
  toFun : Fin n → ℕ
  /-- The bottom row has area `0`. -/
  toFun_eq_zero' : ∀ j : Fin n, j.val = 0 → toFun j = 0
  /-- Each row has at most one more full cell than the row below it. -/
  toFun_le_add_one' : ∀ i j : Fin n, j.val = i.val + 1 → toFun j ≤ toFun i + 1

namespace DyckArea

/-! ### List-level correspondence -/

/-- The steps of the path whose remaining North steps have row areas `l`, starting at height `h`
just after a North step (or at the origin, with `h = 0`). -/
private def stepsFrom : ℕ → List ℕ → List DyckStep
  | h, [] => replicate h D
  | h, a :: l => replicate (h - a) D ++ U :: stepsFrom (a + 1) l

/-- The heights just before the `U` steps of `s`, started at height `h`. -/
private def heightsFrom : ℕ → List DyckStep → List ℕ
  | _, [] => []
  | h, U :: s => h :: heightsFrom (h + 1) s
  | h, D :: s => heightsFrom (h - 1) s

/-- The list `l` is a valid sequence of row areas after height `h`: its first entry is at most
`h` and each entry is at most one more than its predecessor. -/
private def ValidFrom : ℕ → List ℕ → Prop
  | _, [] => True
  | h, a :: l => a ≤ h ∧ ValidFrom (a + 1) l

/-- The path `s`, started at height `h`, never goes below height `0`. -/
private def StaysNonneg (h : ℕ) (s : List DyckStep) : Prop :=
  ∀ i, (s.take i).count D ≤ (s.take i).count U + h

private theorem validFrom_mono {h h' : ℕ} (hh : h ≤ h') :
    ∀ {l : List ℕ}, ValidFrom h l → ValidFrom h' l
  | [], _ => trivial
  | _ :: _, ⟨ha, hl⟩ => ⟨ha.trans hh, hl⟩

private theorem validFrom_iff : ∀ {h : ℕ} {l : List ℕ},
    ValidFrom h l ↔ (∀ x ∈ l.head?, x ≤ h) ∧ l.IsChain (fun x y => y ≤ x + 1)
  | _, [] => by simp [ValidFrom]
  | _, a :: l => by
    rw [ValidFrom, @validFrom_iff (a + 1) l, isChain_cons]
    simp only [head?_cons, Option.mem_def, Option.some.injEq, forall_eq']

private theorem count_U_stepsFrom : ∀ (h : ℕ) (l : List ℕ), (stepsFrom h l).count U = l.length
  | _, [] => by simp [stepsFrom, count_replicate]
  | _, a :: l => by simp [stepsFrom, count_replicate, count_U_stepsFrom (a + 1) l]

private theorem count_D_stepsFrom : ∀ {h : ℕ} {l : List ℕ}, ValidFrom h l →
    (stepsFrom h l).count D = l.length + h
  | _, [], _ => by simp [stepsFrom]
  | _, _ :: _, ⟨ha, hl⟩ => by
    simp [stepsFrom, count_D_stepsFrom hl]
    omega

private theorem count_D_take_stepsFrom : ∀ {h : ℕ} {l : List ℕ}, ValidFrom h l → ∀ i,
    ((stepsFrom h l).take i).count D ≤ ((stepsFrom h l).take i).count U + h
  | _, [], _, i => by simp [stepsFrom, take_replicate, count_replicate]
  | h, a :: l, ⟨ha, hl⟩, i => by
    rw [stepsFrom, take_append, length_replicate, take_replicate]
    rcases Nat.eq_zero_or_pos (i - (h - a)) with hi | hi
    · simp [hi, count_replicate]
    · obtain ⟨k, hk⟩ : ∃ k, i - (h - a) = k + 1 := ⟨i - (h - a) - 1, by omega⟩
      have := count_D_take_stepsFrom hl k
      rw [hk, take_succ_cons]
      simp [count_replicate]
      omega

private theorem heightsFrom_replicate_append (s : List DyckStep) : ∀ h m : ℕ,
    heightsFrom h (replicate m D ++ s) = heightsFrom (h - m) s
  | _, 0 => by simp
  | h, m + 1 => by
    rw [replicate_succ, cons_append, heightsFrom, heightsFrom_replicate_append s (h - 1) m]
    congr 1
    omega

private theorem heightsFrom_stepsFrom : ∀ {h : ℕ} {l : List ℕ}, ValidFrom h l →
    heightsFrom h (stepsFrom h l) = l
  | h, [], _ => by
    simpa [stepsFrom, heightsFrom] using heightsFrom_replicate_append [] h h
  | h, a :: l, ⟨ha, hl⟩ => by
    rw [stepsFrom, heightsFrom_replicate_append, show h - (h - a) = a by omega, heightsFrom,
      heightsFrom_stepsFrom hl]

private theorem length_heightsFrom : ∀ (h : ℕ) (s : List DyckStep),
    (heightsFrom h s).length = s.count U
  | _, [] => rfl
  | h, U :: s => by simp [heightsFrom, length_heightsFrom (h + 1) s]
  | h, D :: s => by simp [heightsFrom, length_heightsFrom (h - 1) s]

private theorem StaysNonneg.of_cons_U {h : ℕ} {s : List DyckStep} (hs : StaysNonneg h (U :: s)) :
    StaysNonneg (h + 1) s := fun i => by
  have := hs (i + 1)
  simp at this
  omega

private theorem StaysNonneg.of_cons_D {h : ℕ} {s : List DyckStep} (hs : StaysNonneg h (D :: s)) :
    1 ≤ h ∧ StaysNonneg (h - 1) s := by
  have h1 : 1 ≤ h := by simpa using hs 1
  refine ⟨h1, fun i => ?_⟩
  have := hs (i + 1)
  simp at this
  omega

private theorem validFrom_heightsFrom : ∀ {h : ℕ} {s : List DyckStep}, StaysNonneg h s →
    ValidFrom h (heightsFrom h s)
  | _, [], _ => trivial
  | _, U :: _, hs => ⟨le_rfl, validFrom_heightsFrom hs.of_cons_U⟩
  | h, D :: _, hs => validFrom_mono (Nat.sub_le h 1) (validFrom_heightsFrom hs.of_cons_D.2)

private theorem stepsFrom_succ : ∀ {h : ℕ} {l : List ℕ}, ValidFrom h l →
    stepsFrom (h + 1) l = D :: stepsFrom h l
  | _, [], _ => by simp [stepsFrom, replicate_succ]
  | h, a :: _, ⟨ha, _⟩ => by
    rw [stepsFrom, stepsFrom, show h + 1 - a = h - a + 1 by omega, replicate_succ, cons_append]

private theorem stepsFrom_heightsFrom : ∀ {h : ℕ} {s : List DyckStep}, StaysNonneg h s →
    s.count D = s.count U + h → stepsFrom h (heightsFrom h s) = s
  | h, [], _, hc => by
    obtain rfl : h = 0 := by simpa using hc.symm
    rfl
  | h, U :: s, hs, hc => by
    rw [heightsFrom, stepsFrom, Nat.sub_self, replicate_zero, nil_append,
      stepsFrom_heightsFrom hs.of_cons_U (by simp at hc ⊢; omega)]
  | h, D :: s, hs, hc => by
    obtain ⟨h1, hs'⟩ := hs.of_cons_D
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hs'
    rw [heightsFrom, Nat.add_sub_cancel, stepsFrom_succ (validFrom_heightsFrom hs'),
      stepsFrom_heightsFrom hs' (by simp at hc; omega)]

private theorem getElem?_heightsFrom : ∀ {h : ℕ} {s : List DyckStep}, StaysNonneg h s →
    ∀ {i : ℕ} (hi : i < s.length), s[i] = U →
      (heightsFrom h s)[(s.take i).count U]? = some (h + (s.take i).count U - (s.take i).count D)
  | _, [], _, _, hi, _ => absurd hi (by simp)
  | _, U :: _, _, 0, _, _ => by simp [heightsFrom]
  | h, U :: s, hs, i + 1, hi, hU => by
    have := getElem?_heightsFrom hs.of_cons_U (i := i) (by simpa using hi) (by simpa using hU)
    simp only [heightsFrom, take_succ_cons, count_cons_self, getElem?_cons_succ, this,
      Option.some.injEq]
    simp
    omega
  | _, D :: _, _, 0, _, hU => by simp at hU
  | h, D :: s, hs, i + 1, hi, hU => by
    obtain ⟨h1, hs'⟩ := hs.of_cons_D
    have := getElem?_heightsFrom hs' (i := i) (by simpa using hi) (by simpa using hU)
    simp only [heightsFrom, take_succ_cons]
    simp only [count_cons, beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero, this,
      Option.some.injEq, ite_true]
    omega

/-! ### Area sequences -/

variable {n : ℕ}

instance : FunLike (DyckArea n) (Fin n) ℕ where
  coe := toFun
  coe_injective a b h := by cases a; cases b; congr

@[ext]
theorem ext {a b : DyckArea n} (h : ∀ j, a j = b j) : a = b :=
  DFunLike.ext a b h

@[simp]
theorem coe_mk (f : Fin n → ℕ) (h₀ h₁) : ⇑(⟨f, h₀, h₁⟩ : DyckArea n) = f :=
  rfl

@[simp]
theorem toFun_eq_coe (a : DyckArea n) : a.toFun = ⇑a :=
  rfl

instance : DecidableEq (DyckArea n) := fun a b =>
  decidable_of_iff (⇑a = ⇑b) DFunLike.coe_fn_eq

/-- The only area sequence of size `0` is the empty one. -/
instance : Unique (DyckArea 0) where
  default := ⟨Fin.elim0, fun j => j.elim0, fun i => i.elim0⟩
  uniq _ := DyckArea.ext fun j => j.elim0

/-- The bottom row of a Dyck path has area `0`. -/
theorem apply_eq_zero_of_val_eq_zero (a : DyckArea n) {j : Fin n} (hj : j.val = 0) : a j = 0 :=
  a.toFun_eq_zero' j hj

/-- The bottom row of a nonempty Dyck path has area `0`. -/
@[simp]
theorem apply_zero (a : DyckArea (n + 1)) : a 0 = 0 :=
  a.apply_eq_zero_of_val_eq_zero rfl

/-- Each row of a Dyck path has at most one more full cell than the row below it. -/
theorem apply_le_apply_add_one (a : DyckArea n) {i j : Fin n} (hij : j.val = i.val + 1) :
    a j ≤ a i + 1 :=
  a.toFun_le_add_one' i j hij

/-- Row `j` of a Dyck path has at most `j` full cells. -/
theorem apply_le (a : DyckArea n) (j : Fin n) : a j ≤ j := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact (a.apply_eq_zero_of_val_eq_zero rfl).le
  | succ j ih =>
    have := a.apply_le_apply_add_one (i := ⟨j, by omega⟩) (j := ⟨j + 1, hj⟩) rfl
    have := ih (by omega)
    simp only at *
    omega

/-- Between a lower and a higher row area the path visits every intermediate level. -/
theorem exists_level_between (a : DyckArea n) {i j : Fin n} {k : ℕ} (h : i < j) (hi : a i ≤ k)
    (hj : k < a j) : ∃ l, i ≤ l ∧ l < j ∧ a l = k := by
  let f := Function.extend Fin.val a (0 : ℕ → ℕ)
  have hf (l : Fin n) : f l.val = a l := Fin.val_injective.extend_apply _ _ _
  have step (l : ℕ) (_ : i.val ≤ l) (hl : l < j.val) : f (l + 1) ≤ Order.succ (f l) := by
    rw [hf ⟨l + 1, by omega⟩, hf ⟨l, by omega⟩, Nat.succ_eq_succ]
    exact a.apply_le_apply_add_one rfl
  obtain ⟨l, ⟨hil, hlj⟩, he⟩ := Nat.exists_mem_Icc_eq_of_le_succ h.le step
    ((hf i).le.trans hi) (hj.le.trans (hf j).ge)
  have hne : l ≠ j.val := by rintro rfl; rw [hf] at he; omega
  exact ⟨⟨l, by omega⟩, hil, Fin.lt_def.mpr (hlj.lt_of_ne hne), (hf ⟨l, by omega⟩).symm.trans he⟩

/-- Every positive row area has an earlier row one level below it. -/
theorem exists_prev_level (a : DyckArea n) {j : Fin n} (hj : 0 < a j) :
    ∃ i, i < j ∧ a i + 1 = a j := by
  let z : Fin n := ⟨0, by have := j.isLt; omega⟩
  have hz := a.apply_eq_zero_of_val_eq_zero (j := z) rfl
  have := a.apply_le j
  obtain ⟨i, _, hi, he⟩ := a.exists_level_between (i := z) (j := j) (k := a j - 1)
    (by simp only [z, Fin.lt_def]; omega) (by omega) (by omega)
  exact ⟨i, hi, by omega⟩

/-- The lists of areas of the rows of a Dyck path of size `n`, from the bottom row up, are the lists
of length `n` whose first entry, if any, is `0` and in which each entry is at most one more than the
previous one. -/
theorem exists_ofFn_eq_iff {l : List ℕ} :
    (∃ a : DyckArea n, List.ofFn a = l) ↔
      l.length = n ∧ (∀ x ∈ l.head?, x = 0) ∧ l.IsChain fun x y => y ≤ x + 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨length_ofFn, ?_, isChain_ofFn.2 fun _ _ => a.apply_le_apply_add_one rfl⟩
    cases n <;> simp
  · rintro ⟨rfl, h0, hc⟩
    refine ⟨⟨l.get, fun j hj => ?_, fun i j hij => ?_⟩, by simp⟩
    · cases l with
      | nil => exact j.elim0
      | cons x l => simpa [Fin.ext (a := j) (b := 0) hj] using h0
    · simpa [hij] using isChain_iff_getElem.1 hc i (by omega)

/-- The area sequence with values in `Fin n`: row `j` has at most `j < n` full cells. -/
def toFin (a : DyckArea n) (j : Fin n) : Fin n :=
  ⟨a j, (a.apply_le j).trans_lt j.isLt⟩

@[simp]
theorem val_toFin (a : DyckArea n) (j : Fin n) : (a.toFin j : ℕ) = a j :=
  (rfl)

private theorem validFrom_ofFn (a : DyckArea n) : ValidFrom 0 (List.ofFn a) := by
  obtain ⟨-, h0, hc⟩ := exists_ofFn_eq_iff.1 ⟨a, rfl⟩
  exact validFrom_iff.2 ⟨fun x hx => (h0 x hx).le, hc⟩

/-- The Dyck word of an area sequence: North steps are `U` and East steps are `D`, and the path
is at height `a j` just before its `j`-th `U` step (`TauCeti.DyckArea.ofDyckWord_toDyckWord`,
`TauCeti.DyckArea.ofDyckWord_apply`). -/
def toDyckWord (a : DyckArea n) : DyckWord where
  toList := stepsFrom 0 (List.ofFn a)
  count_U_eq_count_D := by rw [count_U_stepsFrom, count_D_stepsFrom a.validFrom_ofFn]; rfl
  count_D_le_count_U i := by simpa using count_D_take_stepsFrom a.validFrom_ofFn i

private theorem toList_toDyckWord (a : DyckArea n) :
    a.toDyckWord.toList = stepsFrom 0 (List.ofFn a) :=
  rfl

private theorem stepsFrom_map_range : ∀ (n h : ℕ) (f : ℕ → ℕ), f n = 0 →
    stepsFrom h ((List.range n).map f) = replicate (h - f 0) D ++
      (List.range n).flatMap fun j => U :: replicate (f j + 1 - f (j + 1)) D
  | 0, h, f, hf => by simp [stepsFrom, hf]
  | n + 1, h, f, hf => by
    rw [range_succ_eq_map, map_cons, map_map, stepsFrom,
      stepsFrom_map_range n (f 0 + 1) (f ∘ Nat.succ) hf]
    simp [flatMap_map]

/-- The steps of the Dyck word of an area sequence: the North step of row `j` is followed by
`a j + 1 - a (j + 1)` East steps. Here the area sequence is extended by the value `0` at `n`, the
height at which the path ends. -/
theorem toList_toDyckWord_eq_flatMap (a : DyckArea n) {f : ℕ → ℕ} (hf : ∀ j : Fin n, f j = a j)
    (hn : f n = 0) :
    a.toDyckWord.toList =
      (List.range n).flatMap fun j => U :: replicate (f j + 1 - f (j + 1)) D := by
  have h : List.ofFn a = (List.range n).map f :=
    List.ext_getElem (by simp) fun i _ _ => by simp [← hf]
  rw [toList_toDyckWord, h, stepsFrom_map_range n 0 f hn]
  simp

@[simp]
theorem semilength_toDyckWord (a : DyckArea n) : a.toDyckWord.semilength = n := by
  simp [DyckWord.semilength, toDyckWord, count_U_stepsFrom]

private theorem staysNonneg_toList (p : DyckWord) : StaysNonneg 0 p.toList := fun i => by
  simpa using p.count_D_le_count_U i

private theorem validFrom_heightsFrom_toList (p : DyckWord) :
    ValidFrom 0 (heightsFrom 0 p.toList) :=
  validFrom_heightsFrom (staysNonneg_toList p)

private theorem getElem_zero_of_validFrom {l : List ℕ} (hl : ValidFrom 0 l) (h : 0 < l.length) :
    l[0] = 0 := by
  cases l with
  | nil => simp at h
  | cons b l => exact Nat.le_zero.1 hl.1

private theorem length_heightsFrom_toList (p : DyckWord) :
    (heightsFrom 0 p.toList).length = p.semilength := by
  rw [length_heightsFrom, DyckWord.semilength]

/-- The area sequence of a Dyck word `p` of semilength `n`: the area of row `j` is the height of
the path just before its `j`-th `U` step (`TauCeti.DyckArea.ofDyckWord_apply`). -/
def ofDyckWord (p : DyckWord) (hp : p.semilength = n) : DyckArea n where
  toFun j := (heightsFrom 0 p.toList)[j.val]'(by rw [length_heightsFrom_toList, hp]; exact j.isLt)
  toFun_eq_zero' j hj := by
    obtain ⟨j, hj'⟩ := j
    subst hj
    exact getElem_zero_of_validFrom (validFrom_heightsFrom_toList p) _
  toFun_le_add_one' i j hij := by
    have := ((validFrom_iff.1 (validFrom_heightsFrom_toList p)).2.getElem i
      (by rw [length_heightsFrom_toList, hp]; omega))
    simpa only [hij] using this

private theorem ofFn_ofDyckWord (p : DyckWord) (hp : p.semilength = n) :
    List.ofFn (ofDyckWord p hp) = heightsFrom 0 p.toList := by
  refine List.ext_getElem (by rw [length_ofFn, length_heightsFrom_toList, hp]) fun i _ _ => ?_
  simp [ofDyckWord]

@[simp]
theorem ofDyckWord_toDyckWord (a : DyckArea n) :
    ofDyckWord a.toDyckWord a.semilength_toDyckWord = a := by
  ext j
  simp [ofDyckWord, toDyckWord, heightsFrom_stepsFrom a.validFrom_ofFn]

@[simp]
theorem toDyckWord_ofDyckWord (p : DyckWord) (hp : p.semilength = n) :
    (ofDyckWord p hp).toDyckWord = p := by
  ext1
  rw [toList_toDyckWord, ofFn_ofDyckWord]
  exact stepsFrom_heightsFrom (staysNonneg_toList p) (by rw [p.count_U_eq_count_D]; rfl)

theorem toDyckWord_injective : Function.Injective (toDyckWord : DyckArea n → DyckWord) :=
  fun a b h => by
    rw [← ofDyckWord_toDyckWord a, ← ofDyckWord_toDyckWord b]
    congr

@[simp]
theorem toDyckWord_inj {a b : DyckArea n} : a.toDyckWord = b.toDyckWord ↔ a = b :=
  toDyckWord_injective.eq_iff

/-- Area sequences of size `n` correspond to Dyck words of semilength `n`. -/
def equivDyckWord (n : ℕ) : DyckArea n ≃ {p : DyckWord // p.semilength = n} where
  toFun a := ⟨a.toDyckWord, a.semilength_toDyckWord⟩
  invFun p := ofDyckWord p.val p.property
  left_inv := ofDyckWord_toDyckWord
  right_inv p := Subtype.ext (toDyckWord_ofDyckWord p.val p.property)

@[simp]
theorem equivDyckWord_apply_coe (a : DyckArea n) :
    (equivDyckWord n a : DyckWord) = a.toDyckWord :=
  (rfl)

@[simp]
theorem equivDyckWord_symm_apply (p : {p : DyckWord // p.semilength = n}) :
    (equivDyckWord n).symm p = ofDyckWord p.val p.property :=
  (rfl)

instance : Fintype (DyckArea n) :=
  Fintype.ofEquiv _ (equivDyckWord n).symm

/-- There are `catalan n` area sequences of size `n`. -/
theorem card_eq_catalan (n : ℕ) : Fintype.card (DyckArea n) = catalan n := by
  rw [Fintype.card_congr (equivDyckWord n), DyckWord.card_dyckWord_semilength_eq_catalan]

/-- The position of the `j`-th `U` step of a Dyck word of semilength `n`, with the number of `U`
steps before it. -/
private theorem idxOfNth_U (p : DyckWord) (hp : p.semilength = n) (j : Fin n) :
    p.toList.idxOfNth U j < p.toList.length ∧
      (p.toList.take (p.toList.idxOfNth U j)).count U = j := by
  have hj : (j : ℕ) < p.toList.count U := by rw [← DyckWord.semilength, hp]; exact j.isLt
  exact ⟨idxOfNth_lt_length_of_lt_count hj,
    countBefore_eq_count_take.symm.trans (countBefore_idxOfNth_of_lt_count hj)⟩

/-- The area of row `j` of a Dyck word is the height of the path just before its `j`-th `U`
step: `j` minus the number of `D` steps before it. -/
theorem ofDyckWord_apply (p : DyckWord) (hp : p.semilength = n) (j : Fin n) :
    ofDyckWord p hp j = j - (p.toList.take (p.toList.idxOfNth U j)).count D := by
  obtain ⟨hi, hc⟩ := idxOfNth_U p hp j
  have h := getElem?_heightsFrom (staysNonneg_toList p) hi getElem_idxOfNth_eq
  rw [hc, zero_add, getElem?_eq_some_iff] at h
  obtain ⟨_, h⟩ := h
  exact h

/-- The area of a Dyck path: the number of full cells between the path and the diagonal, which is
the sum of the areas of its rows. -/
def area (a : DyckArea n) : ℕ :=
  ∑ j, a j

theorem area_def (a : DyckArea n) : a.area = ∑ j, a j :=
  (rfl)

/-- The coarea of row `j`: the column `j - a j` of the `j`-th North step of the Dyck path, that is,
the number of East steps before it (`TauCeti.DyckArea.coarea_ofDyckWord`). -/
def coarea (a : DyckArea n) (j : Fin n) : ℕ :=
  j - a j

theorem coarea_def (a : DyckArea n) (j : Fin n) : a.coarea j = j - a j :=
  (rfl)

@[simp]
theorem apply_add_coarea (a : DyckArea n) (j : Fin n) : a j + a.coarea j = j := by
  have := a.apply_le j
  rw [coarea_def]
  omega

/-- The coarea of row `j` of a Dyck word is the number of `D` steps before its `j`-th `U` step. -/
theorem coarea_ofDyckWord (p : DyckWord) (hp : p.semilength = n) (j : Fin n) :
    (ofDyckWord p hp).coarea j = (p.toList.take (p.toList.idxOfNth U j)).count D := by
  have hD := p.count_D_le_count_U (p.toList.idxOfNth U j)
  rw [(idxOfNth_U p hp j).2] at hD
  rw [coarea_def, ofDyckWord_apply]
  omega

/-- The columns of the successive North steps of a Dyck path are weakly increasing. -/
theorem coarea_monotone (a : DyckArea n) : Monotone a.coarea := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ m =>
    refine Fin.monotone_iff_le_succ.2 fun j => ?_
    have h₁ := a.apply_le_apply_add_one (i := j.castSucc) (j := j.succ) (by simp)
    have h₂ := a.apply_le j.castSucc
    simp only [coarea_def, Fin.val_succ, Fin.val_castSucc] at h₁ h₂ ⊢
    omega

/-- The area and the coareas of a Dyck path of size `n` add up to `n * (n - 1) / 2`, the number of
cells of the `n × n` square lying strictly above the diagonal. -/
theorem area_add_sum_coarea (a : DyckArea n) :
    a.area + ∑ j, a.coarea j = n * (n - 1) / 2 := by
  rw [area_def, ← Finset.sum_add_distrib, ← Finset.sum_range_id]
  simp only [apply_add_coarea]
  exact Fin.sum_univ_eq_sum_range (fun j => j) n

/-! ### Touch points -/

/-- The boundaries of the touch composition: `n`, together with the rows of area `0`. -/
private def touchCompositionAsSet (a : DyckArea n) : CompositionAsSet n where
  boundaries := insert (Fin.last n) ((Finset.univ.filter fun j => a j = 0).map Fin.castSuccEmb)
  zero_mem := by
    cases n with
    | zero => exact Finset.mem_insert_self _ _
    | succ m =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨0, ?_, rfl⟩)
      simp
  getLast_mem := Finset.mem_insert_self _ _

/-- The **touch composition** of a Dyck path of size `n`: the composition of `n` whose blocks are
the gaps between the successive rows of area `0`, that is, between the successive points where
the path touches the diagonal (`TauCeti.DyckArea.mem_touchComposition_boundaries_ofDyckWord`).
For `n = 0` it is the empty composition. -/
def touchComposition (a : DyckArea n) : Composition n :=
  a.touchCompositionAsSet.toComposition

theorem touchComposition_boundaries (a : DyckArea n) :
    a.touchComposition.boundaries =
      insert (Fin.last n) ((Finset.univ.filter fun j => a j = 0).map Fin.castSuccEmb) :=
  CompositionAsSet.toComposition_boundaries _

@[simp]
theorem castSucc_mem_touchComposition_boundaries (a : DyckArea n) (j : Fin n) :
    j.castSucc ∈ a.touchComposition.boundaries ↔ a j = 0 := by
  simp [touchComposition_boundaries, Fin.castSucc_ne_last]

/-- An area sequence has touch composition `c` exactly when its rows of area `0` are the boundaries
of `c` other than `n`. -/
theorem touchComposition_eq_iff (a : DyckArea n) {c : Composition n} :
    a.touchComposition = c ↔ ∀ j : Fin n, a j = 0 ↔ j.castSucc ∈ c.boundaries := by
  refine ⟨?_, fun h => Composition.eq_of_forall_castSucc_mem_boundaries_iff fun _ k _ => ?_⟩
  · rintro rfl j
    exact (a.castSucc_mem_touchComposition_boundaries j).symm
  · rw [castSucc_mem_touchComposition_boundaries, h]

/-- The touch composition has one block for each row of area `0`. -/
theorem length_touchComposition (a : DyckArea n) :
    a.touchComposition.length = (Finset.univ.filter fun j => a j = 0).card := by
  have h := a.touchComposition.card_boundaries_eq_succ_length
  rw [touchComposition_boundaries, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
    Finset.card_map] at h
  omega

/-- The touch composition is the composition into blocks of size one exactly when every row has
area `0`, that is, when the path stays on the diagonal. -/
theorem touchComposition_eq_ones_iff (a : DyckArea n) :
    a.touchComposition = Composition.ones n ↔ ∀ j, a j = 0 := by
  rw [Composition.eq_ones_iff_length, length_touchComposition]
  conv_lhs => rhs; rw [← Fintype.card_fin n, ← Finset.card_univ]
  rw [Finset.card_filter_eq_iff]
  simp

/-- The touch composition of a nonempty path is the composition with a single block exactly when
the bottom row is the only row of area `0`, that is, when the path touches the diagonal only at
its two ends. -/
theorem touchComposition_eq_single_iff (a : DyckArea n) (hn : 0 < n) :
    a.touchComposition = Composition.single n hn ↔ ∀ j, a j = 0 → j.val = 0 := by
  rw [Composition.eq_single_iff_length, length_touchComposition, Finset.card_eq_one]
  have h₀ : a ⟨0, hn⟩ = 0 := a.apply_eq_zero_of_val_eq_zero rfl
  constructor
  · rintro ⟨i, hi⟩ j hj
    have hj' : j ∈ (Finset.univ.filter fun j => a j = 0) := by simpa using hj
    have h₀' : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ.filter fun j => a j = 0) := by simpa using h₀
    rw [hi, Finset.mem_singleton] at hj' h₀'
    rw [hj', ← h₀']
  · intro h
    refine ⟨⟨0, hn⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simpa using h₀, fun j hj => ?_⟩⟩
    exact Fin.ext (h j (by simpa using hj))

/-- Row `j` of a Dyck word has area `0` exactly when the path visits the diagonal point `(j, j)`,
that is, some prefix of the word has `j` steps `U` and `j` steps `D`. -/
theorem ofDyckWord_eq_zero_iff (p : DyckWord) (hp : p.semilength = n) (j : Fin n) :
    ofDyckWord p hp j = 0 ↔
      ∃ i, (p.toList.take i).count U = j ∧ (p.toList.take i).count D = j := by
  obtain ⟨_, hc⟩ := idxOfNth_U p hp j
  constructor
  · intro h
    have := coarea_ofDyckWord p hp j
    rw [coarea_def, h] at this
    exact ⟨_, hc, this.symm.trans (Nat.sub_zero _)⟩
  · rintro ⟨i, hU, hD⟩
    -- The prefix of length `i` does not contain all `U` steps, so the path continues after it,
    -- and its next step is `U` because the path cannot go below the diagonal.
    have hi : i < p.toList.length := by
      by_contra! hi
      rw [take_of_length_le hi, ← DyckWord.semilength, hp] at hU
      exact absurd hU (Nat.ne_of_lt j.isLt).symm
    have hstep : p.toList[i] = U := by
      have h := p.count_D_le_count_U (i + 1)
      rw [take_add_one, getElem?_eq_getElem hi] at h
      cases hs : p.toList[i] with
      | U => rfl
      | D => simp [hs, hU, hD] at h
    have hidx : p.toList.idxOfNth U j = i := by
      rw [← hU, ← countBefore_eq_count_take]
      exact idxOfNth_countBefore_of_lt_length_of_beq (h := hi) (by simp [hstep])
    rw [ofDyckWord_apply, hidx, hD, Nat.sub_self]

/-- The boundaries of the touch composition of a Dyck word are exactly the diagonal points
`(k, k)` visited by the path, that is, the `k` for which some prefix of the word has `k` steps `U`
and `k` steps `D`. -/
theorem mem_touchComposition_boundaries_ofDyckWord (p : DyckWord) (hp : p.semilength = n)
    (k : Fin (n + 1)) :
    k ∈ (ofDyckWord p hp).touchComposition.boundaries ↔
      ∃ i, (p.toList.take i).count U = k ∧ (p.toList.take i).count D = k := by
  rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
  · rw [castSucc_mem_touchComposition_boundaries, ofDyckWord_eq_zero_iff, Fin.val_castSucc]
  · simp only [touchComposition_boundaries, Finset.mem_insert_self, true_iff, Fin.val_last]
    refine ⟨p.toList.length, ?_, ?_⟩ <;>
      rw [take_length, ← hp]
    · rw [DyckWord.semilength]
    · exact p.semilength_eq_count_D.symm

section

open Finset

variable (a : DyckArea n)

/-- The number of North steps before the first East step, zero on the empty path. -/
def initialRise : ℕ := #{j | a.coarea j = 0}

theorem initialRise_def : a.initialRise = #{j | a.coarea j = 0} := (rfl)

/-- The rows of the initial ascent are exactly those in column zero. -/
@[simp]
theorem lt_initialRise_iff (j : Fin n) : j.val < a.initialRise ↔ a.coarea j = 0 :=
  Fin.lt_card_filter_univ_iff_apply_of_imp _ fun _ _ h he =>
    Nat.eq_zero_of_le_zero ((a.coarea_monotone h).trans_eq he)

/-- For a path starting with `ℓ` North steps, replace these by `i + 1` North
steps, an East step and `ℓ - i` North steps. An index past `ℓ` is clamped to `ℓ`.
This gives the paths defining the transformed touch statistic. -/
def insertInitialPeak (i : ℕ) : DyckArea (n + 1) where
  toFun := Fin.cons 0 fun j => if j.val < min i a.initialRise then j.val + 1 else a j
  toFun_eq_zero' j hj := by rw [Fin.ext (b := 0) hj]; simp
  toFun_le_add_one' j k hjk := by
    cases k using Fin.cases with
    | zero => simp at hjk
    | succ k =>
      have h := a.apply_le k
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Fin.val_succ, Fin.cons_zero, Fin.cons_succ] at *
        split <;> omega
      | succ j =>
        simp only [Fin.val_succ, Fin.cons_succ] at *
        have := a.apply_le_apply_add_one (i := j) (j := k) (by omega)
        split_ifs <;> omega

@[simp]
theorem insertInitialPeak_apply_succ (i : ℕ) (j : Fin n) :
    a.insertInitialPeak i j.succ = if j.val < min i a.initialRise then j.val + 1 else a j := by
  simp only [insertInitialPeak, coe_mk, Fin.cons_succ]

/-- At the cut the new East step shifts the remaining North steps one column right. -/
@[simp]
theorem coarea_insertInitialPeak_succ (i : ℕ) (j : Fin n) :
    (a.insertInitialPeak i).coarea j.succ =
      if j.val < min i a.initialRise then 0 else a.coarea j + 1 := by
  rw [coarea_def, insertInitialPeak_apply_succ, Fin.val_succ]
  have := a.apply_add_coarea j
  split <;> omega

/-- The new first ascent ends immediately after the chosen cut. -/
@[simp]
theorem initialRise_insertInitialPeak (i : ℕ) :
    (a.insertInitialPeak i).initialRise = min i a.initialRise + 1 := by
  have h : a.initialRise ≤ n := by
    rw [initialRise_def]
    exact (card_filter_le _ _).trans (by simp)
  rw [initialRise_def, Fin.card_filter_univ_succ']
  simp only [coarea_insertInitialPeak_succ, ite_eq_left_iff, Nat.succ_ne_zero,
    imp_false, not_not, Fin.card_filter_val_lt, min_eq_right ((min_le_right _ _).trans h)]
  simp [coarea_def, add_comm]

/-- Label the vertical segments of the bounce path consecutively from zero. The segment
containing row `j` is one later than that containing the row just below the diagonal
at column `a.coarea j`, with the first column labelled zero. -/
def bounceLabel (j : Fin n) : ℕ :=
  if h : 0 < a.coarea j then
    bounceLabel ⟨a.coarea j - 1, by have := a.apply_add_coarea j; omega⟩ + 1
  else 0
termination_by j.val
decreasing_by have := a.apply_add_coarea j; omega

@[simp]
theorem bounceLabel_eq_zero {j : Fin n} (h : a.coarea j = 0) : a.bounceLabel j = 0 := by
  rw [bounceLabel, dite_eq_right (by omega)]

/-- The first bounce block consists of the initial ascent. -/
@[simp]
theorem bounceLabel_eq_zero_iff (j : Fin n) : a.bounceLabel j = 0 ↔ a.coarea j = 0 := by
  rw [bounceLabel]
  split <;> omega

@[simp]
theorem bounceLabel_zero [NeZero n] (a : DyckArea n) : a.bounceLabel 0 = 0 :=
  a.bounceLabel_eq_zero (by simp [coarea_def])

theorem bounceLabel_eq_succ {i j : Fin n} (h : a.coarea j = i.val + 1) :
    a.bounceLabel j = a.bounceLabel i + 1 := by
  rw [bounceLabel, dite_eq_left (by omega)]
  congr 2
  exact Fin.ext (by simp [h])

/-- The bounce statistic, summed over all rows. -/
def bounce : ℕ := ∑ j, a.bounceLabel j

theorem bounce_def : a.bounce = ∑ j, a.bounceLabel j := (rfl)

/-- Cells strictly above the diagonal and to the right of the path, indexed by
(column, row). -/
def areaCells : Finset (Fin n × Fin n) :=
  {c | a.coarea c.2 ≤ c.1.val ∧ c.1 < c.2}

@[simp]
theorem mem_areaCells {c : Fin n × Fin n} :
    c ∈ a.areaCells ↔ a.coarea c.2 ≤ c.1.val ∧ c.1 < c.2 := by
  simp [areaCells]

/-- The number of cells in a row is its area. -/
@[simp↓]
theorem card_filter_mem_areaCells (j : Fin n) :
    #{i | (i, j) ∈ a.areaCells} = a j := by
  simp only [mem_areaCells, Fin.lt_def, Fin.card_filter_le_val_lt, min_eq_right j.isLt.le,
    coarea_def, Nat.sub_sub_self (a.apply_le j)]

@[simp]
theorem card_areaCells : #a.areaCells = a.area := by
  rw [areaCells, Finset.card_filter, Fintype.sum_prod_type_right, area_def]
  refine sum_congr rfl fun j _ => ?_
  simpa only [mem_areaCells, Finset.card_filter] using a.card_filter_mem_areaCells j

end

end DyckArea

end TauCeti
