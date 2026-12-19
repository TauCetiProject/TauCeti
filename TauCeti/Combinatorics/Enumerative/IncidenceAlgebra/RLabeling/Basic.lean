/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.Grade
public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.Order.Grade
import TauCeti.Order.Chain

/-!
# R-labelings and flag vectors: definitions and basic results

Let `P` be a finite poset graded by `ℕ`, with bottom and top elements, and let `n` be the grade of
`⊤`. The **flag f-vector** `flagF P S` counts the chains of `P` whose set of grades is `S`, and
the **flag h-vector** is `flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`.

An **R-labeling** of `P` is a labeling `lab` of pairs of elements of `P` by integers such that
every interval `[s, t]` has exactly one saturated chain from `s` to `t` whose successive labels
weakly increase (`IsRLabeling P lab`). This module defines these notions, the unique increasing
chain of an interval, the anchors of a set of grades, and the nodes attached to a chain; the
refinement of a chain by an R-labeling and the R-labeling theorem itself are in
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Refine`.

## Main definitions

* `TauCeti.IsSatChain c`: consecutive entries of `c` are related by `⋖`.
* `TauCeti.chainLabels lab c`: the word of labels of consecutive entries of `c`.
* `TauCeti.flagF P S`, `TauCeti.flagH P S`: the flag f-vector and flag h-vector.
* `TauCeti.IsRLabeling P lab`: `lab` is an R-labeling of `P`.
* `TauCeti.numChainsWithDescents P lab S`: the number of maximal chains with descent set `S`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.14.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

/-- A finite sequence `c` is a **saturated chain** when each entry is covered by the next. -/
@[expose]
def IsSatChain {α : Type*} [LT α] {m : ℕ} (c : Fin (m + 1) → α) : Prop :=
  ∀ i : Fin m, c i.castSucc ⋖ c i.succ

/-- The **label word** of a finite sequence `c`, for a labeling `lab` of pairs: its `i`-th letter
is the label of the pair of consecutive entries `(c i, c (i + 1))`. -/
@[expose]
def chainLabels {α L : Type*} {m : ℕ} (lab : α → α → L) (c : Fin (m + 1) → α) : Fin m → L :=
  fun i => lab (c i.castSucc) (c i.succ)

@[simp]
theorem chainLabels_apply {α L : Type*} {m : ℕ} (lab : α → α → L) (c : Fin (m + 1) → α)
    (i : Fin m) : chainLabels lab c i = lab (c i.castSucc) (c i.succ) := rfl

section FlagVectors

variable (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P] [LocallyFiniteOrder P]
  [BoundedOrder P] [GradeMinOrder ℕ P]

/-- The **flag f-vector** of `P`: `flagF P S` is the number of chains of `P` whose set of grades
is `S`. -/
noncomputable def flagF (S : Finset ℕ) : ℕ :=
  Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S}

/-- The **flag h-vector** of `P`: `flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`. -/
noncomputable def flagH (S : Finset ℕ) : ℤ :=
  ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (flagF P T : ℤ)

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
theorem flagH_def (S : Finset ℕ) :
    flagH P S = ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (flagF P T : ℤ) := by rw [flagH]

/-- An **R-labeling** of `P`: a labeling `lab` of pairs of elements by integers such that every
interval `[s, t]` has exactly one saturated chain `s = c₀ ⋖ c₁ ⋖ ⋯ ⋖ c_ℓ = t` whose labels
`lab (c₀, c₁), …, lab (c_(ℓ-1), c_ℓ)` weakly increase. -/
@[expose]
def IsRLabeling (lab : P → P → ℤ) : Prop :=
  ∀ s t : P, s ≤ t → ∃! c : Fin (grade ℕ t - grade ℕ s + 1) → P,
    c 0 = s ∧ c (Fin.last _) = t ∧ IsSatChain c ∧ Monotone (chainLabels lab c)

/-- The number of maximal chains `⊥ = c₀ ⋖ c₁ ⋖ ⋯ ⋖ cₙ = ⊤` of `P` whose label word
`lab (c₀, c₁), …, lab (c_(n-1), cₙ)` has descent set `S`, where descents are counted from `1`:
the zero-based descent `i` of `TauCeti.descentSet` contributes the position `i + 1`. -/
noncomputable def numChainsWithDescents (lab : P → P → ℤ) (S : Finset ℕ) : ℕ :=
  Nat.card {c : Fin (grade ℕ (⊤ : P) + 1) → P // c 0 = ⊥ ∧ c (Fin.last _) = ⊤ ∧
    IsSatChain c ∧ (descentSet (chainLabels lab c)).image (· + 1) = S}

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] in
/-- `numChainsWithDescents P lab S` counts maximal chains with shifted descent set `S`. -/
theorem numChainsWithDescents_eq_natCard (lab : P → P → ℤ) (S : Finset ℕ) :
    numChainsWithDescents P lab S =
      Nat.card {c : Fin (grade ℕ (⊤ : P) + 1) → P //
        c 0 = ⊥ ∧ c (Fin.last _) = ⊤ ∧ IsSatChain c ∧
          (descentSet (chainLabels lab c)).image (· + 1) = S} := by rw [numChainsWithDescents]

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The flag f-vector counts the chains whose set of grades is `S`. -/
theorem flagF_eq_natCard (S : Finset ℕ) :
    flagF P S = Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S} := by
  rw [flagF]

end FlagVectors

/-! ### Saturated chains and grades -/

/-- The grade strictly increases along a saturated chain. -/
theorem IsSatChain.strictMono {α : Type*} [PartialOrder α] {m : ℕ} {c : Fin (m + 1) → α}
    (hc : IsSatChain c) : StrictMono c :=
  Fin.strictMono_iff_lt_succ.2 fun i => (hc i).lt

/-- In an `ℕ`-graded order, the grade increases by one at each step of a saturated chain. -/
theorem IsSatChain.grade_apply {α : Type*} [PartialOrder α] [GradeOrder ℕ α] {m : ℕ}
    {c : Fin (m + 1) → α} (hc : IsSatChain c) (i : Fin (m + 1)) :
    grade ℕ (c i) = grade ℕ (c 0) + i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h : grade ℕ (c i.succ) = grade ℕ (c i.castSucc) + 1 := (hc i).grade_eq_add_one
    rw [h, ih]
    simp [Nat.add_assoc]

/-- A saturated chain is monotone. -/
theorem IsSatChain.monotone {α : Type*} [PartialOrder α] {m : ℕ} {c : Fin (m + 1) → α}
    (hc : IsSatChain c) : Monotone c :=
  hc.strictMono.monotone

/-! ### The increasing chain of an interval -/

namespace RLabeling

section RLabeling

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [LocallyFiniteOrder P]
  [BoundedOrder P] [GradeMinOrder ℕ P] {lab : P → P → ℤ}

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The unique saturated chain from `s` to `t` with weakly increasing labels, for an
R-labeling `lab` and `s ≤ t`. -/
noncomputable def rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    Fin (grade ℕ t - grade ℕ s + 1) → P :=
  (hlab s t hst).choose

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of `[s, t]` starts at `s`. -/
theorem rChain_zero (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    rChain hlab hst 0 = s :=
  (hlab s t hst).choose_spec.1.1

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of `[s, t]` ends at `t`. -/
theorem rChain_last (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    rChain hlab hst (Fin.last _) = t :=
  (hlab s t hst).choose_spec.1.2.1

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of an interval is a saturated chain. -/
theorem isSatChain_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    IsSatChain (rChain hlab hst) :=
  (hlab s t hst).choose_spec.1.2.2.1

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The labels of the increasing chain of an interval weakly increase. -/
theorem monotone_chainLabels_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    Monotone (chainLabels lab (rChain hlab hst)) :=
  (hlab s t hst).choose_spec.1.2.2.2

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- Uniqueness of the increasing chain of an interval. -/
theorem eq_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t)
    {c : Fin (grade ℕ t - grade ℕ s + 1) → P} (h0 : c 0 = s) (h1 : c (Fin.last _) = t)
    (hc : IsSatChain c) (hm : Monotone (chainLabels lab c)) : c = rChain hlab hst :=
  (hlab s t hst).choose_spec.2 c ⟨h0, h1, hc, hm⟩

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The grade of the `i`-th entry of the increasing chain from `s` to `t` is
`grade s + i`. -/
theorem grade_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t)
    (i : Fin (grade ℕ t - grade ℕ s + 1)) :
    grade ℕ (rChain hlab hst i) = grade ℕ s + i := by
  rw [(isSatChain_rChain hlab hst).grade_apply, rChain_zero]

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of the interval `[s, t]`, indexed by natural numbers: its value at `i`
for `i` at most the length of the interval, and `t` afterwards. -/
noncomputable def rChainNat (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) (i : ℕ) : P :=
  if h : i < grade ℕ t - grade ℕ s + 1 then rChain hlab hst ⟨i, h⟩ else t

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- For an index within the interval, `rChainNat` is the corresponding entry of `rChain`. -/
theorem rChainNat_eq_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t)
    {i : ℕ} (hi : i < grade ℕ t - grade ℕ s + 1) :
    rChainNat hlab hst i = rChain hlab hst ⟨i, hi⟩ :=
  dite_eq_left hi

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The grade of the `i`-th entry of the increasing chain of `[s, t]` is `grade s + i`, for `i`
within the interval. -/
theorem grade_rChainNat (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t)
    {i : ℕ} (hi : i ≤ grade ℕ t - grade ℕ s) :
    grade ℕ (rChainNat hlab hst i) = grade ℕ s + i := by
  rw [rChainNat_eq_rChain hlab hst (Nat.lt_succ_of_le hi), grade_rChain]

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- Consecutive entries of the increasing chain of an interval are covers. -/
theorem rChainNat_covBy (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) {i : ℕ}
    (hi : i < grade ℕ t - grade ℕ s) :
    rChainNat hlab hst i ⋖ rChainNat hlab hst (i + 1) := by
  rw [rChainNat_eq_rChain hlab hst (by omega), rChainNat_eq_rChain hlab hst (by omega)]
  exact (isSatChain_rChain hlab hst) ⟨i, hi⟩

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of `[s, t]` starts at `s`. -/
theorem rChainNat_zero (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    rChainNat hlab hst 0 = s := by
  have h := rChain_zero hlab hst
  rw [rChainNat_eq_rChain hlab hst (Nat.succ_pos _)]
  exact h

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of `[s, t]` reaches `t` at the last index. -/
theorem rChainNat_length (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    rChainNat hlab hst (grade ℕ t - grade ℕ s) = t := by
  have h := rChain_last hlab hst
  rw [rChainNat_eq_rChain hlab hst (Nat.lt_succ_self _)]
  exact h

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The labels of the increasing chain of an interval weakly increase along its indices. -/
theorem rChainNat_label_le (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) {i j : ℕ}
    (hij : i ≤ j) (hj : j < grade ℕ t - grade ℕ s) :
    lab (rChainNat hlab hst i) (rChainNat hlab hst (i + 1)) ≤
      lab (rChainNat hlab hst j) (rChainNat hlab hst (j + 1)) := by
  rw [rChainNat_eq_rChain hlab hst (by omega), rChainNat_eq_rChain hlab hst (by omega),
    rChainNat_eq_rChain hlab hst (by omega), rChainNat_eq_rChain hlab hst (by omega)]
  exact monotone_chainLabels_rChain hlab hst (a := ⟨i, by omega⟩) (b := ⟨j, hj⟩) hij

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- `rChainNat` depends only on the endpoints and the index. -/
theorem rChainNat_congr (hlab : IsRLabeling P lab) {s₁ t₁ s₂ t₂ : P} (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hs : s₁ = s₂) (ht : t₁ = t₂) {i j : ℕ} (hij : i = j) :
    rChainNat hlab h₁ i = rChainNat hlab h₂ j := by
  subst hs ht hij
  rfl

end RLabeling

/-! ### Anchors -/

/-- The **anchors** of a set `T` of grades in a poset of rank `n`: `T` together with `0` and
`n`. -/
def anchors (n : ℕ) (T : Finset ℕ) : Finset ℕ := insert 0 (insert n T)

@[simp]
theorem mem_anchors {n : ℕ} {T : Finset ℕ} {a : ℕ} :
    a ∈ anchors n T ↔ a = 0 ∨ a = n ∨ a ∈ T := by
  simp [anchors]

theorem zero_mem_anchors (n : ℕ) (T : Finset ℕ) : 0 ∈ anchors n T := mem_insert_self _ _

theorem right_mem_anchors (n : ℕ) (T : Finset ℕ) : n ∈ anchors n T :=
  mem_insert_of_mem (mem_insert_self _ _)

theorem mem_anchors_of_mem {n : ℕ} {T : Finset ℕ} {a : ℕ} (ha : a ∈ T) : a ∈ anchors n T :=
  mem_insert_of_mem (mem_insert_of_mem ha)

theorem le_of_mem_anchors {n : ℕ} {T : Finset ℕ} (hT : T ⊆ Ioo 0 n) {a : ℕ}
    (ha : a ∈ anchors n T) : a ≤ n := by
  rcases mem_insert.1 ha with rfl | ha
  · exact Nat.zero_le _
  rcases mem_insert.1 ha with rfl | ha
  · exact le_rfl
  · exact (mem_Ioo.1 (hT ha)).2.le

/-- The greatest anchor at most `k`. -/
def loAnchor (n : ℕ) (T : Finset ℕ) (k : ℕ) : ℕ := ((anchors n T).filter (· ≤ k)).max' ⟨0,
  mem_filter.2 ⟨zero_mem_anchors n T, Nat.zero_le _⟩⟩

/-- The least anchor at least `k`: the minimum of the anchors `≥ k` when there is one, and
`n` otherwise. -/
def hiAnchor (n : ℕ) (T : Finset ℕ) (k : ℕ) : ℕ :=
  if h : ((anchors n T).filter (k ≤ ·)).Nonempty then ((anchors n T).filter (k ≤ ·)).min' h
  else n

theorem loAnchor_mem (n : ℕ) (T : Finset ℕ) (k : ℕ) : loAnchor n T k ∈ anchors n T :=
  (mem_filter.1 (max'_mem _ _)).1

theorem loAnchor_le (n : ℕ) (T : Finset ℕ) (k : ℕ) : loAnchor n T k ≤ k :=
  (mem_filter.1 (max'_mem ((anchors n T).filter (· ≤ k)) _)).2

theorem le_loAnchor {n : ℕ} {T : Finset ℕ} {k a : ℕ} (ha : a ∈ anchors n T) (hak : a ≤ k) :
    a ≤ loAnchor n T k :=
  le_max' _ _ (mem_filter.2 ⟨ha, hak⟩)

theorem hiAnchor_eq (n : ℕ) (T : Finset ℕ) {k : ℕ} (hk : k ≤ n) :
    hiAnchor n T k = ((anchors n T).filter (k ≤ ·)).min'
      ⟨n, mem_filter.2 ⟨right_mem_anchors n T, hk⟩⟩ :=
  dite_eq_left _

theorem hiAnchor_mem (n : ℕ) (T : Finset ℕ) {k : ℕ} (hk : k ≤ n) :
    hiAnchor n T k ∈ anchors n T := by
  rw [hiAnchor_eq n T hk]
  exact (mem_filter.1 (min'_mem _ _)).1

theorem le_hiAnchor (n : ℕ) (T : Finset ℕ) {k : ℕ} (hk : k ≤ n) : k ≤ hiAnchor n T k := by
  rw [hiAnchor_eq n T hk]
  exact (mem_filter.1 (min'_mem _ _)).2

theorem hiAnchor_le {n : ℕ} {T : Finset ℕ} {k a : ℕ} (hk : k ≤ n) (ha : a ∈ anchors n T)
    (hka : k ≤ a) : hiAnchor n T k ≤ a := by
  rw [hiAnchor_eq n T hk]
  exact min'_le _ _ (mem_filter.2 ⟨ha, hka⟩)

theorem hiAnchor_le_self (n : ℕ) (T : Finset ℕ) {k : ℕ} (hk : k ≤ n) : hiAnchor n T k ≤ n :=
  hiAnchor_le hk (right_mem_anchors n T) hk

/-- An anchor is its own lower anchor. -/
theorem loAnchor_eq_self {n : ℕ} {T : Finset ℕ} {k : ℕ} (hk : k ∈ anchors n T) :
    loAnchor n T k = k :=
  le_antisymm (loAnchor_le n T k) (le_loAnchor hk le_rfl)

/-- An anchor is its own upper anchor. -/
theorem hiAnchor_eq_self {n : ℕ} {T : Finset ℕ} {k : ℕ} (hkn : k ≤ n) (hk : k ∈ anchors n T) :
    hiAnchor n T k = k :=
  le_antisymm (hiAnchor_le hkn hk le_rfl) (le_hiAnchor n T hkn)

/-- No anchor lies strictly between `k` and the next anchor above it. -/
theorem hiAnchor_eq_hiAnchor_of_le {n : ℕ} {T : Finset ℕ} {k l : ℕ} (hkl : k ≤ l)
    (hl : l ≤ hiAnchor n T k) (hln : l ≤ n) : hiAnchor n T l = hiAnchor n T k := by
  refine le_antisymm (hiAnchor_le hln (hiAnchor_mem n T (hkl.trans hln)) hl) ?_
  exact hiAnchor_le (hkl.trans hln) (hiAnchor_mem n T hln) (hkl.trans (le_hiAnchor n T hln))

/-- No anchor lies strictly between the previous anchor below `l` and `l`. -/
theorem loAnchor_eq_loAnchor_of_le {n : ℕ} {T : Finset ℕ} {k l : ℕ} (hkl : loAnchor n T l ≤ k)
    (hkl' : k ≤ l) : loAnchor n T k = loAnchor n T l := by
  refine le_antisymm (le_loAnchor (loAnchor_mem n T k) ((loAnchor_le n T k).trans hkl')) ?_
  exact le_loAnchor (loAnchor_mem n T l) hkl

/-- Stepping up from `k` to `k + 1` strictly below the next anchor does not change the lower
anchor. -/
theorem loAnchor_succ {n : ℕ} {T : Finset ℕ} {k : ℕ} (hkn : k + 1 ≤ n)
    (hk : k + 1 < hiAnchor n T k) :
    loAnchor n T (k + 1) = loAnchor n T k := by
  refine le_antisymm ?_ (le_loAnchor (loAnchor_mem n T k)
    ((loAnchor_le n T k).trans (Nat.le_succ k)))
  have hle := loAnchor_le n T (k + 1)
  have : loAnchor n T (k + 1) ≤ k := by
    by_contra h'
    have h1 : k + 1 ≤ loAnchor n T (k + 1) := by omega
    have h3 : hiAnchor n T (k + 1) = hiAnchor n T k :=
      hiAnchor_eq_hiAnchor_of_le (Nat.le_succ k) hk.le hkn
    have h2 := hiAnchor_le (n := n) (T := T) (k := k + 1) hkn (loAnchor_mem n T (k + 1)) h1
    omega
  exact le_loAnchor (loAnchor_mem n T (k + 1)) this

theorem loAnchor_zero (n : ℕ) (T : Finset ℕ) : loAnchor n T 0 = 0 :=
  loAnchor_eq_self (zero_mem_anchors n T)

theorem hiAnchor_right (n : ℕ) (T : Finset ℕ) : hiAnchor n T n = n :=
  hiAnchor_eq_self le_rfl (right_mem_anchors n T)

/-! ### Refining a chain to a maximal chain -/

section Refine

variable {P : Type*} [PartialOrder P]
  [BoundedOrder P] [GradeMinOrder ℕ P] {lab : P → P → ℤ}

/-- The element of grade `a` attached to a chain `C`: `⊥` if `a = 0`, the element of `C` of grade
`a` if there is one, and `⊤` otherwise. -/
noncomputable def chainNode (C : Finset P) (a : ℕ) : P :=
  if a = 0 then ⊥ else if h : ∃ x ∈ C, grade ℕ x = a then h.choose else ⊤

@[simp]
theorem chainNode_zero (C : Finset P) : chainNode C 0 = ⊥ := by
  rw [chainNode, ite_eq_left rfl]

/-- The nodes attached to a chain lie in the chain together with `⊥` and `⊤`. -/
theorem chainNode_mem_or (C : Finset P) (a : ℕ) :
    chainNode C a = ⊥ ∨ chainNode C a = ⊤ ∨ chainNode C a ∈ C := by
  rw [chainNode]
  split_ifs with h0 h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h.choose_spec.1)
  · exact Or.inr (Or.inl rfl)

theorem chainNode_of_mem {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {x : P} (hx : x ∈ C)
    (hx0 : grade ℕ x ≠ 0) : chainNode C (grade ℕ x) = x := by
  have h : ∃ y ∈ C, grade ℕ y = grade ℕ x := ⟨x, hx, rfl⟩
  rw [chainNode, ite_eq_right hx0, dite_eq_left h]
  obtain ⟨hyC, hy⟩ := h.choose_spec
  exact (hC.injOn_of_strictMonoOn (grade_strictMono.strictMonoOn _)) hyC hx hy

theorem chainNode_grade_top {C : Finset P} (hC : ∀ x ∈ C, grade ℕ x ≠ grade ℕ (⊤ : P))
    (hn : grade ℕ (⊤ : P) ≠ 0) : chainNode C (grade ℕ (⊤ : P)) = ⊤ := by
  rw [chainNode, ite_eq_right hn, dite_eq_right]
  rintro ⟨x, hx, h⟩
  exact hC x hx h

/-- The node of the top grade is `⊤`. -/
theorem chainNode_top (C : Finset P) {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    (hCT : C.image (grade ℕ) = T) : chainNode C (grade ℕ (⊤ : P)) = ⊤ := by
  by_cases hn : grade ℕ (⊤ : P) = 0
  · rw [hn, chainNode_zero]
    exact bot_le.eq_of_not_lt fun hlt => (grade_strictMono (𝕆 := ℕ) hlt).ne (by simp [hn])
  · refine chainNode_grade_top (fun x hx h => ?_) hn
    have := hT (hCT ▸ mem_image_of_mem (grade ℕ) hx)
    rw [h] at this
    exact (mem_Ioo.1 this).2.ne rfl

/-- The grade of the node of an anchor, for a chain whose grades lie in `T ⊆ {1, …, n - 1}`. -/
theorem grade_chainNode {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    (hCT : C.image (grade ℕ) = T) {a : ℕ} (ha : a ∈ anchors (grade ℕ (⊤ : P)) T) :
    grade ℕ (chainNode C a) = a := by
  rcases mem_insert.1 ha with rfl | ha
  · rw [chainNode_zero, grade_bot]; rfl
  rcases mem_insert.1 ha with rfl | ha
  · rw [chainNode_top C hT hCT]
  · have hx : ∃ x ∈ C, grade ℕ x = a := by
      rw [← hCT] at ha
      exact mem_image.1 ha
    obtain ⟨x, hxC, rfl⟩ := hx
    have hx0 : grade ℕ x ≠ 0 := (mem_Ioo.1 (hT (hCT ▸ mem_image_of_mem _ hxC))).1.ne'
    rw [chainNode_of_mem hC hxC hx0]

end Refine

end RLabeling

end TauCeti
