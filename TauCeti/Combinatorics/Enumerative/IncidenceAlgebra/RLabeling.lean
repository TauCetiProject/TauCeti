/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.Grade
public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.Order.Grade

/-!
# R-labelings, flag h-vectors and chains with decreasing labels

Let `P` be a finite poset graded by `ℕ`, with bottom and top elements, and let `n` be the grade of
`⊤`. The **flag f-vector** `flagF P S` counts the chains of `P` whose set of grades is `S`, and
the **flag h-vector** is `flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`.

An **R-labeling** of `P` is a labeling `lab` of pairs of elements of `P` by integers such that
every interval `[s, t]` has exactly one saturated chain from `s` to `t` whose successive labels
weakly increase (`IsRLabeling P lab`). For a maximal chain `⊥ = c₀ ⋖ c₁ ⋖ ⋯ ⋖ cₙ = ⊤`, the label
word `lab (c₀, c₁), …, lab (cₙ₋₁, cₙ)` has a descent set, a subset of `{0, …, n - 2}` in the
zero-based indexing of `TauCeti.descentSet`; `numChainsWithDescents P lab S` counts the maximal
chains whose descents `i` (zero-based) have `i + 1 ∈ S`.

The main results are the R-labeling theorem: for an R-labeling and `S ⊆ {1, …, n - 1}`,
`flagH P S` is the number of maximal chains whose label word has (shifted) descent set `S`
(`flagH_eq_numChainsWithDescents`); and its consequence that `(-1)^n * μ(⊥, ⊤)` is the number of
maximal chains with descent set `{1, …, n - 1}` (`neg_one_pow_mul_mu_eq_numChainsWithDescents`),
which for `n ≥ 1` are the maximal chains with strictly decreasing labels.

## Main definitions

* `TauCeti.IsSatChain c`: consecutive entries of `c` are related by `⋖`.
* `TauCeti.chainLabels lab c`: the word of labels of consecutive entries of `c`.
* `TauCeti.flagF P S`, `TauCeti.flagH P S`: the flag f-vector and flag h-vector.
* `TauCeti.IsRLabeling P lab`: `lab` is an R-labeling of `P`.
* `TauCeti.numChainsWithDescents P lab S`: the number of maximal chains with descent set `S`.

## Main results

* `TauCeti.flagH_eq_numChainsWithDescents`: the R-labeling theorem.
* `TauCeti.neg_one_pow_mul_mu_eq_numChainsWithDescents`: `(-1)^n * μ(⊥, ⊤)` counts the maximal
  chains with strictly decreasing labels.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.14.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

/-- A finite sequence `c` is a **saturated chain** when each entry is covered by the next. -/
def IsSatChain {α : Type*} [LT α] {m : ℕ} (c : Fin (m + 1) → α) : Prop :=
  ∀ i : Fin m, c i.castSucc ⋖ c i.succ

/-- The **label word** of a finite sequence `c`, for a labeling `lab` of pairs: its `i`-th letter
is the label of the pair of consecutive entries `(c i, c (i + 1))`. -/
def chainLabels {α L : Type*} {m : ℕ} (lab : α → α → L) (c : Fin (m + 1) → α) : Fin m → L :=
  fun i => lab (c i.castSucc) (c i.succ)

section FlagVectors

variable (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P] [LocallyFiniteOrder P]
  [BoundedOrder P] [GradeMinOrder ℕ P]

/-- The **flag f-vector** of `P`: `flagF P S` is the number of chains of `P` whose set of grades
is `S`. -/
@[expose]
noncomputable def flagF (S : Finset ℕ) : ℕ :=
  Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S}

/-- The **flag h-vector** of `P`: `flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`. -/
@[expose]
noncomputable def flagH (S : Finset ℕ) : ℤ :=
  ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (flagF P T : ℤ)

/-- An **R-labeling** of `P`: a labeling `lab` of pairs of elements by integers such that every
interval `[s, t]` has exactly one saturated chain `s = c₀ ⋖ c₁ ⋖ ⋯ ⋖ c_ℓ = t` whose labels
`lab (c₀, c₁), …, lab (c_(ℓ-1), c_ℓ)` weakly increase. -/
def IsRLabeling (lab : P → P → ℤ) : Prop :=
  ∀ s t : P, s ≤ t → ∃! c : Fin (grade ℕ t - grade ℕ s + 1) → P,
    c 0 = s ∧ c (Fin.last _) = t ∧ IsSatChain c ∧ Monotone (chainLabels lab c)

/-- The number of maximal chains `⊥ = c₀ ⋖ c₁ ⋖ ⋯ ⋖ cₙ = ⊤` of `P` whose label word
`lab (c₀, c₁), …, lab (c_(n-1), cₙ)` has descent set `S`, where descents are counted from `1`:
the zero-based descent `i` of `TauCeti.descentSet` contributes the position `i + 1`. -/
noncomputable def numChainsWithDescents (lab : P → P → ℤ) (S : Finset ℕ) : ℕ :=
  Nat.card {c : Fin (grade ℕ (⊤ : P) + 1) → P // c 0 = ⊥ ∧ c (Fin.last _) = ⊤ ∧
    IsSatChain c ∧ (descentSet (chainLabels lab c)).image (· + 1) = S}

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The flag f-vector counts the chains whose set of grades is `S`. -/
theorem flagF_eq_natCard (S : Finset ℕ) :
    flagF P S = Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S} :=
  rfl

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
/-- The increasing chain of \`[s, t]\` starts at \`s\`. -/
theorem rChain_zero (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    rChain hlab hst 0 = s :=
  (hlab s t hst).choose_spec.1.1

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of \`[s, t]\` ends at \`t\`. -/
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
  refine le_antisymm ?_ (le_loAnchor (loAnchor_mem n T k) ((loAnchor_le n T k).trans (Nat.le_succ k)))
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

/-- The grade of every element is at most the grade of `⊤`. -/
theorem grade_le_grade_top (x : P) : grade ℕ x ≤ grade ℕ (⊤ : P) :=
  grade_mono le_top

/-- The element of grade `a` attached to a chain `C`: `⊥` if `a = 0`, the element of `C` of grade
`a` if there is one, and `⊤` otherwise. -/
noncomputable def chainNode (C : Finset P) (a : ℕ) : P :=
  if a = 0 then ⊥ else if h : ∃ x ∈ C, grade ℕ x = a then h.choose else ⊤

theorem chainNode_zero (C : Finset P) : chainNode C 0 = ⊥ := by
  rw [chainNode, ite_eq_left rfl]

omit [BoundedOrder P] in
/-- In a chain, two elements of the same grade are equal. -/
theorem eq_of_grade_eq_of_le {x y : P} (hxy : x ≤ y) (h : grade ℕ x = grade ℕ y) : x = y := by
  refine hxy.eq_of_not_lt fun hlt => ?_
  exact absurd ((grade_strictMono (𝕆 := ℕ)) hlt) (by rw [h]; exact lt_irrefl _)

theorem chainNode_of_mem {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {x : P} (hx : x ∈ C)
    (hx0 : grade ℕ x ≠ 0) : chainNode C (grade ℕ x) = x := by
  have h : ∃ y ∈ C, grade ℕ y = grade ℕ x := ⟨x, hx, rfl⟩
  rw [chainNode, ite_eq_right hx0, dite_eq_left h]
  obtain ⟨hyC, hy⟩ := h.choose_spec
  by_cases hyx : h.choose = x
  · exact hyx
  rcases hC hyC hx hyx with hle | hle
  · exact eq_of_grade_eq_of_le hle hy
  · exact (eq_of_grade_eq_of_le hle hy.symm).symm

theorem chainNode_grade_top {C : Finset P} (hC : ∀ x ∈ C, grade ℕ x ≠ grade ℕ (⊤ : P))
    (hn : grade ℕ (⊤ : P) ≠ 0) : chainNode C (grade ℕ (⊤ : P)) = ⊤ := by
  rw [chainNode, ite_eq_right hn, dite_eq_right]
  rintro ⟨x, hx, h⟩
  exact hC x hx h

/-- The grade of the node of an anchor, for a chain whose grades lie in `T ⊆ {1, …, n - 1}`. -/
theorem grade_chainNode {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    (hCT : C.image (grade ℕ) = T) {a : ℕ} (ha : a ∈ anchors (grade ℕ (⊤ : P)) T) :
    grade ℕ (chainNode C a) = a := by
  rcases mem_insert.1 ha with rfl | ha
  · rw [chainNode_zero, grade_bot]; rfl
  rcases mem_insert.1 ha with rfl | ha
  · by_cases hn : grade ℕ (⊤ : P) = 0
    · rw [hn, chainNode_zero, grade_bot]; rfl
    · rw [chainNode_grade_top (fun x hx h => ?_) hn]
      have := hT (hCT ▸ mem_image_of_mem (grade ℕ) hx)
      rw [h] at this
      exact (mem_Ioo.1 this).2.ne rfl
  · have hx : ∃ x ∈ C, grade ℕ x = a := by
      rw [← hCT] at ha
      exact mem_image.1 ha
    obtain ⟨x, hxC, rfl⟩ := hx
    have hx0 : grade ℕ x ≠ 0 := (mem_Ioo.1 (hT (hCT ▸ mem_image_of_mem _ hxC))).1.ne'
    rw [chainNode_of_mem hC hxC hx0]

end Refine

section RefineChain

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeMinOrder ℕ P]
  {lab : P → P → ℤ}

/-- The nodes attached to a chain lie in the chain together with `⊥` and `⊤`. -/
theorem chainNode_mem_or (C : Finset P) (a : ℕ) :
    chainNode C a = ⊥ ∨ chainNode C a = ⊤ ∨ chainNode C a ∈ C := by
  rw [chainNode]
  split_ifs with h0 h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h.choose_spec.1)
  · exact Or.inr (Or.inl rfl)

/-- Two nodes attached to a chain are comparable. -/
theorem chainNode_comparable {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) (a b : ℕ) :
    chainNode C a ≤ chainNode C b ∨ chainNode C b ≤ chainNode C a := by
  have key : ∀ x : P, x = ⊥ ∨ x = ⊤ ∨ x ∈ C → ∀ y : P, y = ⊥ ∨ y = ⊤ ∨ y ∈ C →
      x ≤ y ∨ y ≤ x := by
    rintro x (rfl | rfl | hx) y (rfl | rfl | hy)
    · exact Or.inl le_rfl
    · exact Or.inl bot_le
    · exact Or.inl bot_le
    · exact Or.inr bot_le
    · exact Or.inl le_rfl
    · exact Or.inr le_top
    · exact Or.inr bot_le
    · exact Or.inl le_top
    · by_cases hxy : x = y
      · exact Or.inl hxy.le
      · exact hC hx hy hxy
  exact key _ (chainNode_mem_or C a) _ (chainNode_mem_or C b)

/-- For a chain `C` whose grades are `T`, and anchors `a ≤ b`, the node of `a` is below the node
of `b`. -/
theorem chainNode_le_chainNode {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) {a b : ℕ}
    (ha : a ∈ anchors (grade ℕ (⊤ : P)) T) (hb : b ∈ anchors (grade ℕ (⊤ : P)) T) (hab : a ≤ b) :
    chainNode C a ≤ chainNode C b := by
  have hga := grade_chainNode hC hT hCT ha
  have hgb := grade_chainNode hC hT hCT hb
  rcases chainNode_comparable hC a b with h | h
  · exact h
  · have : chainNode C b = chainNode C a :=
      eq_of_grade_eq_of_le h (by rw [hga, hgb]; exact le_antisymm (by rw [← hgb, ← hga]; exact grade_mono h) hab)
    exact this.ge

/-- The node of the lower anchor of `k` is below the node of the upper anchor of `k`. -/
theorem chainNode_lo_le_hi {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) {k : ℕ}
    (hk : k ≤ grade ℕ (⊤ : P)) :
    chainNode C (loAnchor (grade ℕ (⊤ : P)) T k) ≤ chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k) :=
  chainNode_le_chainNode hC hT hCT (loAnchor_mem _ _ _) (hiAnchor_mem _ _ hk)
    ((loAnchor_le _ _ _).trans (le_hiAnchor _ _ hk))

/-- The index of grade `k` inside the segment between its surrounding anchors is a valid
position of the increasing chain of that segment. -/
theorem sub_loAnchor_lt {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) {k : ℕ}
    (hk : k ≤ grade ℕ (⊤ : P)) :
    k - loAnchor (grade ℕ (⊤ : P)) T k <
      grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k)) -
        grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T k)) + 1 := by
  have h1 := loAnchor_le (grade ℕ (⊤ : P)) T k
  have h2 := grade_chainNode hC hT hCT (loAnchor_mem (grade ℕ (⊤ : P)) T k)
  have h3 := grade_chainNode hC hT hCT (hiAnchor_mem (grade ℕ (⊤ : P)) T hk)
  have h4 := le_hiAnchor (grade ℕ (⊤ : P)) T hk
  omega

/-- The maximal chain refining the chain `C` with grade set `T`: at grade `k` it takes the value
of the increasing chain of the interval between the nodes of the anchors surrounding `k`. -/
noncomputable def refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    (k : Fin (grade ℕ (⊤ : P) + 1)) : P :=
  rChainNat hlab (chainNode_lo_le_hi hC hT hCT (Nat.lt_succ_iff.1 k.isLt))
    (k - loAnchor (grade ℕ (⊤ : P)) T k)

/-- The grade of the refinement at position `k` is `k`. -/
theorem grade_refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    (k : Fin (grade ℕ (⊤ : P) + 1)) : grade ℕ (refineChain hlab hC hT hCT k) = k := by
  have hk := Nat.lt_succ_iff.1 k.isLt
  have hle : (k : ℕ) - loAnchor (grade ℕ (⊤ : P)) T k ≤
      grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k)) -
        grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T k)) :=
    Nat.lt_succ_iff.1 (sub_loAnchor_lt hC hT hCT hk)
  rw [refineChain, grade_rChainNat hlab _ hle, grade_chainNode hC hT hCT (loAnchor_mem _ _ _)]
  have := loAnchor_le (grade ℕ (⊤ : P)) T k
  omega

/-- If `k` is not an anchor then the anchor above `k` is at least `k + 1`. -/
theorem lt_hiAnchor_of_notMem {n : ℕ} {T : Finset ℕ} {k : ℕ} (hk : k ≤ n)
    (h : k ∉ anchors n T) : k < hiAnchor n T k :=
  lt_of_le_of_ne (le_hiAnchor n T hk) fun he => h (he ▸ hiAnchor_mem n T hk)

/-- If `k` is an anchor then the anchor below `k + 1` is `k` or `k + 1`. -/
theorem loAnchor_succ_of_anchor {n : ℕ} {T : Finset ℕ} {k : ℕ} (hk : k ∈ anchors n T) :
    loAnchor n T (k + 1) = k ∨ loAnchor n T (k + 1) = k + 1 := by
  have h1 : k ≤ loAnchor n T (k + 1) := le_loAnchor hk (Nat.le_succ k)
  have h2 := loAnchor_le n T (k + 1)
  omega

/-- The node of the top grade is `⊤`. -/
theorem chainNode_top (C : Finset P) {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    (hCT : C.image (grade ℕ) = T) : chainNode C (grade ℕ (⊤ : P)) = ⊤ := by
  by_cases hn : grade ℕ (⊤ : P) = 0
  · rw [hn, chainNode_zero]
    refine eq_of_grade_eq_of_le bot_le ?_
    rw [grade_bot]
    exact hn.symm
  · refine chainNode_grade_top (fun x hx h => ?_) hn
    have := hT (hCT ▸ mem_image_of_mem (grade ℕ) hx)
    rw [h] at this
    exact (mem_Ioo.1 this).2.ne rfl

/-- The refinement starts at `⊥`. -/
theorem refineChain_zero (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    refineChain hlab hC hT hCT 0 = ⊥ := by
  rw [refineChain]
  simp only [Fin.val_zero, loAnchor_zero, Nat.sub_zero]
  rw [rChainNat_zero, chainNode_zero]

/-- The refinement ends at `⊤`. -/
theorem refineChain_last (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    refineChain hlab hC hT hCT (Fin.last _) = ⊤ := by
  have hn : ((Fin.last (grade ℕ (⊤ : P)) : Fin (grade ℕ (⊤ : P) + 1)) : ℕ) = grade ℕ (⊤ : P) :=
    Fin.val_last _
  have key : ∀ (k : Fin (grade ℕ (⊤ : P) + 1)), (k : ℕ) = grade ℕ (⊤ : P) →
      refineChain hlab hC hT hCT k = ⊤ := by
    intro k hk
    have hhi : hiAnchor (grade ℕ (⊤ : P)) T k = grade ℕ (⊤ : P) := by rw [hk, hiAnchor_right]
    have hlen : (k : ℕ) - loAnchor (grade ℕ (⊤ : P)) T k =
        grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k)) -
          grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T k)) := by
      rw [grade_chainNode hC hT hCT (loAnchor_mem _ _ _),
        grade_chainNode hC hT hCT (hiAnchor_mem _ _ (Nat.lt_succ_iff.1 k.isLt)), hhi, hk]
    have h1 := rChainNat_length hlab (s := chainNode C (loAnchor (grade ℕ (⊤ : P)) T k))
      (t := chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k))
      (chainNode_lo_le_hi (T := T) hC hT hCT (Nat.lt_succ_iff.1 k.isLt))
    rw [refineChain]
    simp only [hlen]
    rw [h1, hhi]
    exact chainNode_top C hT hCT
  exact key _ hn

/-- At an anchor `a`, the refinement takes the value of the node of `a`. -/
theorem refineChain_of_anchor (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : Fin (grade ℕ (⊤ : P) + 1)} (hk : (k : ℕ) ∈ anchors (grade ℕ (⊤ : P)) T) :
    refineChain hlab hC hT hCT k = chainNode C k := by
  have hlo : loAnchor (grade ℕ (⊤ : P)) T k = k := loAnchor_eq_self hk
  rw [refineChain]
  simp only [hlo, Nat.sub_self]
  exact rChainNat_zero hlab _

/-- The refinement passes through every element of `C`. -/
theorem mem_range_refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {x : P} (hx : x ∈ C) : ∃ k, refineChain hlab hC hT hCT k = x := by
  have hxT : grade ℕ x ∈ T := hCT ▸ mem_image_of_mem _ hx
  have hx0 : grade ℕ x ≠ 0 := (mem_Ioo.1 (hT hxT)).1.ne'
  have hxn : grade ℕ x < grade ℕ (⊤ : P) := (mem_Ioo.1 (hT hxT)).2
  refine ⟨⟨grade ℕ x, by omega⟩, ?_⟩
  rw [refineChain_of_anchor hlab hC hT hCT (mem_anchors_of_mem hxT)]
  exact chainNode_of_mem hC hx hx0

/-- Consecutive entries of the refinement are related by `≤`. -/
theorem refineChain_castSucc_le_succ (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    (i : Fin (grade ℕ (⊤ : P))) :
    refineChain hlab hC hT hCT i.castSucc ≤ refineChain hlab hC hT hCT i.succ := by
  obtain ⟨m, hm⟩ := i
  change refineChain hlab hC hT hCT ⟨m, by omega⟩ ≤ refineChain hlab hC hT hCT ⟨m + 1, by omega⟩
  simp only [refineChain]
  let n := grade ℕ (⊤ : P)
  change rChainNat hlab (chainNode_lo_le_hi hC hT hCT (k := m) (by omega))
      (m - loAnchor n T m) ≤
    rChainNat hlab (chainNode_lo_le_hi hC hT hCT (k := m + 1) (by omega))
      (m + 1 - loAnchor n T (m + 1))
  have hmn : m + 1 ≤ n := by omega
  have hmn' : m ≤ n := by omega
  by_cases hcase : m + 1 ≤ hiAnchor n T m
  · have hhi1 : hiAnchor n T (m + 1) = hiAnchor n T m :=
      hiAnchor_eq_hiAnchor_of_le (Nat.le_succ _) hcase hmn
    by_cases hlt : m + 1 < hiAnchor n T m
    · -- same segment, consecutive indices
      have hlo1 : loAnchor n T (m + 1) = loAnchor n T m := loAnchor_succ hmn hlt
      have hlen : m - loAnchor n T m <
          grade ℕ (chainNode C (hiAnchor n T m)) - grade ℕ (chainNode C (loAnchor n T m)) := by
        have := loAnchor_le n T m
        have := grade_chainNode hC hT hCT (loAnchor_mem n T m)
        have := grade_chainNode hC hT hCT (hiAnchor_mem n T hmn')
        omega
      have step := (rChainNat_covBy hlab (chainNode_lo_le_hi hC hT hCT (k := m) hmn')
        (i := m - loAnchor n T m) hlen).le
      refine step.trans_eq (rChainNat_congr hlab _ _ ?_ ?_ ?_)
      · exact congrArg (chainNode C) hlo1.symm
      · exact congrArg (chainNode C) hhi1.symm
      · have := loAnchor_le n T m; rw [hlo1]; omega
    · -- `m + 1` is the upper anchor of the segment of `m`
      have htop : m + 1 = hiAnchor n T m := by omega
      have hlo1 : loAnchor n T (m + 1) = m + 1 :=
        loAnchor_eq_self (htop ▸ hiAnchor_mem n T hmn')
      have hlen : m - loAnchor n T m <
          grade ℕ (chainNode C (hiAnchor n T m)) - grade ℕ (chainNode C (loAnchor n T m)) := by
        have := loAnchor_le n T m
        have := grade_chainNode hC hT hCT (loAnchor_mem n T m)
        have := grade_chainNode hC hT hCT (hiAnchor_mem n T hmn')
        omega
      have step := (rChainNat_covBy hlab (chainNode_lo_le_hi hC hT hCT (k := m) hmn')
        (i := m - loAnchor n T m) hlen).le
      have hidx : m - loAnchor n T m + 1 =
          grade ℕ (chainNode C (hiAnchor n T m)) - grade ℕ (chainNode C (loAnchor n T m)) := by
        have := loAnchor_le n T m
        have := grade_chainNode hC hT hCT (loAnchor_mem n T m)
        have := grade_chainNode hC hT hCT (hiAnchor_mem n T hmn')
        omega
      rw [hidx, rChainNat_length] at step
      refine step.trans_eq (Eq.symm ?_)
      have e0 : m + 1 - loAnchor n T (m + 1) = 0 := by rw [hlo1]; omega
      refine (rChainNat_congr hlab _ (chainNode_lo_le_hi hC hT hCT (k := m + 1) hmn)
        rfl rfl e0).trans ?_
      rw [rChainNat_zero, hlo1, ← htop]
  · -- `m` is an anchor
    have hia : hiAnchor n T m = m := by
      have := le_hiAnchor n T hmn'; omega
    have hian : m ∈ anchors n T := hia ▸ hiAnchor_mem n T hmn'
    have hlo0 : loAnchor n T m = m := loAnchor_eq_self hian
    have e0 : m - loAnchor n T m = 0 := by rw [hlo0]; omega
    have left : rChainNat hlab (chainNode_lo_le_hi hC hT hCT (k := m) hmn')
        (m - loAnchor n T m) = chainNode C m := by
      refine (rChainNat_congr hlab _ (chainNode_lo_le_hi hC hT hCT (k := m) hmn')
        rfl rfl e0).trans ?_
      rw [rChainNat_zero, hlo0]
    rw [left]
    rcases loAnchor_succ_of_anchor hian with hlo1 | hlo1
    · -- the segment of `m + 1` starts at `m`
      have hlen : 0 < grade ℕ (chainNode C (hiAnchor n T (m + 1))) -
          grade ℕ (chainNode C (loAnchor n T (m + 1))) := by
        rw [grade_chainNode hC hT hCT (loAnchor_mem n T (m + 1)),
          grade_chainNode hC hT hCT (hiAnchor_mem n T hmn), hlo1]
        have := le_hiAnchor n T hmn
        omega
      have step := (rChainNat_covBy hlab (chainNode_lo_le_hi hC hT hCT (k := m + 1) hmn)
        (i := 0) hlen).le
      rw [rChainNat_zero] at step
      have e1 : m + 1 - loAnchor n T (m + 1) = 0 + 1 := by rw [hlo1]; omega
      have hnext : rChainNat hlab (chainNode_lo_le_hi hC hT hCT (k := m + 1) hmn)
          (m + 1 - loAnchor n T (m + 1)) =
          rChainNat hlab (chainNode_lo_le_hi hC hT hCT (k := m + 1) hmn) (0 + 1) :=
        rChainNat_congr hlab _ _ rfl rfl e1
      rw [← hnext] at step
      have hstart : chainNode C (loAnchor n T (m + 1)) = chainNode C m :=
        congrArg (chainNode C) hlo1
      exact hstart ▸ step
    · -- `m + 1` is an anchor
      have e1 : m + 1 - loAnchor n T (m + 1) = 0 := by rw [hlo1]; omega
      have right : rChainNat hlab (chainNode_lo_le_hi hC hT hCT (k := m + 1) hmn)
          (m + 1 - loAnchor n T (m + 1)) = chainNode C (m + 1) := by
        refine (rChainNat_congr hlab _ (chainNode_lo_le_hi hC hT hCT (k := m + 1) hmn)
          rfl rfl e1).trans ?_
        rw [rChainNat_zero, hlo1]
      rw [right]
      exact chainNode_le_chainNode hC hT hCT hian (hlo1 ▸ loAnchor_mem n T (m + 1)) (by omega)

/-- The refinement is a saturated chain. -/
theorem isSatChain_refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    IsSatChain (refineChain hlab hC hT hCT) := by
  intro i
  have h1 : grade ℕ (refineChain hlab hC hT hCT i.castSucc) = i.val :=
    grade_refineChain hlab hC hT hCT _
  have h2 : grade ℕ (refineChain hlab hC hT hCT i.succ) = i.val + 1 :=
    grade_refineChain hlab hC hT hCT _
  have hle := refineChain_castSucc_le_succ hlab hC hT hCT i
  rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ)]
  refine ⟨lt_of_le_of_ne hle ?_, ?_⟩
  · intro he
    rw [he] at h1
    omega
  · change grade ℕ (refineChain hlab hC hT hCT i.castSucc) ⋖
      grade ℕ (refineChain hlab hC hT hCT i.succ)
    rw [h1, h2]
    exact Order.covBy_succ _

/-! ### Labels along the refinement -/

/-- If `k` is not an anchor and `k ≤ n`, then the anchor below `k` is below `k`, and if
additionally `1 ≤ k` then... -/
theorem loAnchor_lt_of_notMem {n : ℕ} {T : Finset ℕ} {k : ℕ} (h : k ∉ anchors n T) :
    loAnchor n T k < k :=
  lt_of_le_of_ne (loAnchor_le n T k) fun he => h (he ▸ loAnchor_mem n T k)

/-- If `k + 1` is not an anchor then `k` and `k + 1` have the same lower anchor, when... -/
theorem loAnchor_eq_loAnchor_succ_of_notMem {n : ℕ} {T : Finset ℕ} {k : ℕ}
    (h : k + 1 ∉ anchors n T) : loAnchor n T k = loAnchor n T (k + 1) := by
  have hlt := loAnchor_lt_of_notMem h
  exact loAnchor_eq_loAnchor_of_le (by omega) (Nat.le_succ k)

/-- If `k < n` and `k` is not an anchor then `k` and `k + 1` have the same upper anchor. -/
theorem hiAnchor_eq_hiAnchor_succ_of_notMem {n : ℕ} {T : Finset ℕ} {k : ℕ} (hk : k < n)
    (h : k ∉ anchors n T) : hiAnchor n T (k + 1) = hiAnchor n T k := by
  have := lt_hiAnchor_of_notMem (by omega) h
  exact hiAnchor_eq_hiAnchor_of_le (Nat.le_succ k) (by omega) (by omega)

/-- The value of the refinement at grade `k`, for `k ≤ n`. -/
theorem refineChain_eq (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : ℕ} (hk : k ≤ grade ℕ (⊤ : P)) :
    refineChain hlab hC hT hCT ⟨k, by omega⟩ =
      rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) hk)
        (k - loAnchor (grade ℕ (⊤ : P)) T k) := by
  rw [refineChain]

/-- If `k` is not an anchor, the refinement at `k` and at `k + 1` are consecutive entries of the
increasing chain of the segment of `k`. -/
theorem refineChain_succ_of_notMem (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : ℕ} (hk : k < grade ℕ (⊤ : P)) (h : k ∉ anchors (grade ℕ (⊤ : P)) T) :
    refineChain hlab hC hT hCT ⟨k + 1, by omega⟩ =
      rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k) (by omega))
        (k - loAnchor (grade ℕ (⊤ : P)) T k + 1) := by
  rw [refineChain_eq hlab hC hT hCT (by omega)]
  have hk1 : k + 1 ≤ grade ℕ (⊤ : P) := by omega
  have hlo_k := loAnchor_le (grade ℕ (⊤ : P)) T k
  by_cases h1 : k + 1 ∈ anchors (grade ℕ (⊤ : P)) T
  · -- `k + 1` is an anchor, the upper anchor of `k`
    have hhi : hiAnchor (grade ℕ (⊤ : P)) T k = k + 1 :=
      le_antisymm (hiAnchor_le (by omega) h1 (by omega)) (by
        have := lt_hiAnchor_of_notMem (n := grade ℕ (⊤ : P)) (by omega) h; omega)
    have hlo1 : loAnchor (grade ℕ (⊤ : P)) T (k + 1) = k + 1 := loAnchor_eq_self h1
    have hidx : k - loAnchor (grade ℕ (⊤ : P)) T k + 1 =
        grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k)) -
          grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T k)) := by
      rw [grade_chainNode hC hT hCT (loAnchor_mem _ _ _),
        grade_chainNode hC hT hCT (hiAnchor_mem _ _ (by omega)), hhi]
      omega
    rw [hidx, rChainNat_length, hhi]
    have e0 : k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1) = 0 := by rw [hlo1]; omega
    refine Eq.symm ?_
    refine Eq.symm ((rChainNat_congr hlab _ (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) hk1)
      rfl rfl e0).trans ?_)
    rw [rChainNat_zero, hlo1]
  · have hhi := hiAnchor_eq_hiAnchor_succ_of_notMem hk h
    have hlt : k + 1 < hiAnchor (grade ℕ (⊤ : P)) T k := by
      have := lt_hiAnchor_of_notMem (n := grade ℕ (⊤ : P)) (by omega) h
      have hne : hiAnchor (grade ℕ (⊤ : P)) T k ≠ k + 1 := fun he => h1 (he ▸ hiAnchor_mem _ _ (by omega))
      omega
    have hlo : loAnchor (grade ℕ (⊤ : P)) T (k + 1) = loAnchor (grade ℕ (⊤ : P)) T k :=
      loAnchor_succ hk1 hlt
    refine (rChainNat_congr hlab _ _ ?_ ?_ ?_).symm
    · exact congrArg (chainNode C) hlo.symm
    · exact congrArg (chainNode C) hhi.symm
    · rw [hlo]; omega

/-- The step of the refinement from grade `k` to grade `k + 1` lies in the segment of `k` when
`k` is not an anchor, and otherwise in the segment of `k + 1`. In both cases the two entries are
consecutive entries of one increasing chain. We record the label in the first case. -/
theorem label_refineChain_of_notMem (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : ℕ} (hk : k < grade ℕ (⊤ : P)) (h : k ∉ anchors (grade ℕ (⊤ : P)) T) :
    lab (refineChain hlab hC hT hCT ⟨k, by omega⟩)
        (refineChain hlab hC hT hCT ⟨k + 1, by omega⟩) =
      lab (rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k) (by omega))
          (k - loAnchor (grade ℕ (⊤ : P)) T k))
        (rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k) (by omega))
          (k - loAnchor (grade ℕ (⊤ : P)) T k + 1)) := by
  rw [refineChain_eq hlab hC hT hCT (k := k) (by omega),
    refineChain_succ_of_notMem hlab hC hT hCT hk h]

/-- If `k` is an anchor and `k + 1` is not, the step from `k` to `k + 1` is the first step of the
segment of `k + 1`, which starts at `k`. -/
theorem label_refineChain_of_mem (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : ℕ} (hk : k < grade ℕ (⊤ : P)) (h : k ∈ anchors (grade ℕ (⊤ : P)) T)
    (h1 : k + 1 ∉ anchors (grade ℕ (⊤ : P)) T) :
    lab (refineChain hlab hC hT hCT ⟨k, by omega⟩)
        (refineChain hlab hC hT hCT ⟨k + 1, by omega⟩) =
      lab (rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega)) 0)
        (rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega)) 1) := by
  have hk1 : k + 1 ≤ grade ℕ (⊤ : P) := by omega
  have hlo1 : loAnchor (grade ℕ (⊤ : P)) T (k + 1) = k := by
    rcases loAnchor_succ_of_anchor h with h' | h'
    · exact h'
    · exact absurd (h' ▸ loAnchor_mem (grade ℕ (⊤ : P)) T (k + 1)) h1
  have e1 : refineChain hlab hC hT hCT ⟨k + 1, by omega⟩ =
      rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) hk1) 1 := by
    rw [refineChain_eq hlab hC hT hCT (k := k + 1) hk1]
    exact rChainNat_congr hlab _ _ rfl rfl (by rw [hlo1]; omega)
  have e0 : refineChain hlab hC hT hCT ⟨k, by omega⟩ =
      rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) hk1) 0 := by
    rw [refineChain_of_anchor hlab hC hT hCT (k := ⟨k, by omega⟩) h, rChainNat_zero, hlo1]
  rw [e0, e1]

/-- If the grade `k + 1` is not an anchor, the label of the refinement on the step from `k` to
`k + 1` is at most its label on the step from `k + 1` to `k + 2`. -/
theorem label_refineChain_le_of_notMem (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : ℕ} (hk : k + 1 < grade ℕ (⊤ : P))
    (h : k + 1 ∉ anchors (grade ℕ (⊤ : P)) T) :
    lab (refineChain hlab hC hT hCT ⟨k, by omega⟩)
        (refineChain hlab hC hT hCT ⟨k + 1, by omega⟩) ≤
      lab (refineChain hlab hC hT hCT ⟨k + 1, by omega⟩)
        (refineChain hlab hC hT hCT ⟨k + 1 + 1, by omega⟩) := by
  have hstep2 := label_refineChain_of_notMem hlab hC hT hCT (k := k + 1) hk h
  rw [hstep2]
  by_cases hka : k ∈ anchors (grade ℕ (⊤ : P)) T
  · rw [label_refineChain_of_mem hlab hC hT hCT (k := k) (by omega) hka h]
    have hlo1 : loAnchor (grade ℕ (⊤ : P)) T (k + 1) = k := by
      rcases loAnchor_succ_of_anchor hka with h' | h'
      · exact h'
      · exact absurd (h' ▸ loAnchor_mem (grade ℕ (⊤ : P)) T (k + 1)) h
    -- compare within the segment of `k + 1`
    have hlen : k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1) <
        grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T (k + 1))) -
          grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T (k + 1))) := by
      have := loAnchor_le (grade ℕ (⊤ : P)) T (k + 1)
      have := grade_chainNode hC hT hCT (loAnchor_mem (grade ℕ (⊤ : P)) T (k + 1))
      have := grade_chainNode hC hT hCT (hiAnchor_mem (grade ℕ (⊤ : P)) T (k := k + 1) (by omega))
      have := lt_hiAnchor_of_notMem (n := grade ℕ (⊤ : P)) (k := k + 1) (by omega) h
      omega
    have key := rChainNat_label_le hlab
      (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega))
      (i := 0) (j := k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1)) (Nat.zero_le _) hlen
    have hidx : k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1) = 1 := by rw [hlo1]; omega
    have e2 : rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega))
        (k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1)) =
        rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega)) 1 :=
      rChainNat_congr hlab _ _ rfl rfl hidx
    have e3 : rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega))
        (k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1) + 1) =
        rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega)) (1 + 1) :=
      rChainNat_congr hlab _ _ rfl rfl (by rw [hidx])
    rw [hidx] at key
    rw [e2, e3]
    exact key
  · rw [label_refineChain_of_notMem hlab hC hT hCT (k := k) (by omega) hka]
    -- same segment: `lo k = lo (k+1)` and `hi k = hi (k+1)`
    have hlo := loAnchor_eq_loAnchor_succ_of_notMem (n := grade ℕ (⊤ : P)) (T := T) h
    have hhi := hiAnchor_eq_hiAnchor_succ_of_notMem (n := grade ℕ (⊤ : P)) (T := T)
      (k := k) (by omega) hka
    have hlen : k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1) <
        grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T (k + 1))) -
          grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T (k + 1))) := by
      have := loAnchor_le (grade ℕ (⊤ : P)) T (k + 1)
      have := grade_chainNode hC hT hCT (loAnchor_mem (grade ℕ (⊤ : P)) T (k + 1))
      have := grade_chainNode hC hT hCT (hiAnchor_mem (grade ℕ (⊤ : P)) T (k := k + 1) (by omega))
      have := lt_hiAnchor_of_notMem (n := grade ℕ (⊤ : P)) (k := k + 1) (by omega) h
      omega
    have key := rChainNat_label_le hlab
      (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega))
      (i := k - loAnchor (grade ℕ (⊤ : P)) T k)
      (j := k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1)) (by
        have := loAnchor_le (grade ℕ (⊤ : P)) T k; omega) hlen
    have hj : k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1) =
        k - loAnchor (grade ℕ (⊤ : P)) T k + 1 := by
      have := loAnchor_le (grade ℕ (⊤ : P)) T k; rw [← hlo]; omega
    -- transport the entries of the segment of `k` to the segment of `k + 1`
    have tr : ∀ a : ℕ,
        rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k) (by omega)) a =
        rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega)) a :=
      fun a => rChainNat_congr hlab _ _ (congrArg (chainNode C) hlo)
        (congrArg (chainNode C) hhi.symm) rfl
    rw [tr (k - loAnchor (grade ℕ (⊤ : P)) T k),
      tr (k - loAnchor (grade ℕ (⊤ : P)) T k + 1)]
    have e3 : rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega))
        (k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1) + 1) =
        rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega))
          (k - loAnchor (grade ℕ (⊤ : P)) T k + 1 + 1) :=
      rChainNat_congr hlab _ _ rfl rfl (by rw [hj])
    have e2 : rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega))
        (k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1)) =
        rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega))
          (k - loAnchor (grade ℕ (⊤ : P)) T k + 1) :=
      rChainNat_congr hlab _ _ rfl rfl hj
    rw [e2, e3]
    rw [hj] at key
    exact key

/-- The descent set (counted from `1`) of the label word of the refinement of `C` is contained in
the grade set `T` of `C`. -/
theorem image_descentSet_refineChain_subset (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    (descentSet (chainLabels lab (refineChain hlab hC hT hCT))).image (· + 1) ⊆ T := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
  obtain ⟨h1, hlt⟩ := mem_descentSet.1 hi
  -- `hlt` : label at `i + 1` < label at `i`
  have hmid : i + 1 ∈ anchors (grade ℕ (⊤ : P)) T := by
    by_contra hnot
    have hle := label_refineChain_le_of_notMem hlab hC hT hCT (k := i) h1 hnot
    have e1 : lab (refineChain hlab hC hT hCT ⟨i, by omega⟩)
        (refineChain hlab hC hT hCT ⟨i + 1, by omega⟩) =
        chainLabels lab (refineChain hlab hC hT hCT) ⟨i, by omega⟩ := rfl
    have e2 : lab (refineChain hlab hC hT hCT ⟨i + 1, by omega⟩)
        (refineChain hlab hC hT hCT ⟨i + 1 + 1, by omega⟩) =
        chainLabels lab (refineChain hlab hC hT hCT) ⟨i + 1, h1⟩ := rfl
    rw [e1, e2] at hle
    exact absurd hle (not_le.2 hlt)
  rcases mem_insert.1 hmid with h0 | hmid
  · omega
  rcases mem_insert.1 hmid with hn | hT'
  · omega
  · exact hT'

/-! ### Maximal chains -/

/-- A **maximal chain** of `P`, as a saturated chain from `⊥` to `⊤` indexed by grades. -/
abbrev IsMaxChainFun (c : Fin (grade ℕ (⊤ : P) + 1) → P) : Prop :=
  c 0 = ⊥ ∧ c (Fin.last _) = ⊤ ∧ IsSatChain c

/-- The grade of the `k`-th entry of a maximal chain is `k`. -/
theorem grade_of_isMaxChainFun {c : Fin (grade ℕ (⊤ : P) + 1) → P} (hc : IsMaxChainFun c)
    (k : Fin (grade ℕ (⊤ : P) + 1)) : grade ℕ (c k) = k := by
  rw [(And.right (And.right hc)).grade_apply, hc.1, grade_bot]
  simp

open scoped Classical in
/-- The restriction of a maximal chain `c` to the grades in `T`: the set of entries of `c` whose
grade lies in `T`. -/
noncomputable def restrictChain (T : Finset ℕ) (c : Fin (grade ℕ (⊤ : P) + 1) → P) : Finset P :=
  (univ.filter (fun k : Fin (grade ℕ (⊤ : P) + 1) => (k : ℕ) ∈ T)).image c

theorem mem_restrictChain {T : Finset ℕ} {c : Fin (grade ℕ (⊤ : P) + 1) → P} {x : P} :
    x ∈ restrictChain T c ↔ ∃ k : Fin (grade ℕ (⊤ : P) + 1), (k : ℕ) ∈ T ∧ c k = x := by
  simp [restrictChain]

theorem isChain_restrictChain {T : Finset ℕ} {c : Fin (grade ℕ (⊤ : P) + 1) → P}
    (hc : IsSatChain c) : IsChain (· ≤ ·) (restrictChain T c : Set P) := by
  intro x hx y hy _
  obtain ⟨k, -, rfl⟩ := mem_restrictChain.1 (Finset.mem_coe.1 hx)
  obtain ⟨l, -, rfl⟩ := mem_restrictChain.1 (Finset.mem_coe.1 hy)
  rcases le_total k l with h | h
  · exact Or.inl (hc.monotone h)
  · exact Or.inr (hc.monotone h)

theorem image_grade_restrictChain {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    {c : Fin (grade ℕ (⊤ : P) + 1) → P} (hc : IsMaxChainFun c) :
    (restrictChain T c).image (grade ℕ) = T := by
  ext a
  simp only [mem_image, mem_restrictChain]
  constructor
  · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
    rwa [grade_of_isMaxChainFun hc]
  · intro ha
    have := mem_Ioo.1 (hT ha)
    exact ⟨c ⟨a, by omega⟩, ⟨⟨a, by omega⟩, ha, rfl⟩, grade_of_isMaxChainFun hc _⟩

/-- The node of a grade `a ∈ T` attached to the restriction of `c` is the entry of `c` of grade
`a`. -/
theorem chainNode_restrictChain {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    {c : Fin (grade ℕ (⊤ : P) + 1) → P} (hc : IsMaxChainFun c) {a : ℕ} (ha : a ∈ T) :
    chainNode (restrictChain T c) a = c ⟨a, by have := (mem_Ioo.1 (hT ha)).2; omega⟩ := by
  have ha' := mem_Ioo.1 (hT ha)
  have hmem : c ⟨a, by omega⟩ ∈ restrictChain T c :=
    mem_restrictChain.2 ⟨⟨a, by omega⟩, ha, rfl⟩
  have hg : grade ℕ (c ⟨a, by omega⟩) = a := grade_of_isMaxChainFun hc _
  have := chainNode_of_mem (isChain_restrictChain (T := T) (And.right (And.right hc))) hmem
    (by rw [hg]; exact ha'.1.ne')
  rwa [hg] at this

/-- The node of an anchor attached to the restriction of a maximal chain `c` is the entry of `c`
at that grade. -/
theorem chainNode_restrictChain_anchor {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    {c : Fin (grade ℕ (⊤ : P) + 1) → P} (hc : IsMaxChainFun c) {a : ℕ}
    (ha : a ∈ anchors (grade ℕ (⊤ : P)) T) (han : a ≤ grade ℕ (⊤ : P)) :
    chainNode (restrictChain T c) a = c ⟨a, by omega⟩ := by
  rcases mem_insert.1 ha with rfl | ha
  · rw [chainNode_zero, ← hc.1]
    exact congrArg c (Fin.ext rfl)
  rcases mem_insert.1 ha with rfl | ha
  · refine (chainNode_top _ hT (image_grade_restrictChain hT hc)).trans ?_
    exact hc.2.1.symm.trans (congrArg c (Fin.ext (Fin.val_last _).symm)).symm
  · exact chainNode_restrictChain hT hc ha

/-- If the shifted descent set of the label word of a maximal chain `c` is contained in `T`, then
the labels of `c` weakly increase between positions whose upper end is not an anchor. -/
theorem label_le_of_descent_subset {T : Finset ℕ} {c : Fin (grade ℕ (⊤ : P) + 1) → P}
    (hD : (descentSet (chainLabels lab c)).image (· + 1) ⊆ T) {k : ℕ}
    (hk : k + 1 < grade ℕ (⊤ : P)) (h : k + 1 ∉ anchors (grade ℕ (⊤ : P)) T) :
    chainLabels lab c ⟨k, by omega⟩ ≤ chainLabels lab c ⟨k + 1, hk⟩ := by
  by_contra hlt
  push Not at hlt
  have hd : k ∈ descentSet (chainLabels lab c) := mem_descentSet.2 ⟨by omega, hlt⟩
  have : k + 1 ∈ T := hD (mem_image.2 ⟨k, hd, rfl⟩)
  exact h (mem_anchors_of_mem this)

/-- No anchor lies strictly between the anchors surrounding `k`, for `k ≤ n`. -/
theorem notMem_anchors_of_between {n : ℕ} {T : Finset ℕ} {k a : ℕ} (hk : k ≤ n)
    (h1 : loAnchor n T k < a) (h2 : a < hiAnchor n T k) : a ∉ anchors n T := by
  intro ha
  rcases le_or_gt a k with hak | hka
  · exact absurd (le_loAnchor ha hak) (not_le.2 h1)
  · exact absurd (hiAnchor_le hk ha hka.le) (not_le.2 h2)

/-- Between two consecutive anchors, the labels of a maximal chain whose shifted descent set lies
in `T` weakly increase. -/
theorem label_mono_of_descent_subset {T : Finset ℕ} {c : Fin (grade ℕ (⊤ : P) + 1) → P}
    (hD : (descentSet (chainLabels lab c)).image (· + 1) ⊆ T) {k : ℕ}
    (hk : k ≤ grade ℕ (⊤ : P)) {i j : ℕ} (hij : i ≤ j)
    (hlo : loAnchor (grade ℕ (⊤ : P)) T k ≤ i)
    (hj : j < hiAnchor (grade ℕ (⊤ : P)) T k) (hjn : j < grade ℕ (⊤ : P)) :
    chainLabels lab c ⟨i, by
        have := hiAnchor_le_self (grade ℕ (⊤ : P)) T hk; omega⟩ ≤
      chainLabels lab c ⟨j, by
        have := hiAnchor_le_self (grade ℕ (⊤ : P)) T hk; omega⟩ := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine (ih (by omega) (by omega)).trans ?_
    have hna : j + 1 ∉ anchors (grade ℕ (⊤ : P)) T :=
      notMem_anchors_of_between hk (by omega) (by omega)
    exact label_le_of_descent_subset (lab := lab) hD (k := j) (by omega) hna

/-- A maximal chain whose shifted descent set lies in `T` agrees with the refinement of its
restriction to the grades in `T`. -/
theorem refineChain_restrictChain (hlab : IsRLabeling P lab) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) {cc : Fin (grade ℕ (⊤ : P) + 1) → P}
    (hc : IsMaxChainFun cc) (hD : (descentSet (chainLabels lab cc)).image (· + 1) ⊆ T)
    (k : Fin (grade ℕ (⊤ : P) + 1)) :
    refineChain hlab (isChain_restrictChain (T := T) (And.right (And.right hc))) hT
      (image_grade_restrictChain hT hc) k = cc k := by
  let n := grade ℕ (⊤ : P)
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.isLt
  let lo := loAnchor n T k
  let hi := hiAnchor n T k
  have hlo : lo ≤ k := loAnchor_le n T k
  have hhi : k ≤ hi := le_hiAnchor n T hk
  have hhin : hi ≤ n := hiAnchor_le_self n T hk
  have hnode_lo : chainNode (restrictChain T cc) (loAnchor n T k) = cc ⟨loAnchor n T k, by omega⟩ := chainNode_restrictChain_anchor hT hc (loAnchor_mem n T k) (by omega)
  have hnode_hi := chainNode_restrictChain_anchor hT hc (hiAnchor_mem n T hk) hhin
  let C := restrictChain T cc
  have hC : IsChain (· ≤ ·) (C : Set P) := isChain_restrictChain (And.right (And.right hc))
  have hCT : C.image (grade ℕ) = T := image_grade_restrictChain hT hc
  have hgs : grade ℕ (chainNode C (loAnchor n T k)) = loAnchor n T k :=
    grade_chainNode hC hT hCT (loAnchor_mem n T k)
  have hgt : grade ℕ (chainNode C (hiAnchor n T k)) = hiAnchor n T k :=
    grade_chainNode hC hT hCT (hiAnchor_mem n T hk)
  have hst : chainNode C (loAnchor n T k) ≤ chainNode C (hiAnchor n T k) :=
    chainNode_lo_le_hi hC hT hCT hk
  have hlen : hiAnchor n T k - loAnchor n T k =
      grade ℕ (chainNode C (hiAnchor n T k)) - grade ℕ (chainNode C (loAnchor n T k)) := by omega
  -- the segment of `cc` between the surrounding anchors
  let d : Fin (grade ℕ (chainNode C (hiAnchor n T k)) -
      grade ℕ (chainNode C (loAnchor n T k)) + 1) → P :=
    fun i => cc ⟨loAnchor n T k + i, by have := i.isLt; omega⟩
  have hd0 : d 0 = chainNode C (loAnchor n T k) :=
    (congrArg cc (Fin.ext (Nat.add_zero _))).trans hnode_lo.symm
  have hdlast : d (Fin.last _) = chainNode C (hiAnchor n T k) := by
    refine (congrArg cc (Fin.ext ?_)).trans hnode_hi.symm
    simp only [Fin.val_last]
    omega
  have hdsat : IsSatChain d := by
    intro i
    have h := (And.right (And.right hc)) ⟨loAnchor n T k + i, by have := i.isLt; omega⟩
    have e1 : d i.castSucc = cc ⟨loAnchor n T k + i, by have := i.isLt; omega⟩ :=
      congrArg cc (Fin.ext (by simp))
    have e2 : d i.succ = cc ⟨loAnchor n T k + i + 1, by have := i.isLt; omega⟩ :=
      congrArg cc (Fin.ext (by simp; omega))
    rw [e1, e2]
    exact h
  have hstep : ∀ (i : ℕ) (hi1 : i + 1 < grade ℕ (chainNode C (hiAnchor n T k)) -
        grade ℕ (chainNode C (loAnchor n T k))),
      chainLabels lab d ⟨i, by have := hlen; have := hhin; have := hgt; have := hgs; omega⟩ ≤ chainLabels lab d ⟨i + 1, hi1⟩ := by
    intro i hi1
    have h1 := label_mono_of_descent_subset (lab := lab) hD hk (i := loAnchor n T k + i)
      (j := loAnchor n T k + i + 1) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by
        have := hlen; rw [hgt, hgs] at this; have := hi1; rw [hgt, hgs] at this
        have := Nat.lt_sub_iff_add_lt.1 this
        change loAnchor n T ↑k + i + 1 < hiAnchor n T ↑k
        omega)
      (by have := hhin; have := hhi; omega)
    have e1 : chainLabels lab d ⟨i, by have := hlen; have := hhin; have := hgt; have := hgs; omega⟩ =
        chainLabels lab cc ⟨loAnchor n T k + i, by have := hlen; have := hhin; have := hgt; have := hgs; omega⟩ := by
      rfl
    have e2 : chainLabels lab d ⟨i + 1, hi1⟩ =
        chainLabels lab cc ⟨loAnchor n T k + i + 1, by have := hlen; have := hhin; have := hgt; have := hgs; omega⟩ := by
      rfl
    rw [e1, e2]
    exact h1
  have hchain : ∀ (m a : ℕ) (ha : a + m < grade ℕ (chainNode C (hiAnchor n T k)) -
        grade ℕ (chainNode C (loAnchor n T k))),
      chainLabels lab d ⟨a, by have := hlen; have := hhin; have := hgt; have := hgs; omega⟩ ≤ chainLabels lab d ⟨a + m, ha⟩ := by
    intro m
    induction m with
    | zero => intro a ha; exact le_of_eq (congrArg _ (Fin.ext (by simp)))
    | succ m ih =>
      intro a ha
      refine (ih a (by omega)).trans ?_
      have := hstep (a + m) (by omega)
      refine this.trans_eq (congrArg _ (Fin.ext ?_))
      simp only
      omega
  have hdmono : Monotone (chainLabels lab d) := by
    intro a b hab
    have := hchain (b - a) a (by have := b.isLt; omega)
    refine this.trans_eq (congrArg _ (Fin.ext ?_))
    simp only
    omega
  have hdeq : d = rChain hlab hst := eq_rChain hlab hst hd0 hdlast hdsat hdmono
  have hkl : k - loAnchor n T k < grade ℕ (chainNode C (hiAnchor n T k)) -
      grade ℕ (chainNode C (loAnchor n T k)) + 1 := sub_loAnchor_lt hC hT hCT hk
  rw [refineChain]
  refine (rChainNat_eq_rChain hlab _ hkl).trans ?_
  rw [← hdeq]
  change cc ⟨loAnchor n T k + (k - loAnchor n T k), _⟩ = cc k
  exact congrArg cc (Fin.ext (by simp only; omega))

/-! ### The bijection between chains and maximal chains -/

/-- The grade of an entry of the refinement of `C` lies in `T` exactly when the entry lies in
`C`. -/
theorem refineChain_mem_iff (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    (k : Fin (grade ℕ (⊤ : P) + 1)) :
    (k : ℕ) ∈ T ↔ refineChain hlab hC hT hCT k ∈ C := by
  constructor
  · intro hk
    have hk0 : (k : ℕ) ≠ 0 := (mem_Ioo.1 (hT hk)).1.ne'
    have hx : ∃ x ∈ C, grade ℕ x = k := by
      rw [← hCT] at hk
      exact mem_image.1 hk
    obtain ⟨x, hxC, hxk⟩ := hx
    have h1 : refineChain hlab hC hT hCT k = chainNode C k :=
      refineChain_of_anchor hlab hC hT hCT (mem_anchors_of_mem hk)
    have h2 : chainNode C (grade ℕ x) = x :=
      chainNode_of_mem hC hxC (by rw [hxk]; exact hk0)
    rw [h1, ← hxk, h2]
    exact hxC
  · intro hk
    have := mem_image_of_mem (grade ℕ) hk
    rwa [grade_refineChain, hCT] at this

/-- Restricting the refinement of `C` to the grades in `T` gives back `C`. -/
theorem restrictChain_refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    restrictChain T (refineChain hlab hC hT hCT) = C := by
  ext x
  rw [mem_restrictChain]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact (refineChain_mem_iff hlab hC hT hCT k).1 hk
  · intro hx
    obtain ⟨k, hk⟩ := mem_range_refineChain hlab hC hT hCT hx
    exact ⟨k, (refineChain_mem_iff hlab hC hT hCT k).2 (hk ▸ hx), hk⟩

/-- The refinement of a chain `C` with grade set `T` is a maximal chain. -/
theorem isMaxChainFun_refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    IsMaxChainFun (refineChain hlab hC hT hCT) :=
  ⟨refineChain_zero hlab hC hT hCT, refineChain_last hlab hC hT hCT,
    isSatChain_refineChain hlab hC hT hCT⟩

/-- The shifted descent set of the label word of a maximal chain lies in `{1, …, n - 1}`. -/
theorem image_descentSet_subset_Ioo (lab : P → P → ℤ)
    {cc : Fin (grade ℕ (⊤ : P) + 1) → P} :
    (descentSet (chainLabels lab cc)).image (· + 1) ⊆ Ioo 0 (grade ℕ (⊤ : P)) := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
  have := lt_of_mem_descentSet hi
  simp only [mem_Ioo]
  omega

open scoped Classical in
/-- The flag f-vector `α(T)` counts the maximal chains whose shifted descent set is contained in
`T`, for an R-labeling and `T ⊆ {1, …, n - 1}`. -/
theorem flagF_eq_card_descSubset (hlab : IsRLabeling P lab) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    flagF P T = Nat.card {cc : Fin (grade ℕ (⊤ : P) + 1) → P // IsMaxChainFun cc ∧
      (descentSet (chainLabels lab cc)).image (· + 1) ⊆ T} := by
  rw [flagF]
  refine Nat.card_congr ?_
  refine
    { toFun := fun C => ⟨refineChain hlab C.property.1 hT C.property.2,
        isMaxChainFun_refineChain hlab C.property.1 hT C.property.2,
        image_descentSet_refineChain_subset hlab C.property.1 hT C.property.2⟩
      invFun := fun cc => ⟨restrictChain T cc.val, isChain_restrictChain cc.property.1.2.2,
        image_grade_restrictChain hT cc.property.1⟩
      left_inv := fun C => ?_
      right_inv := fun cc => ?_ }
  · exact Subtype.ext (restrictChain_refineChain hlab C.property.1 hT C.property.2)
  · refine Subtype.ext (funext fun k => ?_)
    exact refineChain_restrictChain hlab hT cc.property.1 cc.property.2 k

open scoped Classical in
/-- Grouping the maximal chains whose shifted descent set is contained in `T` by that descent
set. -/
theorem card_descSubset_eq_sum [Finite P] (lab : P → P → ℤ) {T : Finset ℕ}
    (_hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    Nat.card {cc : Fin (grade ℕ (⊤ : P) + 1) → P // IsMaxChainFun cc ∧
      (descentSet (chainLabels lab cc)).image (· + 1) ⊆ T} =
      ∑ U ∈ T.powerset, numChainsWithDescents P lab U := by
  classical
  have : Fintype P := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun cc => (descentSet (chainLabels lab cc)).image (· + 1))
    (t := T.powerset) ?_]
  · refine sum_congr rfl fun U hU => ?_
    rw [numChainsWithDescents, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext cc
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hU ⊢
    constructor
    · rintro ⟨⟨hc, -⟩, hU'⟩
      exact ⟨hc.1, hc.2.1, hc.2.2, hU'⟩
    · rintro ⟨h0, hl, hs, hU'⟩
      exact ⟨⟨⟨h0, hl, hs⟩, hU' ▸ hU⟩, hU'⟩
  · intro cc hcc
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hcc
    exact mem_powerset.2 hcc.2

/-- For an R-labeling and `T ⊆ {1, …, n - 1}`, `α(T) = ∑_{U ⊆ T} γ(U)`, where `γ(U)` is the
number of maximal chains with shifted descent set `U`. -/
theorem flagF_eq_sum_numChainsWithDescents [Finite P] (hlab : IsRLabeling P lab) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    (flagF P T : ℤ) = ∑ U ∈ T.powerset, (numChainsWithDescents P lab U : ℤ) := by
  rw [flagF_eq_card_descSubset hlab hT, card_descSubset_eq_sum lab hT]
  push_cast
  rfl

end RefineChain

section RLabelingTheorem

/-- Möbius inversion over subsets: if `a T = ∑_{U ⊆ T} b U` for every `T ⊆ S`, then
`∑_{T ⊆ S} (-1)^#(S \ T) * a T = b S`. -/
theorem sum_powerset_neg_one_pow_of_eq_sum_powerset (a : Finset ℕ → ℤ) (b : Finset ℕ → ℤ)
    (S : Finset ℕ) (h : ∀ T ⊆ S, a T = ∑ U ∈ T.powerset, b U) :
    ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * a T = b S := by
  have h1 : ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * a T =
      ∑ T ∈ S.powerset, ∑ U ∈ T.powerset, (-1) ^ (S \ T).card * b U := by
    refine sum_congr rfl fun T hT => ?_
    rw [h T (mem_powerset.1 hT), mul_sum]
  rw [h1, sum_comm' (t' := S.powerset) (s' := fun U => S.powerset.filter (U ⊆ ·)) ?_]
  · rw [sum_eq_single S]
    · have hS : S.powerset.filter (S ⊆ ·) = {S} := by
        ext T
        simp only [mem_filter, mem_powerset, mem_singleton]
        exact ⟨fun h => Subset.antisymm h.1 h.2, fun h => by subst h; exact ⟨Subset.refl _, Subset.refl _⟩⟩
      rw [hS, sum_singleton, sdiff_self]
      simp
    · intro U hU hUS
      have hUS' : U ⊂ S := (mem_powerset.1 hU).ssubset_of_ne hUS
      have hne : S \ U ≠ ∅ := (sdiff_eq_empty_iff_subset.not).2 hUS'.not_subset
      have key : ∑ T ∈ S.powerset.filter (U ⊆ ·), (-1 : ℤ) ^ (S \ T).card * b U =
          (∑ V ∈ (S \ U).powerset, (-1 : ℤ) ^ V.card) * b U := by
        rw [sum_mul]
        refine sum_nbij' (fun T => S \ T) (fun V => S \ V) ?_ ?_ ?_ ?_ ?_
        · intro T hT
          simp only [mem_filter, mem_powerset] at hT ⊢
          exact sdiff_subset_sdiff (Subset.refl S) hT.2
        · intro V hV
          simp only [mem_filter, mem_powerset] at hV ⊢
          refine ⟨sdiff_subset, ?_⟩
          intro x hx
          rw [mem_sdiff]
          refine ⟨(mem_powerset.1 hU) hx, fun hxV => ?_⟩
          exact (mem_sdiff.1 (hV hxV)).2 hx
        · intro T hT
          simp only [mem_filter, mem_powerset] at hT
          exact Finset.sdiff_sdiff_eq_self hT.1
        · intro V hV
          simp only [mem_powerset] at hV
          exact Finset.sdiff_sdiff_eq_self (hV.trans sdiff_subset)
        · intro T _hT
          rfl
      rw [key, sum_powerset_neg_one_pow_card, ite_eq_right hne, zero_mul]
    · intro hS
      exact absurd (mem_powerset.2 (Subset.refl S)) hS
  · intro T U
    simp only [mem_powerset, mem_filter]
    tauto

variable (P : Type*) [PartialOrder P] [Finite P] [BoundedOrder P] [GradeMinOrder ℕ P]

/-- 6.1 The R-labeling theorem: for an R-labeling and `S ⊆ {1, …, n - 1}`, the flag h-vector
`β(S)` is the number of maximal chains whose label word has descent set `S`. -/
theorem flagH_eq_numChainsWithDescents {lab : P → P → ℤ} (hlab : IsRLabeling P lab)
    {S : Finset ℕ} (hS : S ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    flagH P S = numChainsWithDescents P lab S := by
  rw [flagH]
  exact sum_powerset_neg_one_pow_of_eq_sum_powerset _ _ _ fun T hT =>
    flagF_eq_sum_numChainsWithDescents hlab (hT.trans hS)

end RLabelingTheorem

end TauCeti
