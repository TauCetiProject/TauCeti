/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.Combinatorics.Enumerative.PPartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Count

/-!
# The cone of a linear extension

Let `P` be a set with a labelling `γ : P → L`, listed by a bijection `w : Fin n ≃ P`, such as a
linear extension of a partial order on `P`. The functions `f : P → ℕ` that are partitions of the
labelled chain `w 0 < w 1 < ⋯`, that is, for which `f ∘ w` is a `(Fin n, γ ∘ w)`-partition, form
the *cone* of `w`: they increase weakly along `w`, and strictly at the descents of the word
`γ ∘ w` (`TauCeti.isPPartition_fin_iff_monotone_descentSet`).

The cone is a copy of `ℕ^n` (`TauCeti.pPartitionConeEquiv`). A sequence `a : Fin n → ℕ` corresponds
to the function `f` with

`f (w k) = #{j ∈ Des(γ ∘ w) | j < k} + ∑_(i ≤ k) a i`,

so that `a` records the increments of `f` along `w` beyond the forced increases at the descents. In
these coordinates the size of `f` is `comaj(γ ∘ w) + ∑_i (n - i) a i`, and its largest value is
`des(γ ∘ w) + ∑_i a i`. For a finite poset `P` and an injective labelling `γ`, the fundamental
theorem of P-partitions (`TauCeti.setOf_isPPartition_eq_iUnion` and
`TauCeti.pairwise_disjoint_setOf_isPPartition_comp`) says that the `(P, γ)`-partitions are the
disjoint union of the cones of the linear extensions of `P`, so these formulas evaluate generating
functions of P-partitions.

The parametrization only uses the set of positions at which the increase is strict, and it is proved
for the weakly increasing sequences that increase strictly after each position in any set `D`
(`TauCeti.monotoneStrictAtEquiv`).

## Main definitions

* `TauCeti.monotoneStrictAtEquiv D`: the bijection from `Fin n → ℕ` onto the weakly increasing
  sequences of length `n` that increase strictly after each position in `D`.
* `TauCeti.boundedMonotoneStrictAtEquiv`: its restriction to the sequences with values below `m`,
  as words in the alphabet `Fin m`.
* `TauCeti.pPartitionConeEquiv γ w`: the bijection from `Fin n → ℕ` onto the cone of `w`.

## Main results

* `TauCeti.pPartitionConeEquiv_apply_apply`: the formula for the values.
* `TauCeti.pPartitionConeEquiv_symm_apply_of_val_eq_zero` and
  `TauCeti.pPartitionConeEquiv_symm_apply_of_val_eq_succ`: the coordinates of a function in the
  cone.
* `TauCeti.sum_pPartitionConeEquiv_apply`: the size of a function in the cone.
* `TauCeti.forall_pPartitionConeEquiv_apply_lt_iff`: the functions in the cone with values below
  `m`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.15, Lemmas 3.15.3
  and 3.15.4, where the P-partitions are order-reversing.
-/

public section

namespace TauCeti

open Finset

section Monotone

variable {n : ℕ} (D : Finset ℕ)

/-- The sequence with increments `e` beyond the forced increases after the positions in `D`, of
which `Nat.count (· ∈ D) i` come before the position `i`. -/
private def ofIncr (e : Fin n → ℕ) (i : Fin n) : ℕ :=
  Nat.count (· ∈ D) i + ∑ j ∈ Iic i, e j

private theorem ofIncr_of_val_eq_zero (e : Fin n → ℕ) {i : Fin n} (hi : (i : ℕ) = 0) :
    ofIncr D e i = e i := by
  have : Iic i = {i} := by
    ext j
    rw [mem_Iic, mem_singleton, Fin.le_def, Fin.ext_iff]
    omega
  simp [ofIncr, this, hi]

private theorem ofIncr_of_val_eq_succ (e : Fin n → ℕ) {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    ofIncr D e j = ofIncr D e i + e j + if (i : ℕ) ∈ D then 1 else 0 := by
  have : Iic j = cons j (Iic i) (by rw [mem_Iic, Fin.le_def]; omega) := by
    ext k
    rw [mem_Iic, mem_cons, mem_Iic, Fin.le_def, Fin.le_def, Fin.ext_iff]
    omega
  rw [ofIncr, ofIncr, this, sum_cons, hij, Nat.count_succ]
  ring

private theorem monotone_ofIncr (e : Fin n → ℕ) : Monotone (ofIncr D e) := fun _ _ h =>
  add_le_add (Nat.count_monotone _ h) (sum_le_sum_of_subset (Iic_subset_Iic.mpr h))

private theorem ofIncr_lt_ofIncr (e : Fin n → ℕ) {i j : Fin n} (hi : (i : ℕ) ∈ D)
    (hij : (j : ℕ) = i + 1) : ofIncr D e i < ofIncr D e j := by
  rw [ofIncr_of_val_eq_succ D e hij, ite_eq_left hi]
  omega

/-- The increments of `f` beyond the forced increases after the positions in `D`. -/
private def toIncr (f : Fin n → ℕ) (j : Fin n) : ℕ :=
  if h : (j : ℕ) = 0 then f j
  else f j - f ⟨j - 1, by omega⟩ - if (j : ℕ) - 1 ∈ D then 1 else 0

private theorem toIncr_of_val_eq_zero (f : Fin n → ℕ) {i : Fin n} (hi : (i : ℕ) = 0) :
    toIncr D f i = f i := by
  rw [toIncr, dite_eq_left hi]

private theorem toIncr_of_val_eq_succ (f : Fin n → ℕ) {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    toIncr D f j = f j - f i - if (i : ℕ) ∈ D then 1 else 0 := by
  have hi : (⟨j - 1, by omega⟩ : Fin n) = i := Fin.ext (by rw [Fin.val_mk]; omega)
  rw [toIncr, dite_eq_right (by omega), hi, hij, Nat.add_sub_cancel]

private theorem toIncr_ofIncr (e : Fin n → ℕ) : toIncr D (ofIncr D e) = e := funext fun j => by
  by_cases hj : (j : ℕ) = 0
  · rw [toIncr_of_val_eq_zero D _ hj, ofIncr_of_val_eq_zero D e hj]
  · have hij : (j : ℕ) = (⟨j - 1, by omega⟩ : Fin n) + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)).symm
    rw [toIncr_of_val_eq_succ D _ hij, ofIncr_of_val_eq_succ D e hij]
    omega

private theorem ofIncr_toIncr {f : Fin n → ℕ} (hm : Monotone f)
    (hs : ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j) :
    ofIncr D (toIncr D f) = f := funext fun i => by
  -- induction along the positions, using `f i' + [i' ∈ D] ≤ f i` for `i = i' + 1`
  induction hk : (i : ℕ) generalizing i with
  | zero => rw [ofIncr_of_val_eq_zero D _ hk, toIncr_of_val_eq_zero D _ hk]
  | succ k ih =>
    obtain ⟨i', hi'k⟩ : ∃ i' : Fin n, (i' : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
    have hi' : (i : ℕ) = i' + 1 := by omega
    have hle : f i' + (if (i' : ℕ) ∈ D then 1 else 0) ≤ f i := by
      split_ifs with hD
      · exact hs i' i hD hi'
      · simpa using hm (Fin.le_def.mpr (by omega))
    rw [ofIncr_of_val_eq_succ D _ hi', ih i' hi'k, toIncr_of_val_eq_succ D _ hi']
    omega

/-- **Weakly increasing sequences by their increments**: the bijection from `Fin n → ℕ` onto the
weakly increasing sequences `f : Fin n → ℕ` with `f i < f (i + 1)` for each position `i ∈ D`. It
sends `a` to `k ↦ #{j ∈ D | j < k} + ∑_(i ≤ k) a i`, so `a` lists the increments of `f` beyond the
forced increases after the positions in `D`. -/
def monotoneStrictAtEquiv : (Fin n → ℕ) ≃ {f : Fin n → ℕ // Monotone f ∧
    ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j} where
  toFun a := ⟨ofIncr D a, monotone_ofIncr D a, fun _ _ => ofIncr_lt_ofIncr D a⟩
  invFun f := toIncr D f
  left_inv := toIncr_ofIncr D
  right_inv f := Subtype.ext (ofIncr_toIncr D f.property.1 f.property.2)

/-- The value at `k` of the sequence with increments `a`. -/
@[simp]
theorem monotoneStrictAtEquiv_apply (a : Fin n → ℕ) (k : Fin n) :
    (monotoneStrictAtEquiv D a).val k = #{j ∈ D | j < (k : ℕ)} + ∑ i ∈ Iic k, a i := by
  rw [← Nat.count_mem_eq_card_filter_lt]
  rfl

/-- The first increment of a sequence is its first value. -/
theorem monotoneStrictAtEquiv_symm_apply_of_val_eq_zero
    (f : {f : Fin n → ℕ // Monotone f ∧
      ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j})
    {j : Fin n} (hj : (j : ℕ) = 0) : (monotoneStrictAtEquiv D).symm f j = f.val j :=
  toIncr_of_val_eq_zero D f.val hj

/-- The increment of a sequence `f` at the position `j = i + 1` is `f j - f i`, less the forced
increase by `1` if `i ∈ D`. -/
theorem monotoneStrictAtEquiv_symm_apply_of_val_eq_succ
    (f : {f : Fin n → ℕ // Monotone f ∧
      ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j})
    {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    (monotoneStrictAtEquiv D).symm f j =
      f.val j - f.val i - if (i : ℕ) ∈ D then 1 else 0 :=
  toIncr_of_val_eq_succ D f.val hij

/-- The sequence with increments `a` has sum `comaj(D) + ∑_i (n - i) a i`. -/
theorem sum_monotoneStrictAtEquiv_apply (a : Fin n → ℕ) :
    ∑ k, (monotoneStrictAtEquiv D a).val k = comaj D n + ∑ i : Fin n, (n - i) * a i := by
  simp only [monotoneStrictAtEquiv_apply, sum_add_distrib]
  congr 1
  · exact D.sum_card_filter_lt_eq_comaj n
  · rw [sum_comm' (s' := fun j => Ici j) (t' := univ) fun i j => by simp]
    simp [Fin.card_Ici]

/-- The sequence with increments `a` has all its values below `m` exactly when
`∑_i a i + #D + 1 ≤ m`, for a set `D` of positions of a sequence of length `n`. For `n = m = 0` the
left side holds and the right side does not. -/
theorem forall_monotoneStrictAtEquiv_apply_lt_iff {D : Finset ℕ} (hD : D ⊆ range (n - 1)) {m : ℕ}
    (h : n ≠ 0 ∨ m ≠ 0) (a : Fin n → ℕ) :
    (∀ k, (monotoneStrictAtEquiv D a).val k < m) ↔ ∑ i, a i + #D + 1 ≤ m := by
  obtain _ | n := n
  · obtain rfl : D = ∅ := by simpa using hD
    simp only [IsEmpty.forall_iff, univ_eq_empty, sum_empty, card_empty, true_iff]
    omega
  -- the last value is the largest one, and all the forced increases occur before it
  have hlast : (monotoneStrictAtEquiv D a).val (Fin.last n) = #D + ∑ i, a i := by
    rw [monotoneStrictAtEquiv_apply, filter_eq_self.mpr fun j hj => by simpa using hD hj,
      ← Fin.top_eq_last, Iic_top]
  refine ⟨fun hlt => ?_, fun hle k =>
    ((monotoneStrictAtEquiv D a).property.1 (Fin.le_last k)).trans_lt (by omega)⟩
  have := hlt (Fin.last n)
  omega

/-- **Weakly increasing words in `m` letters by their increments**: the restriction of
`TauCeti.monotoneStrictAtEquiv` to the sequences with values below `m`, for a set `D` of positions
of a sequence of length `n`. The weakly increasing words `f : Fin n → Fin m` with `f i < f (i + 1)`
for each position `i ∈ D` correspond to the sequences `a` of increments beyond the forced increases
with `∑_i a i + #D + 1 ≤ m`. For `n = m = 0` there is one word and no such `a`. -/
def boundedMonotoneStrictAtEquiv {D : Finset ℕ} (hD : D ⊆ range (n - 1)) {m : ℕ}
    (h : n ≠ 0 ∨ m ≠ 0) :
    {a : Fin n → ℕ // ∑ i, a i + #D + 1 ≤ m} ≃ {f : Fin n → Fin m // Monotone f ∧
      ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j} where
  toFun a := ⟨fun k => ⟨(monotoneStrictAtEquiv D a.val).val k,
      (forall_monotoneStrictAtEquiv_apply_lt_iff hD h a.val).mpr a.property k⟩,
    (monotoneStrictAtEquiv D a.val).property⟩
  invFun f := ⟨(monotoneStrictAtEquiv D).symm ⟨fun k => f.val k, f.property⟩,
    (forall_monotoneStrictAtEquiv_apply_lt_iff hD h _).mp fun k => by
      rw [Equiv.apply_symm_apply]
      exact (f.val k).isLt⟩
  left_inv a := Subtype.ext ((monotoneStrictAtEquiv D).symm_apply_apply a.val)
  right_inv f := Subtype.ext <| funext fun k => Fin.ext <| by
    simp only [Equiv.apply_symm_apply]

/-- The word in `m` letters with increments `a` has the same values as the sequence of natural
numbers with increments `a`. -/
@[simp]
theorem boundedMonotoneStrictAtEquiv_apply {D : Finset ℕ} (hD : D ⊆ range (n - 1)) {m : ℕ}
    (h : n ≠ 0 ∨ m ≠ 0) (a : {a : Fin n → ℕ // ∑ i, a i + #D + 1 ≤ m}) (k : Fin n) :
    ((boundedMonotoneStrictAtEquiv hD h a).val k : ℕ) = (monotoneStrictAtEquiv D a.val).val k := by
  rfl

/-- The increments of a word in `m` letters are those of its sequence of values. -/
@[simp]
theorem boundedMonotoneStrictAtEquiv_symm_apply {D : Finset ℕ} (hD : D ⊆ range (n - 1)) {m : ℕ}
    (h : n ≠ 0 ∨ m ≠ 0) (f : {f : Fin n → Fin m // Monotone f ∧
      ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j}) :
    ((boundedMonotoneStrictAtEquiv hD h).symm f).val =
      (monotoneStrictAtEquiv D).symm ⟨fun k => f.val k, f.property⟩ := by
  rfl

end Monotone

section Cone

variable {P L : Type*} [LinearOrder L] {n : ℕ} (γ : P → L) (w : Fin n ≃ P)

/-- **The parametrization of a cone**: for a labelling `γ` and a bijection `w : Fin n ≃ P`, such as
a linear extension of a partial order on `P`, the bijection from `Fin n → ℕ` onto the functions
`f : P → ℕ` that are partitions of the chain `w 0 < w 1 < ⋯` labelled by `γ`. It sends `a` to the
`f` with `f (w k) = #{j ∈ Des(γ ∘ w) | j < k} + ∑_(i ≤ k) a i`. -/
def pPartitionConeEquiv :
    (Fin n → ℕ) ≃ {f : P → ℕ // IsPPartition (γ ∘ w) (f ∘ w)} :=
  (monotoneStrictAtEquiv (descentSet (γ ∘ w))).trans <|
    ((w.arrowCongr (Equiv.refl ℕ)).symm.subtypeEquiv fun _ =>
      isPPartition_fin_iff_monotone_descentSet).symm

/-- Along `w`, the function with coordinates `a` in the cone of `w` is the sequence with increments
`a` beyond the forced increases at the descents of `γ ∘ w`. -/
theorem pPartitionConeEquiv_apply_comp (a : Fin n → ℕ) :
    (pPartitionConeEquiv γ w a).val ∘ w =
      (monotoneStrictAtEquiv (descentSet (γ ∘ w)) a).val := by
  ext k
  simp [pPartitionConeEquiv]

/-- The value at `w k` of the function with coordinates `a` in the cone of `w`. -/
@[simp]
theorem pPartitionConeEquiv_apply_apply (a : Fin n → ℕ) (k : Fin n) :
    (pPartitionConeEquiv γ w a).val (w k) =
      #{j ∈ descentSet (γ ∘ w) | j < (k : ℕ)} + ∑ i ∈ Iic k, a i := by
  rw [← monotoneStrictAtEquiv_apply, ← pPartitionConeEquiv_apply_comp, Function.comp_apply]

/-- The first coordinate of a function `f` in the cone of `w` is its value at `w 0`. -/
theorem pPartitionConeEquiv_symm_apply_of_val_eq_zero
    (f : {f : P → ℕ // IsPPartition (γ ∘ w) (f ∘ w)}) {j : Fin n} (hj : (j : ℕ) = 0) :
    (pPartitionConeEquiv γ w).symm f j = f.val (w j) :=
  monotoneStrictAtEquiv_symm_apply_of_val_eq_zero _ _ hj

/-- The coordinate at the position `j = i + 1` of a function `f` in the cone of `w` is
`f (w j) - f (w i)`, less the forced increase by `1` if `i` is a descent of `γ ∘ w`. -/
theorem pPartitionConeEquiv_symm_apply_of_val_eq_succ
    (f : {f : P → ℕ // IsPPartition (γ ∘ w) (f ∘ w)}) {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    (pPartitionConeEquiv γ w).symm f j =
      f.val (w j) - f.val (w i) - if (i : ℕ) ∈ descentSet (γ ∘ w) then 1 else 0 :=
  monotoneStrictAtEquiv_symm_apply_of_val_eq_succ _ _ hij

/-- **The size of a function in a cone**: the function with coordinates `a` in the cone of `w` has
size `comaj(γ ∘ w) + ∑_i (n - i) a i`. -/
theorem sum_pPartitionConeEquiv_apply [Fintype P] (a : Fin n → ℕ) :
    ∑ t, (pPartitionConeEquiv γ w a).val t =
      comaj (descentSet (γ ∘ w)) n + ∑ i : Fin n, (n - i) * a i := by
  rw [← sum_monotoneStrictAtEquiv_apply, ← pPartitionConeEquiv_apply_comp]
  exact (Equiv.sum_comp w _).symm

/-- **The functions with bounded values in a cone**: the function with coordinates `a` in the cone
of `w` has all its values below `m` exactly when `∑_i a i + des(γ ∘ w) + 1 ≤ m`. For `n = m = 0` the
left side holds and the right side does not. -/
theorem forall_pPartitionConeEquiv_apply_lt_iff {m : ℕ} (h : n ≠ 0 ∨ m ≠ 0) (a : Fin n → ℕ) :
    (∀ t, (pPartitionConeEquiv γ w a).val t < m) ↔
      ∑ i, a i + #(descentSet (γ ∘ w)) + 1 ≤ m := by
  rw [← forall_monotoneStrictAtEquiv_apply_lt_iff (descentSet_subset_range _) h,
    ← pPartitionConeEquiv_apply_comp]
  exact w.forall_congr_right.symm

end Cone

end TauCeti
