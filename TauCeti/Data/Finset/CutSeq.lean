/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.Data.Finset.GapIndex
import TauCeti.Data.Fin.PrefixCount
import TauCeti.Order.Fin.Basic

/-!
# The cut sequence of a finite set of natural numbers

A finite set `T = {t₁ < ⋯ < t_k}` of natural numbers cuts the interval from `0` to `n` at the points
`t₁, …, t_k`. Its *cut sequence* `T.cutSeq n` is the sequence `(0, t₁, …, t_k, n)`, indexed by
`Fin (#T + 2)`. The definition makes sense for every `n`; the sequence is weakly increasing exactly
when no element of `T` exceeds `n` (`Finset.monotone_cutSeq_iff`), and strictly increasing exactly
when `0 < n` and the cut points lie strictly between `0` and `n` (`Finset.strictMono_cutSeq_iff`).

Cut sequences index the products over the gaps of a set of cut points, such as the multinomial
coefficients counting the permutations whose descents lie in a given set, and the determinants
obtained from such products by inclusion–exclusion.

They also describe the cuts of `{0, …, n - 1}` into consecutive blocks, some of which may be empty.
The index of the block containing `i` is the gap number `T.gapIndex (i + 1)`, which counts the cut
points that are at most `i`; `Finset.gapIndex_eq_iff_cutSeq` describes the blocks, and
`Finset.card_filter_gapIndex_add_one_eq` says that, if no element of `T` exceeds `n`, each has the
size of the corresponding gap of the cut sequence. In that case the gaps add up to `n`
(`Finset.sum_cutSeq_succ_sub_castSucc`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press,
  2012, §2.2, the convention `s₀ = 0`, `s_{k+1} = n` of Proposition 2.2.6.
* C. Defant, *EnumerativeCombinatorics*, a formalization of Stanley's book in Lean 4,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0). The same sequence, for cut points in
  `Fin n` and with values read off a list, is `EnumerativeCombinatorics.boundarySeq` in
  `EnumerativeCombinatorics/Definitions.lean`; the insertion lemmas are the counterparts, for a new
  largest cut point, of `EnumerativeCombinatorics.shiftedSort_insert` and of the product recursion
  in `EnumerativeCombinatorics.hessDet_shiftedSort`, in
  `EnumerativeCombinatorics/InclusionExclusion/Determinant.lean`. The sum of the gaps is
  `sum_gaps_of_forall_le` in `EnumerativeCombinatorics/IncidenceAlgebra/RankSelection.lean`, proved
  here from the sizes of the blocks instead of by induction.
-/

public section

namespace Finset

/-- The cut sequence `(0, t₁, …, t_k, n)` of a finite set `T = {t₁ < ⋯ < t_k}` of natural
numbers. -/
def cutSeq (T : Finset ℕ) (n : ℕ) : Fin (#T + 2) → ℕ :=
  Fin.cons 0 (Fin.snoc (T.orderEmbOfFin rfl) n)

variable (T : Finset ℕ) (n : ℕ)

theorem cutSeq_def : T.cutSeq n = Fin.cons 0 (Fin.snoc (T.orderEmbOfFin rfl) n) :=
  (rfl)

/-- The cut sequence with its last term split off. -/
theorem cutSeq_eq_snoc_cons :
    T.cutSeq n = Fin.snoc (Fin.cons 0 (T.orderEmbOfFin rfl) : Fin (#T + 1) → ℕ) n := by
  rw [cutSeq_def, Fin.cons_snoc_eq_snoc_cons]

@[simp] theorem cutSeq_zero : T.cutSeq n 0 = 0 := by
  rw [cutSeq_def, Fin.cons_zero]

@[simp] theorem cutSeq_last : T.cutSeq n (Fin.last (#T + 1)) = n := by
  rw [cutSeq_eq_snoc_cons, Fin.snoc_last]

/-- The inner terms of the cut sequence of `T` are the elements of `T` in increasing order. -/
@[simp] theorem cutSeq_succ_castSucc (i : Fin #T) :
    T.cutSeq n i.castSucc.succ = T.orderEmbOfFin rfl i := by
  rw [cutSeq_def, Fin.cons_succ, Fin.snoc_castSucc]

@[simp] theorem range_cutSeq : Set.range (T.cutSeq n) = insert 0 (insert n (T : Set ℕ)) := by
  rw [cutSeq_def, Fin.range_cons, Fin.range_snoc, range_orderEmbOfFin]

variable {T n}

/-- The cut sequence in terms of an enumeration of `T` by `Fin k`, for any `k` equal to the
cardinality of `T`. -/
theorem cutSeq_apply_of_card_eq {k : ℕ} (h : #T = k) (i : Fin (#T + 2)) :
    T.cutSeq n i =
      (Fin.cons 0 (Fin.snoc (T.orderEmbOfFin h) n) : Fin (k + 2) → ℕ) (i.cast (by rw [h])) := by
  subst h
  rw [cutSeq_def, Fin.cast_eq_self]

theorem cutSeq_empty (n : ℕ) (i : Fin (#(∅ : Finset ℕ) + 2)) :
    (∅ : Finset ℕ).cutSeq n i = ![0, n] (i.cast (by rw [card_empty])) := by
  rw [cutSeq_apply_of_card_eq card_empty]
  cases i.cast _ using Fin.cases with
  | zero => simp
  | succ j => cases j using Fin.lastCases with
    | last =>
      rw [Fin.cons_succ, Fin.snoc_last]
      simp
    | cast j => exact j.elim0

theorem cutSeq_singleton (t n : ℕ) (i : Fin (#{t} + 2)) :
    ({t} : Finset ℕ).cutSeq n i = ![0, t, n] (i.cast (by rw [card_singleton])) := by
  rw [cutSeq_apply_of_card_eq (card_singleton t)]
  cases i.cast _ using Fin.cases with
  | zero => simp
  | succ j => cases j using Fin.lastCases with
    | last =>
      rw [Fin.cons_succ, Fin.snoc_last]
      simp
    | cast j => simp [Fin.fin_one_eq_zero j]

theorem monotone_cutSeq_iff : Monotone (T.cutSeq n) ↔ ∀ t ∈ T, t ≤ n := by
  refine ⟨fun h t ht ↦ ?_, fun hT ↦ ?_⟩
  · obtain ⟨i, rfl⟩ : t ∈ Set.range (T.cutSeq n) := by simp [ht]
    simpa using h (Fin.le_last i)
  rw [cutSeq_def]
  exact monotone_iff_forall_lt.2 <| (Fin.liftFun_cons (· ≤ ·)).2 ⟨fun _ ↦ Nat.zero_le _,
    monotone_iff_forall_lt.1 <| Fin.monotone_snoc (T.orderEmbOfFin rfl).monotone
      fun i ↦ hT _ (T.orderEmbOfFin_mem rfl i)⟩

theorem strictMono_cutSeq_iff : StrictMono (T.cutSeq n) ↔ 0 < n ∧ T ⊆ Ioo 0 n := by
  refine ⟨fun h ↦ ⟨by simpa using h (Fin.last_pos (n := #T)), fun t ht ↦ ?_⟩, fun ⟨hn, hT⟩ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ : t ∈ Set.range (T.orderEmbOfFin rfl) := by simpa using ht
    have h₀ := h (Fin.succ_pos i.castSucc)
    have h₁ := h (Fin.castSucc_lt_last i.succ)
    simpa using And.intro h₀ h₁
  have h (i : Fin #T) := mem_Ioo.mp (hT (T.orderEmbOfFin_mem rfl i))
  rw [cutSeq_def, Fin.strictMono_cons]
  exact ⟨Fin.lastCases (by simpa using hn) fun i ↦ by simpa using (h i).1,
    Fin.strictMono_snoc (T.orderEmbOfFin rfl).strictMono fun i ↦ (h i).2⟩

/-- For `x ≤ n`, the gap number of `x` in `T` exceeds `l` exactly when the term of index `l + 1` of
the cut sequence of `T` lies strictly below `x`. -/
theorem lt_gapIndex_iff_cutSeq_succ_lt {x : ℕ} (hx : x ≤ n) (l : Fin (#T + 1)) :
    l < T.gapIndex x ↔ T.cutSeq n l.succ < x := by
  cases l using Fin.lastCases with
  | last => simp [hx.not_gt, (Fin.le_last _).not_gt]
  | cast l => rw [cutSeq_succ_castSucc, orderEmbOfFin_lt_iff_lt_gapIndex, Fin.lt_def,
      Fin.val_castSucc]

/-- For `0 < x ≤ n`, the gap number of `x` in `T` is `l` exactly when `x` lies in the half-open
interval `(s_l, s_{l+1}]`, with `(s₀, …, s_{k+1})` the cut sequence of `T`. -/
theorem gapIndex_eq_iff_cutSeq {x : ℕ} (hx₀ : 0 < x) (hx : x ≤ n) (l : Fin (#T + 1)) :
    T.gapIndex x = l ↔ T.cutSeq n l.castSucc < x ∧ x ≤ T.cutSeq n l.succ := by
  have hle : T.gapIndex x ≤ l ↔ x ≤ T.cutSeq n l.succ := by
    rw [← not_lt, lt_gapIndex_iff_cutSeq_succ_lt hx, not_lt]
  have hge : l ≤ T.gapIndex x ↔ T.cutSeq n l.castSucc < x := by
    cases l using Fin.cases with
    | zero => simp [hx₀]
    | succ l => rw [← Fin.succ_castSucc, ← lt_gapIndex_iff_cutSeq_succ_lt hx,
        Fin.castSucc_lt_iff_succ_le]
  rw [le_antisymm_iff, hle, hge, and_comm]

/-- **The sizes of the blocks of a cut sequence.** If no element of `T` exceeds `n`, then cutting
`{0, …, n - 1}` before each element of `T` gives blocks of sizes `s_{l+1} - s_l`, with
`(s₀, …, s_{k+1})` the cut sequence of `T`. The index of the block containing `i` is the number
`T.gapIndex (i + 1)` of cut points that are at most `i`. -/
theorem card_filter_gapIndex_add_one_eq (hT : ∀ t ∈ T, t ≤ n) (l : Fin (#T + 1)) :
    #{i : Fin n | T.gapIndex (i + 1) = l} = T.cutSeq n l.succ - T.cutSeq n l.castSucc := by
  have hle : T.cutSeq n l.succ ≤ n := by simpa using monotone_cutSeq_iff.2 hT (Fin.le_last l.succ)
  simp only [gapIndex_eq_iff_cutSeq (Nat.succ_pos _) (Nat.succ_le_of_lt (Fin.is_lt _)),
    Nat.lt_succ_iff, Nat.succ_le_iff, Fin.card_filter_le_val_lt, min_eq_right hle]

/-- If no element of `T` exceeds `n`, then the gaps of the cut sequence of `T` ending at `n` add up
to `n`: they are the sizes of the blocks into which `T` cuts `{0, …, n - 1}`. -/
theorem sum_cutSeq_succ_sub_castSucc (hT : ∀ t ∈ T, t ≤ n) :
    ∑ l : Fin (#T + 1), (T.cutSeq n l.succ - T.cutSeq n l.castSucc) = n := by
  simpa only [card_filter_gapIndex_add_one_eq hT, card_univ, Fintype.card_fin] using
    (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := univ)
      (f := fun i : Fin n ↦ T.gapIndex (i + 1)) (by simp)).symm

/-- Inserting a new largest cut point `m` cuts the last gap of the cut sequence ending at `n`: the
new sequence is the cut sequence of `T` ending at `m`, followed by `n`. -/
theorem cutSeq_insert_of_forall_lt {m : ℕ} (hm : ∀ t ∈ T, t < m) (n : ℕ)
    (i : Fin (#(insert m T) + 2)) :
    (insert m T).cutSeq n i = (Fin.snoc (T.cutSeq m) n : Fin (#T + 3) → ℕ)
      (i.cast (by rw [card_insert_of_notMem fun h ↦ (hm m h).false])) := by
  have hc : #(insert m T) = #T + 1 := card_insert_of_notMem fun h ↦ (hm m h).false
  have he : Fin.snoc (T.orderEmbOfFin rfl) m = (insert m T).orderEmbOfFin hc := by
    refine orderEmbOfFin_unique hc (Fin.lastCases (by simp) fun i ↦ ?_)
      (Fin.strictMono_snoc (T.orderEmbOfFin rfl).strictMono
        fun i ↦ hm _ (T.orderEmbOfFin_mem rfl i))
    simp [T.orderEmbOfFin_mem rfl i]
  rw [cutSeq_apply_of_card_eq hc, ← he, cutSeq_def T, Fin.cons_snoc_eq_snoc_cons]

/-- The cut sequence of `∅` has the single gap from `0` to `n`. -/
@[to_additive /-- The cut sequence of `∅` has the single gap from `0` to `n`. -/]
theorem prod_cutSeq_empty {M : Type*} [CommMonoid M] (n : ℕ) (e : ℕ → ℕ → M) :
    ∏ i : Fin (#(∅ : Finset ℕ) + 1),
      e ((∅ : Finset ℕ).cutSeq n i.castSucc) ((∅ : Finset ℕ).cutSeq n i.succ) = e 0 n := by
  have : Subsingleton (Fin (#(∅ : Finset ℕ) + 1)) := Fin.subsingleton_iff_le_one.2 (by simp)
  have h : Fin.last #(∅ : Finset ℕ) = 0 := Subsingleton.elim _ _
  rw [Fintype.prod_subsingleton _ (Fin.last #(∅ : Finset ℕ)), Fin.succ_last, cutSeq_last, h,
    Fin.castSucc_zero, cutSeq_zero]

/-- Inserting a new largest cut point `m` replaces the last gap by the gaps ending at `m` and
starting at `m`, in a product over the gaps of the cut sequence. -/
@[to_additive /-- Inserting a new largest cut point `m` replaces the last gap by the gaps ending at
`m` and starting at `m`, in a sum over the gaps of the cut sequence. -/]
theorem prod_cutSeq_insert_of_forall_lt {M : Type*} [CommMonoid M] {m : ℕ} (hm : ∀ t ∈ T, t < m)
    (n : ℕ) (e : ℕ → ℕ → M) :
    ∏ i : Fin (#(insert m T) + 1),
        e ((insert m T).cutSeq n i.castSucc) ((insert m T).cutSeq n i.succ) =
      (∏ i : Fin (#T + 1), e (T.cutSeq m i.castSucc) (T.cutSeq m i.succ)) * e m n := by
  have hc : #(insert m T) + 1 = #T + 1 + 1 := by
    rw [card_insert_of_notMem fun h ↦ (hm m h).false]
  simp only [cutSeq_insert_of_forall_lt hm]
  rw [← (finCongr hc).symm.prod_comp, Fin.prod_univ_castSucc]
  simp [← Fin.castSucc_succ]

/-- The cut sequence of `{1, …, k}` in `[0, k + 1]` is `(0, 1, …, k + 1)`. -/
@[simp] theorem cutSeq_Icc_one (k : ℕ) (i : Fin (#(Icc 1 k) + 2)) :
    (Icc 1 k).cutSeq (k + 1) i = i := by
  have hc : #(Icc 1 k) = k := by simp
  have he : (fun i : Fin k ↦ (i : ℕ) + 1) = (Icc 1 k).orderEmbOfFin hc :=
    orderEmbOfFin_unique hc (fun i ↦ mem_Icc.2 ⟨Nat.succ_pos i, i.isLt⟩) fun i j hij ↦ by
      simpa using hij
  rw [cutSeq_apply_of_card_eq hc, ← he, ← Fin.val_cast (by rw [hc]) i]
  cases i.cast (by rw [hc]) using Fin.cases with
  | zero => simp
  | succ j => cases j using Fin.lastCases <;> simp

end Finset
