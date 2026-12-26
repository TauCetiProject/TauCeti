/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Sort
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

They also describe the cuts of `{0, …, n - 1}` into consecutive blocks, some of which may be empty:
`Finset.exists_monotone_card_filter_eq_cutSeq_sub` gives the word that records the block of each
element, in which each block has the size of the corresponding gap.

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
  `EnumerativeCombinatorics/InclusionExclusion/Determinant.lean`.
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

/-- **The blocks of a cut sequence.** If no element of `T` exceeds `n`, then cutting
`{0, …, n - 1}` before each element of `T` gives a weakly increasing word `g`, whose value at `i` is
the index of the block containing `i`: the letter `l` occurs `s_{l+1} - s_l` times, with
`(s₀, …, s_{k+1})` the cut sequence of `T`, and `g` goes up from `j - 1` to `j` exactly when
`j ∈ T`. -/
theorem exists_monotone_card_filter_eq_cutSeq_sub (hT : ∀ t ∈ T, t ≤ n) :
    ∃ g : Fin n → Fin (#T + 1), Monotone g ∧
      (∀ l, #{i | g i = l} = T.cutSeq n l.succ - T.cutSeq n l.castSucc) ∧
      ∀ i j : Fin n, (j : ℕ) = i + 1 → (g i < g j ↔ (j : ℕ) ∈ T) := by
  have hmono := monotone_cutSeq_iff.2 hT
  -- The index of the block of `i` is the number of cut points `s₁, s₂, …` that are at most `i`.
  have hcount (i : Fin n) (l : Fin (#T + 1)) :
      (l : ℕ) < #{j : Fin (#T + 1) | T.cutSeq n j.succ ≤ i} ↔ T.cutSeq n l.succ ≤ i :=
    Tuple.lt_card_le_iff_apply_le_of_monotone (hmono.comp Fin.strictMono_succ.monotone)
  have hlt (i : Fin n) : #{j : Fin (#T + 1) | T.cutSeq n j.succ ≤ i} < #T + 1 := by
    have := (hcount i (Fin.last _)).not
    simp only [Fin.succ_last, cutSeq_last, Fin.val_last] at this
    omega
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin (#T + 1), ∀ i l, l < g i ↔ T.cutSeq n l.succ ≤ i :=
    ⟨fun i ↦ ⟨_, hlt i⟩, hcount⟩
  refine ⟨g, fun i j hij ↦ le_of_forall_lt fun l hl ↦ ?_, fun l ↦ ?_, fun i j hij ↦ ?_⟩
  · exact (hg j l).2 (((hg i l).1 hl).trans hij)
  · have hl (i : Fin n) : g i = l ↔ T.cutSeq n l.castSucc ≤ i ∧ (i : ℕ) < T.cutSeq n l.succ := by
      rw [← not_le, ← hg, not_lt, eq_comm, le_antisymm_iff, and_congr_left_iff]
      intro _
      cases l using Fin.cases with
      | zero => simp
      | succ l => rw [← Fin.succ_castSucc, ← hg, Fin.castSucc_lt_iff_succ_le]
    have hle : T.cutSeq n l.succ ≤ n := by simpa using hmono (Fin.le_last l.succ)
    simp only [hl, Fin.card_filter_le_val_lt, min_eq_right hle]
  · have hmem : (j : ℕ) ∈ T ↔ ∃ l : Fin (#T + 1), T.cutSeq n l.succ = j := by
      have h : (j : ℕ) ∈ Set.range (T.cutSeq n) ↔ (j : ℕ) ∈ T := by
        rw [range_cutSeq]
        simp [hij, (hij ▸ j.isLt).ne]
      rw [← h, Set.mem_range, Fin.exists_fin_succ, cutSeq_zero, or_iff_right (by omega)]
    rw [hmem]
    refine ⟨fun h ↦ ⟨g i, ?_⟩, fun ⟨l, hl⟩ ↦ ?_⟩
    · have h₁ := (hg j _).1 h
      have h₂ := (hg i (g i)).not.1 (lt_irrefl _)
      omega
    · exact (not_lt.1 ((hg i l).not.2 (by omega))).trans_lt ((hg j l).2 hl.le)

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
    orderEmbOfFin_unique hc (by simp [Nat.succ_le_iff]) fun i j hij ↦ by simpa using hij
  rw [cutSeq_apply_of_card_eq hc, ← he, ← Fin.val_cast (by rw [hc]) i]
  cases i.cast (by rw [hc]) using Fin.cases with
  | zero => simp
  | succ j => cases j using Fin.lastCases <;> simp

end Finset
