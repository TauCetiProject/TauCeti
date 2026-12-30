/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Combinatorics.SetFamily.FractionalCover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.List.TakeDrop
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# The harmonic bound for greedy set cover

For a family of finite sets `S : ι → Finset α` with costs `c : ι → ℝ`, the greedy rule for set
cover repeatedly picks a set of least cost per newly covered element. A run of this rule is
recorded as a list `l` of indices, and the statements quantify over every list that obeys the
rule, so every way of breaking ties is covered.

The gain `gain S l j` of `j` after the list `l` is the number of elements of `S j` that lie in
no `S i` with `i ∈ l`. A list is greedy when each entry has positive gain over the entries
before it and, among all indices, the least cost per newly covered element; the comparison of
the ratios is written without division.

The main result is the harmonic bound of Johnson, Lovász and Chvátal: for nonnegative costs and
sets with at most `d` elements, a greedy list costs at most `H_d = 1 + 1/2 + ⋯ + 1/d` times any
fractional cover, and hence any cover. The proof prices each element covered by the entry `j₀`
at `c j₀ / gain S p j₀`, where `p` lists the entries before `j₀`, so that the prices sum to the
cost of the list. The prices on a set `S j` sum to at most `H_{#(S j)} * c j`, and weak duality
for fractional covers then gives the bound.

## Main definitions

* `TauCeti.gain S l j`: the number of elements of `S j` covered by no entry of `l`.
* `TauCeti.IsGreedy c S l`: every entry of `l` has positive gain over the entries before it and
  the least cost per newly covered element.

## Main statements

* `TauCeti.isGreedy_append_singleton_iff`: `l ++ [i]` is greedy exactly when `l` is and `i` is a
  greedy choice after `l`.
* `TauCeti.IsGreedy.nodup`: a greedy list has no repeated entry.
* `TauCeti.IsGreedy.exists_append_singleton_of_gain_pos`: if finitely many indices have
  positive gain, at least one does, and zero-gain indices have nonnegative costs, the greedy list
  admits a further greedy step.
* `TauCeti.IsGreedy.exists_extension_cover`: if finitely many indices have positive gain and costs
  are nonnegative, a greedy list extends to a greedy list after which every gain is zero.
* `TauCeti.IsGreedy.exists_price`: the prices of a greedy list.
* `TauCeti.IsGreedy.sum_cost_le_harmonic_mul`: the harmonic bound against fractional covers.
* `TauCeti.IsGreedy.sum_cost_le_harmonic_mul_finsum`: the harmonic bound against covers.
* `TauCeti.IsGreedy.length_le_harmonic_mul_card`: for unit costs, a greedy list has at most
  `H_d` times as many entries as any cover has sets.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, §1.6, Theorems 1.11 and 1.12, pp. 25 to 26.
* D. S. Johnson, *Approximation algorithms for combinatorial problems*, J. Comput. System Sci.
  9 (1974), 256-278.
* L. Lovász, *On the ratio of optimal integral and fractional covers*, Discrete Math. 13 (1975),
  383-390.
* V. Chvátal, *A greedy heuristic for the set-covering problem*, Math. Oper. Res. 4 (1979),
  233-235.
-/

public section

namespace TauCeti

open Finset

variable {ι α : Type*} [DecidableEq α] {S : ι → Finset α} {c : ι → ℝ} {l : List ι} {i j : ι}

/-- The gain of `j` after the list `l`: the number of elements of `S j` that lie in no set
`S i` with `i ∈ l`, that is, the number of elements that `j` covers anew after `l`. -/
def gain (S : ι → Finset α) (l : List ι) (j : ι) : ℕ :=
  #{e ∈ S j | ∀ i ∈ l, e ∉ S i}

/-- The defining formula of `gain`. -/
theorem gain_def : gain S l j = #{e ∈ S j | ∀ i ∈ l, e ∉ S i} := (rfl)

/-- Before any choice, the gain of a set is its number of elements. -/
@[simp]
theorem gain_nil : gain S [] j = #(S j) := by
  simp [gain_def]

/-- The gain of a set is at most its number of elements. -/
theorem gain_le_card : gain S l j ≤ #(S j) :=
  card_filter_le _ _

/-- The gain of `j` after `l` is zero exactly when the entries of `l` cover every element of
`S j`. -/
theorem gain_eq_zero_iff : gain S l j = 0 ↔ ∀ e ∈ S j, ∃ i ∈ l, e ∈ S i := by
  simp [gain_def, filter_eq_empty_iff]

/-- The gain of `j` after `l` is positive exactly when some element of `S j` is covered by no
entry of `l`. -/
theorem gain_pos_iff : 0 < gain S l j ↔ ∃ e ∈ S j, ∀ i ∈ l, e ∉ S i := by
  simpa [Nat.pos_iff_ne_zero] using gain_eq_zero_iff.not

/-- The gain of an entry of `l` after `l` is zero. -/
theorem gain_eq_zero_of_mem (hj : j ∈ l) : gain S l j = 0 :=
  gain_eq_zero_iff.2 fun _ he ↦ ⟨j, hj, he⟩

/-- Appending `i` to `l` lowers the gain of `j` by the number of elements of `S j` that `i`
covers anew after `l`. -/
theorem gain_append_singleton_add_card :
    gain S (l ++ [i]) j + #{e ∈ S j | (∀ k ∈ l, e ∉ S k) ∧ e ∈ S i} = gain S l j := by
  rw [gain_def, gain_def, ← card_filter_add_card_filter_not (s := {e ∈ S j | ∀ k ∈ l, e ∉ S k})
    (· ∈ S i), filter_filter, filter_filter, add_comm]
  simp [or_imp, forall_and]

/-- Appending an index to `l` does not raise any gain. -/
theorem gain_append_singleton_le : gain S (l ++ [i]) j ≤ gain S l j := by
  have := gain_append_singleton_add_card (S := S) (l := l) (i := i) (j := j)
  omega

/-- A list `l` of indices is greedy for the costs `c` when every entry `l[k]` covers an element
that the entries before it do not cover, and has the least cost per newly covered element:
`c l[k] * gain S p j ≤ c j * gain S p l[k]` for every index `j`, where `p = l.take k`.
The comparison is written without division; it expresses the greedy rule for nonnegative costs,
and an index `j` with no new element then satisfies it automatically. -/
def IsGreedy (c : ι → ℝ) (S : ι → Finset α) (l : List ι) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length), 0 < gain S (l.take k) l[k] ∧
    ∀ j, c l[k] * gain S (l.take k) j ≤ c j * gain S (l.take k) l[k]

/-- The defining property of a greedy list. -/
theorem isGreedy_iff : IsGreedy c S l ↔ ∀ (k : ℕ) (hk : k < l.length),
    0 < gain S (l.take k) l[k] ∧ ∀ j, c l[k] * gain S (l.take k) j ≤ c j * gain S (l.take k) l[k] :=
  Iff.rfl

/-- The empty list is greedy. -/
@[simp]
theorem isGreedy_nil : IsGreedy c S [] := by
  simp [isGreedy_iff]

/-- `l ++ [i]` is greedy exactly when `l` is greedy and `i` covers an element that the entries
of `l` do not, at the least cost per newly covered element. -/
theorem isGreedy_append_singleton_iff : IsGreedy c S (l ++ [i]) ↔
    IsGreedy c S l ∧ 0 < gain S l i ∧ ∀ j, c i * gain S l j ≤ c j * gain S l i :=
  List.forall_take_getElem_append_singleton_iff
    (P := fun l i ↦ 0 < gain S l i ∧ ∀ j, c i * gain S l j ≤ c j * gain S l i)

/-- An initial segment of a greedy list is greedy. -/
theorem IsGreedy.take (hl : IsGreedy c S l) (n : ℕ) : IsGreedy c S (l.take n) :=
  isGreedy_iff.2 <| List.forall_take_getElem_take
    (P := fun p i ↦ 0 < gain S p i ∧ ∀ j, c i * gain S p j ≤ c j * gain S p i)
    (isGreedy_iff.1 hl) n

/-- A greedy list has no repeated entry: an entry has no new element after its first
occurrence. -/
theorem IsGreedy.nodup (hl : IsGreedy c S l) : l.Nodup := by
  induction l using List.reverseRec with
  | nil => exact List.nodup_nil
  | append_singleton l i ih =>
    obtain ⟨hl, hi, -⟩ := isGreedy_append_singleton_iff.1 hl
    rw [← List.concat_eq_append, List.nodup_concat]
    exact ⟨fun h ↦ (gain_eq_zero_of_mem h).not_gt hi, ih hl⟩

/-- A greedy list has length at most the number of elements in any finite set containing
all sets chosen by the list. Each appended index contributes an element not covered earlier. -/
theorem IsGreedy.length_le_card_of_subset (hl : IsGreedy c S l) (U : Finset α)
    (hU : ∀ j ∈ l, S j ⊆ U) : l.length ≤ U.card := by
  classical
  have hcount : l.length ≤ (l.toFinset.biUnion S).card := by
    clear hU
    induction l using List.reverseRec with
    | nil => simp
    | append_singleton l i ih =>
      obtain ⟨hl, hi, -⟩ := isGreedy_append_singleton_iff.1 hl
      obtain ⟨e, he, hnot⟩ := gain_pos_iff.mp hi
      have hsub : l.toFinset.biUnion S ⊆ (l ++ [i]).toFinset.biUnion S := by
        intro a ha
        obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp ha
        have hj' : j ∈ (l ++ [i]).toFinset :=
          List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hj)))
        exact Finset.mem_biUnion.mpr ⟨j, hj', haj⟩
      have hnew : e ∈ (l ++ [i]).toFinset.biUnion S :=
        Finset.mem_biUnion.mpr ⟨i, by simp, he⟩
      have hold : e ∉ l.toFinset.biUnion S := by
        intro hm
        obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp hm
        exact hnot j (List.mem_toFinset.mp hj) hej
      have hstrict : l.toFinset.biUnion S ⊂ (l ++ [i]).toFinset.biUnion S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
        intro heq
        rw [heq] at hold
        exact hold hnew
      have hlt := Finset.card_lt_card hstrict
      have hle := ih hl
      simp only [List.length_append, List.length_singleton]
      omega
  refine hcount.trans (Finset.card_le_card ?_)
  intro e he
  obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp he
  exact hU j (List.mem_toFinset.mp hj) hej

/-- A greedy list selects at most as many sets as there are distinct elements in the family. -/
theorem IsGreedy.length_le_card_biUnion [Fintype ι] (hl : IsGreedy c S l) :
    l.length ≤ (Finset.univ.biUnion S).card :=
  hl.length_le_card_of_subset _ (fun j _ _ he ↦
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, he⟩)

/-- If finitely many indices have positive gain after a greedy list `l`, at least one does,
and every zero-gain index has nonnegative cost, then `l` admits a further greedy step. -/
theorem IsGreedy.exists_append_singleton_of_gain_pos (hl : IsGreedy c S l)
    (hfin : {j : ι | 0 < gain S l j}.Finite)
    (hc : ∀ j, gain S l j = 0 → 0 ≤ c j) (hpos : ∃ j, 0 < gain S l j) :
    ∃ i, IsGreedy c S (l ++ [i]) := by
  obtain ⟨i, hi, hmin⟩ :=
    Set.exists_min_image {j | 0 < gain S l j} (fun j ↦ c j / gain S l j) hfin hpos
  have hiPos : 0 < gain S l i := hi
  refine ⟨i, isGreedy_append_singleton_iff.mpr ⟨hl, hiPos, fun j ↦ ?_⟩⟩
  by_cases hj : 0 < gain S l j
  · exact (div_le_div_iff₀ (Nat.cast_pos.mpr hiPos) (Nat.cast_pos.mpr hj)).mp (hmin j hj)
  · have hjzero : gain S l j = 0 := Nat.eq_zero_of_not_pos hj
    rw [hjzero, Nat.cast_zero, mul_zero]
    exact mul_nonneg (hc j hjzero) (Nat.cast_nonneg _)

/-- If finitely many indices have positive gain after a greedy list `l` and all costs `c` are
nonnegative, then `l` is a prefix of a greedy list after which every gain is zero, so its entries
cover every element of the family `S`. -/
theorem IsGreedy.exists_extension_cover (hl : IsGreedy c S l)
    (hfin : {j : ι | 0 < gain S l j}.Finite) (hc : ∀ j, 0 ≤ c j) :
    ∃ L : List ι, l <+: L ∧ IsGreedy c S L ∧ ∀ j, gain S L j = 0 := by
  classical
  let choices (L : List ι) : Set ι := {j | 0 < gain S L j}
  let candidates : Set (List ι) := {L | l <+: L ∧ IsGreedy c S L ∧ (choices L).Finite}
  have hnonempty : candidates.Nonempty := ⟨l, List.prefix_refl l, hl, hfin⟩
  obtain ⟨L, ⟨hp, hL, hfinite⟩, hmin⟩ :=
    (measure fun L ↦ (choices L).ncard).wf.has_min candidates hnonempty
  refine ⟨L, hp, hL, fun j ↦ Nat.eq_zero_of_not_pos fun hj ↦ ?_⟩
  obtain ⟨i, hi⟩ := hL.exists_append_singleton_of_gain_pos hfinite (fun k _ ↦ hc k) ⟨j, hj⟩
  have hsub : choices (L ++ [i]) ⊆ choices L :=
    fun _ hk ↦ lt_of_lt_of_le hk gain_append_singleton_le
  have hiMem : i ∈ choices L := (isGreedy_append_singleton_iff.mp hi).2.1
  have hiZero : gain S (L ++ [i]) i = 0 := gain_eq_zero_of_mem (by simp)
  have hssub : choices (L ++ [i]) ⊂ choices L :=
    (Set.ssubset_iff_of_subset hsub).2 ⟨i, hiMem, fun h ↦ (Nat.ne_of_gt h) hiZero⟩
  exact hmin (L ++ [i]) ⟨hp.trans (List.prefix_append L [i]), hi, hfinite.subset hsub⟩
    (Set.ncard_lt_ncard hssub hfinite)

/-- The price of the elements newly covered at a greedy step, compared with the cost of the set
`S j`. If the entry has cost `a` and gain `g`, and `S j` loses `r - r'` of its `r` uncovered
elements at this step, then the greedy rule `a * r ≤ b * g` bounds their total price
`(r - r') * (a / g)` by `b * (H_r - H_r')`, where `b ≥ 0` is the cost of `S j`. -/
private theorem natCast_sub_mul_div_le_mul_harmonic_sub {g r r' : ℕ} {a b : ℝ} (hb : 0 ≤ b)
    (hab : a * r ≤ b * g) (hr : r' ≤ r) :
    ((r : ℝ) - r') * (a / g) ≤ b * (harmonic r - harmonic r') := by
  have hH0 : (0 : ℝ) ≤ harmonic r - harmonic r' := by
    exact_mod_cast sub_nonneg.2 (harmonic_monotone hr)
  rcases hr.eq_or_lt with rfl | hlt
  · simp
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simpa using mul_nonneg hb hH0
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le r').trans_lt hlt
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hH : ((r : ℝ) - r') ≤ r * ((harmonic r : ℝ) - harmonic r') := by
    exact_mod_cast natCast_sub_le_mul_harmonic_sub r r'
  calc ((r : ℝ) - r') * (a / g) ≤ ((r : ℝ) - r') * (b / r) :=
        mul_le_mul_of_nonneg_left (by rwa [div_le_div_iff₀ hg0 hr0])
          (sub_nonneg.2 (by exact_mod_cast hr))
    _ = b * (((r : ℝ) - r') / r) := by ring
    _ ≤ b * (harmonic r - harmonic r') :=
        mul_le_mul_of_nonneg_left (by rwa [div_le_iff₀ hr0, mul_comm]) hb

/-- The prices of a greedy list, for nonnegative costs. Some nonnegative prices `y` on the
elements vanish on the elements no entry of `l` covers, sum over the elements of the system to
the cost of `l`, and sum over each set `S j` to at most `c j * (H_{#(S j)} - H_g)`, where `g` is
the gain of `j` after `l`. -/
theorem IsGreedy.exists_price [Fintype ι] (hc : ∀ j, 0 ≤ c j) (hl : IsGreedy c S l) :
    ∃ y : α → ℝ, (∀ e, 0 ≤ y e) ∧ (∀ e, (∀ i ∈ l, e ∉ S i) → y e = 0) ∧
      ∑ e ∈ univ.biUnion S, y e = (l.map c).sum ∧
      ∀ j, ∑ e ∈ S j, y e ≤ c j * ((harmonic #(S j) : ℝ) - harmonic (gain S l j)) := by
  induction l using List.reverseRec with
  | nil => exact ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, by simp, fun j ↦ by simp⟩
  | append_singleton l i ih =>
    obtain ⟨hl, hi, hmin⟩ := isGreedy_append_singleton_iff.1 hl
    obtain ⟨y, hy0, hyl, hysum, hyS⟩ := ih hl
    -- The elements that `i` covers anew are priced at `c i / gain S l i`.
    set N : Finset α := {e ∈ S i | ∀ k ∈ l, e ∉ S k} with hN
    have hNi : N ⊆ S i := filter_subset _ _
    have hNcard : #N = gain S l i := (gain_def).symm
    refine ⟨fun e ↦ y e + if e ∈ N then c i / gain S l i else 0, fun e ↦ ?_, fun e he ↦ ?_, ?_,
      fun j ↦ ?_⟩
    · exact add_nonneg (hy0 e) (by split_ifs <;> positivity [hc i])
    · simp only [List.mem_append, List.mem_singleton] at he
      have heN : e ∉ N := fun h ↦ he i (.inr rfl) (hNi h)
      simp [hyl e fun k hk ↦ he k (.inl hk), heN]
    · have hU : univ.biUnion S ∩ N = N :=
        inter_eq_right.2 (hNi.trans (subset_biUnion_of_mem S (mem_univ i)))
      have hg : (gain S l i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
      simp [sum_add_distrib, hysum, sum_ite_mem, hU, hNcard, mul_div_cancel₀ _ hg]
    · -- `S j` loses the elements of `S j ∩ N` at this step.
      have hjN : S j ∩ N = {e ∈ S j | (∀ k ∈ l, e ∉ S k) ∧ e ∈ S i} := by
        ext e
        simp [hN, and_comm]
      have hgain : (#(S j ∩ N) : ℝ) = gain S l j - gain S (l ++ [i]) j := by
        rw [hjN, ← gain_append_singleton_add_card (i := i), Nat.cast_add, add_sub_cancel_left]
      have hstep := natCast_sub_mul_div_le_mul_harmonic_sub (hc j) (hmin j)
        (gain_append_singleton_le (i := i))
      calc ∑ e ∈ S j, (y e + if e ∈ N then c i / gain S l i else 0)
          = ∑ e ∈ S j, y e + ((gain S l j : ℝ) - gain S (l ++ [i]) j) * (c i / gain S l i) := by
            simp only [sum_add_distrib, sum_ite_mem, sum_const, nsmul_eq_mul, hgain]
        _ ≤ c j * ((harmonic #(S j) : ℝ) - harmonic (gain S (l ++ [i]) j)) := by
            linarith [hyS j]

/-- The harmonic bound (Johnson, Lovász, Chvátal). For nonnegative costs and sets with at most
`d` elements, a greedy list costs at most `H_d` times any fractional cover. -/
theorem IsGreedy.sum_cost_le_harmonic_mul [Fintype ι] (hc : ∀ j, 0 ≤ c j) {d : ℕ}
    (hd : ∀ j, #(S j) ≤ d) (hl : IsGreedy c S l) {x : ι → ℝ} (hx : IsFractionalCover S x) :
    (l.map c).sum ≤ harmonic d * ∑ j, c j * x j := by
  obtain ⟨y, hy0, -, hysum, hyS⟩ := hl.exists_price hc
  rw [← hysum, mul_sum]
  refine (hx.sum_le_sum_mul (c := fun j ↦ harmonic d * c j) (fun e _ ↦ hy0 e)
    fun j ↦ (hyS j).trans ?_).trans_eq (sum_congr rfl fun j _ ↦ mul_assoc _ _ _)
  have hH : (harmonic #(S j) : ℝ) ≤ harmonic d := by exact_mod_cast harmonic_monotone (hd j)
  have hH0 : (0 : ℝ) ≤ harmonic (gain S l j) := Rat.cast_nonneg.2 (harmonic_nonneg _)
  nlinarith [hc j]

/-- The harmonic bound against covers. For nonnegative costs and sets with at most `d`
elements, a greedy list costs at most `H_d` times the cost of any set `J` of indices whose sets
cover every element of the system. -/
theorem IsGreedy.sum_cost_le_harmonic_mul_finsum [Finite ι] (hc : ∀ j, 0 ≤ c j) {d : ℕ}
    (hd : ∀ j, #(S j) ≤ d) (hl : IsGreedy c S l) {J : Set ι}
    (hJ : ∀ j, ∀ e ∈ S j, ∃ i ∈ J, e ∈ S i) :
    (l.map c).sum ≤ harmonic d * ∑ᶠ i ∈ J, c i := by
  have := Fintype.ofFinite ι
  obtain ⟨x, hx, hxc⟩ := exists_isFractionalCover_sum_mul_eq hJ c
  exact hxc ▸ hl.sum_cost_le_harmonic_mul hc hd hx

/-- The harmonic bound for unit costs (Johnson, Lovász). If the sets have at most `d` elements,
a list that greedily covers as many new elements as possible has at most `H_d` times as many
entries as any set `J` of indices whose sets cover every element of the system. -/
theorem IsGreedy.length_le_harmonic_mul_card [Finite ι] {d : ℕ} (hd : ∀ j, #(S j) ≤ d)
    (hl : IsGreedy 1 S l) {J : Finset ι} (hJ : ∀ j, ∀ e ∈ S j, ∃ i ∈ J, e ∈ S i) :
    (l.length : ℝ) ≤ harmonic d * #J := by
  have h := hl.sum_cost_le_harmonic_mul_finsum (J := J) (fun _ ↦ zero_le_one) hd
    (by simpa using hJ)
  rw [finsum_mem_coe_finset] at h
  simpa using h

end TauCeti
