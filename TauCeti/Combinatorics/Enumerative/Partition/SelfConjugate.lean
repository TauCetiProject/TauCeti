/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import TauCeti.Combinatorics.Young.DropHook

/-!
# Self-conjugate partitions

A partition is self-conjugate when it equals its conjugate, that is, when its Young diagram is
symmetric about the diagonal. The number of self-conjugate partitions of `n` equals the number of
partitions of `n` into distinct odd parts (fold each diagonal hook into one odd part), and their
generating function is `∏_{i ≥ 0} (1 + q^{2i+1})`.

The bijection goes through Frobenius coordinates: a symmetric Young diagram is determined by the
arm lengths `t` of its diagonal cells, a finite set `T` of naturals, and the hook with arm `t` has
`2t + 1` cells. The symmetric diagram with arms `T` has the cell `(i, j)` exactly when
`min i j < #{t ∈ T | |i - j| ≤ t}`; removing its first row and column leaves the diagram with arms
`T` minus its largest element.

## Main definitions

* `YoungDiagram.ofArms T`: the symmetric Young diagram with Frobenius coordinates `(T | T)`.
* `Nat.Partition.selfConjugates n`: the self-conjugate partitions of `n`.

## Main results

* `YoungDiagram.card_ofArms`: `ofArms T` has `∑_{t ∈ T} (2t + 1)` cells.
* `YoungDiagram.ofArms_injective`, `YoungDiagram.exists_ofArms_eq`: `T ↦ ofArms T` is a bijection
  onto the symmetric Young diagrams.
* `Nat.Partition.card_selfConjugates_eq_card_oddDistincts`: self-conjugate partitions are
  equinumerous with partitions into distinct odd parts.
* `Nat.Partition.hasProd_oddDistincts`: the partitions into distinct odd parts have generating
  function `∏_{i ≥ 0} (1 + q^{2i+1})`.
* `Nat.Partition.hasProd_selfConjugates`: so do the self-conjugate partitions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Proposition 1.8.4 and (1.80).
* Ch. A. Charalambides, *Enumerative Combinatorics*, Chapman & Hall/CRC, 2002, Theorem 10.8.

The proofs are adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
file `COMB/Partitions/SelfConjugate.lean`.
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace YoungDiagram

/-! ### The symmetric diagram with given arms -/

/-- The number of elements of the finite set `T` of naturals that are at least `e`. -/
private def armCount (T : Finset ℕ) (e : ℕ) : ℕ :=
  #{t ∈ T | e ≤ t}

/-- Lowering the threshold from `y` to `x` increases `armCount` by at most `y - x`. -/
private theorem armCount_le_add (T : Finset ℕ) (x y : ℕ) :
    armCount T x ≤ armCount T y + (y - x) := by
  rw [armCount, armCount, ← Nat.card_Ico]
  calc #{t ∈ T | x ≤ t} ≤ #({t ∈ T | y ≤ t} ∪ Ico x y) := card_le_card fun t ht ↦ by
        obtain ⟨htT, hxt⟩ := mem_filter.mp ht
        rw [mem_union, mem_filter, mem_Ico]
        by_cases hyt : y ≤ t
        exacts [Or.inl ⟨htT, hyt⟩, Or.inr ⟨hxt, by omega⟩]
    _ ≤ _ := card_union_le _ _

/-- If every element of `T` is below `e`, then `armCount T e = 0`. -/
private theorem armCount_eq_zero {T : Finset ℕ} {e : ℕ} (h : ∀ t ∈ T, t < e) :
    armCount T e = 0 := by
  rw [armCount, card_eq_zero, filter_eq_empty_iff]
  exact fun t ht ↦ Nat.not_le.mpr (h t ht)

/-- Inserting a new element `t` into `T` raises `armCount T e` by one when `e ≤ t`. -/
private theorem armCount_insert {T : Finset ℕ} {t : ℕ} (ht : t ∉ T) (e : ℕ) :
    armCount (insert t T) e = armCount T e + if e ≤ t then 1 else 0 := by
  rw [armCount, armCount, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [ht])]
  · rfl

/-- `armCount T e = armCount T (e + 1) + [e ∈ T]`. -/
private theorem armCount_eq_armCount_succ_add (T : Finset ℕ) (e : ℕ) :
    armCount T e = armCount T (e + 1) + if e ∈ T then 1 else 0 := by
  have h : {t ∈ T | e ≤ t} = {t ∈ T | e + 1 ≤ t} ∪ {t ∈ T | t = e} := by
    ext t
    simp only [mem_filter, mem_union, ← and_or_left]
    exact and_congr_right fun _ ↦ by omega
  rw [armCount, armCount, h, card_union_of_disjoint (disjoint_filter.mpr fun _ _ _ ↦ by omega),
    filter_eq', apply_ite card, card_singleton, card_empty]

/-- The symmetric Young diagram with Frobenius coordinates `(T | T)`: its diagonal hooks have arm
and leg lengths the elements of `T`. A cell `(i, j)` belongs to it when
`min i j < #{t ∈ T | |i - j| ≤ t}`. -/
def ofArms (T : Finset ℕ) : YoungDiagram where
  cells := {c ∈ range (#T + T.sup id + 1) ×ˢ range (#T + T.sup id + 1) |
    min c.1 c.2 < armCount T (max c.1 c.2 - min c.1 c.2)}
  isLowerSet a b hba ha := by
    rw [mem_coe, mem_filter, mem_product, mem_range, mem_range] at ha ⊢
    obtain ⟨hb1, hb2⟩ := Prod.mk_le_mk.mp hba
    have := armCount_le_add T (max a.1 a.2 - min a.1 a.2) (max b.1 b.2 - min b.1 b.2)
    omega

private theorem mem_ofArms_iff {T : Finset ℕ} {c : ℕ × ℕ} :
    c ∈ ofArms T ↔ min c.1 c.2 < armCount T (max c.1 c.2 - min c.1 c.2) := by
  rw [← mem_cells]
  simp only [ofArms, mem_filter, mem_product, mem_range]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have h1 : armCount T (max c.1 c.2 - min c.1 c.2) ≤ #T := card_filter_le _ _
  obtain ⟨t, ht, hdt⟩ : ∃ t ∈ T, max c.1 c.2 - min c.1 c.2 ≤ t := by
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    rw [armCount_eq_zero hne] at h
    omega
  have := le_sup (f := id) ht
  rw [id] at this
  omega

/-- A cell `(i, j)` lies in the symmetric diagram with Frobenius coordinates `(T | T)` exactly
when `min i j` is less than the number of elements of `T` that are at least `|i - j|`. -/
theorem mem_ofArms {T : Finset ℕ} {c : ℕ × ℕ} :
    c ∈ ofArms T ↔ min c.1 c.2 < #{t ∈ T | max c.1 c.2 - min c.1 c.2 ≤ t} :=
  mem_ofArms_iff

/-- The diagram `ofArms T` is symmetric. -/
@[simp]
theorem transpose_ofArms (T : Finset ℕ) : (ofArms T).transpose = ofArms T :=
  SetLike.ext fun c ↦ by
    rw [mem_transpose, mem_ofArms_iff, mem_ofArms_iff, Prod.fst_swap, Prod.snd_swap, min_comm,
      max_comm]

private theorem mem_ofArms_add {T : Finset ℕ} {i e : ℕ} :
    (i, i + e) ∈ ofArms T ↔ i < armCount T e := by
  rw [mem_ofArms_iff, show min i (i + e) = i by omega, show max i (i + e) - i = e by omega]

/-- The map `T ↦ ofArms T` is injective. -/
theorem ofArms_injective : Function.Injective ofArms := by
  intro T T' h
  have hc (e : ℕ) : armCount T e = armCount T' e :=
    eq_of_forall_lt_iff fun i ↦ by rw [← mem_ofArms_add, ← mem_ofArms_add, h]
  ext t
  have h1 := armCount_eq_armCount_succ_add T t
  have h2 := armCount_eq_armCount_succ_add T' t
  rw [hc, hc] at h1
  split_ifs at h1 h2 <;> simp_all

section Insert

variable {T : Finset ℕ} {t : ℕ}

private theorem mem_ofArms_insert_zero_left (hT : ∀ s ∈ T, s < t) (j : ℕ) :
    (0, j) ∈ ofArms (insert t T) ↔ j ≤ t := by
  have hj := mem_ofArms_add (T := insert t T) (i := 0) (e := j)
  rw [zero_add, armCount_insert fun h ↦ (hT t h).false] at hj
  rw [hj]
  split_ifs with h
  · simp [h]
  · rw [armCount_eq_zero fun s hs ↦ by have := hT s hs; omega]
    simp [h]

private theorem dropHook_ofArms_insert (hT : ∀ s ∈ T, s < t) :
    dropHook (ofArms (insert t T)) = ofArms T := by
  refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
  rw [mem_dropHook, mem_ofArms_iff, mem_ofArms_iff, armCount_insert fun h ↦ (hT t h).false]
  dsimp only
  rw [show max (i + 1) (j + 1) - min (i + 1) (j + 1) = max i j - min i j by omega]
  split_ifs with h
  · omega
  · rw [armCount_eq_zero fun s hs ↦ by have := hT s hs; omega]
    omega

private theorem rowLen_ofArms_insert (hT : ∀ s ∈ T, s < t) :
    (ofArms (insert t T)).rowLen 0 = t + 1 :=
  eq_of_forall_lt_iff fun j ↦ by
    rw [← mem_iff_lt_rowLen, mem_ofArms_insert_zero_left hT, Nat.lt_succ_iff]

end Insert

/-- The number of cells of `ofArms T` is `∑_{t ∈ T} (2t + 1)`. -/
theorem card_ofArms (T : Finset ℕ) : (ofArms T).card = ∑ t ∈ T, (2 * t + 1) := by
  induction T using Finset.induction_on_max with
  | empty =>
    rw [sum_empty]
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_)
    rw [mem_cells, mem_ofArms_iff, armCount_eq_zero fun _ h ↦ absurd h (notMem_empty _)] at hc
    omega
  | insert t T hT ih =>
    have h0 : (0, 0) ∈ ofArms (insert t T) := (mem_ofArms_insert_zero_left hT 0).mpr (by omega)
    have hcol : (ofArms (insert t T)).colLen 0 = t + 1 := by
      rw [← rowLen_transpose, transpose_ofArms, rowLen_ofArms_insert hT]
    rw [card_eq_hookLength_add_card_dropHook h0, dropHook_ofArms_insert hT, ih,
      sum_insert fun h ↦ (hT t h).false, hookLength_def, armLength_def, legLength_def,
      rowLen_ofArms_insert hT, hcol]
    omega

/-- Every symmetric Young diagram is `ofArms T` for some finite set `T` of naturals. -/
theorem exists_ofArms_eq (μ : YoungDiagram) (hμ : μ.transpose = μ) : ∃ T, ofArms T = μ := by
  induction h : μ.card using Nat.strong_induction_on generalizing μ with
  | _ n ih =>
  by_cases h0 : (0, 0) ∈ μ
  · have hsymm (i j : ℕ) : (i, j) ∈ μ ↔ (j, i) ∈ μ := by
      conv_lhs => rw [← hμ]
      rw [mem_transpose, Prod.swap_prod_mk]
    have hμ' : (dropHook μ).transpose = dropHook μ := by rw [transpose_dropHook, hμ]
    have hlt : (dropHook μ).card < n := by
      have := card_eq_hookLength_add_card_dropHook h0
      have := hookLength_pos μ (0, 0)
      omega
    obtain ⟨T, hT⟩ := ih _ hlt (dropHook μ) hμ' rfl
    have hr : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp h0
    have hTt : ∀ s ∈ T, s < μ.rowLen 0 - 1 := by
      intro s hs
      have h1 : (0, 0 + s) ∈ ofArms T := mem_ofArms_add.mpr
        (card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, le_rfl⟩⟩)
      rw [hT, zero_add, mem_dropHook] at h1
      have h2 := mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le 1) le_rfl h1)
      omega
    refine ⟨insert (μ.rowLen 0 - 1) T, SetLike.ext fun ⟨i, j⟩ ↦ ?_⟩
    have hrow (j : ℕ) : (0, j) ∈ ofArms (insert (μ.rowLen 0 - 1) T) ↔ (0, j) ∈ μ := by
      rw [mem_ofArms_insert_zero_left hTt, mem_iff_lt_rowLen]
      omega
    rcases Nat.eq_zero_or_eq_succ_pred i with rfl | hi
    · exact hrow j
    rcases Nat.eq_zero_or_eq_succ_pred j with rfl | hj
    · rw [← transpose_ofArms, mem_transpose, Prod.swap_prod_mk, hrow, ← hsymm]
    rw [hi, hj, ← mem_dropHook, dropHook_ofArms_insert hTt, hT, mem_dropHook]
  · refine ⟨∅, SetLike.ext fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩⟩
    · rw [mem_ofArms_iff, armCount_eq_zero fun _ h ↦ absurd h (notMem_empty _)] at hc
      omega
    · exact absurd (μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc) h0

end YoungDiagram

namespace Nat.Partition

/-! ### Self-conjugate partitions and partitions into distinct odd parts -/

/-- The self-conjugate partitions of `n`: those equal to their conjugate. -/
def selfConjugates (n : ℕ) : Finset n.Partition :=
  {μ | μ.conjugate = μ}

/-- A partition belongs to `selfConjugates n` exactly when it equals its conjugate. -/
@[simp]
theorem mem_selfConjugates {n : ℕ} {μ : n.Partition} :
    μ ∈ selfConjugates n ↔ μ.conjugate = μ := by
  rw [selfConjugates, mem_filter, and_iff_right (mem_univ _)]

/-- A partition is self-conjugate exactly when its Young diagram is symmetric. -/
theorem conjugate_eq_self_iff {n : ℕ} {μ : n.Partition} :
    μ.conjugate = μ ↔ (YoungDiagram.ofPartition μ).transpose = YoungDiagram.ofPartition μ := by
  rw [← YoungDiagram.ofPartition_conjugate]
  exact YoungDiagram.ofPartition_injective.eq_iff.symm

/-- A partition is into distinct odd parts exactly when its parts are odd and pairwise
distinct. -/
theorem mem_oddDistincts {n : ℕ} {μ : n.Partition} :
    μ ∈ oddDistincts n ↔ (∀ i ∈ μ.parts, Odd i) ∧ μ.parts.Nodup := by
  simp only [oddDistincts, odds, distincts, restricted, mem_inter, mem_filter, mem_univ, true_and,
    Nat.not_even_iff_odd]

/-- The finite sets `T` of naturals with `∑_{t ∈ T} (2t + 1) = n`. -/
private def armSets (n : ℕ) : Finset (Finset ℕ) :=
  {T ∈ (range (n + 1)).powerset | ∑ t ∈ T, (2 * t + 1) = n}

private theorem mem_armSets {n : ℕ} {T : Finset ℕ} :
    T ∈ armSets n ↔ ∑ t ∈ T, (2 * t + 1) = n := by
  rw [armSets, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h t ht
  have := single_le_sum (f := fun t ↦ 2 * t + 1) (fun _ _ ↦ Nat.zero_le _) ht
  rw [mem_range]
  omega

/-- The self-conjugate partitions of `n` correspond to the finite sets `T` with
`∑_{t ∈ T} (2t + 1) = n`, through the symmetric diagram with Frobenius coordinates `(T | T)`. -/
private theorem card_armSets_eq_card_selfConjugates (n : ℕ) :
    #(armSets n) = #(selfConjugates n) := by
  have hcard {T : Finset ℕ} (hT : T ∈ armSets n) : (YoungDiagram.ofArms T).card = n := by
    rw [YoungDiagram.card_ofArms, mem_armSets.mp hT]
  refine card_bij (fun T hT ↦ (YoungDiagram.ofArms T).toPartition (hcard hT)) ?_ ?_ ?_
  · intro T hT
    rw [mem_selfConjugates, conjugate_eq_self_iff, YoungDiagram.ofPartition_toPartition,
      YoungDiagram.transpose_ofArms]
  · intro T₁ h₁ T₂ h₂ h
    have h' := congrArg YoungDiagram.ofPartition h
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition] at h'
    exact YoungDiagram.ofArms_injective h'
  · intro μ hμ
    obtain ⟨T, hT⟩ := YoungDiagram.exists_ofArms_eq _
      (conjugate_eq_self_iff.mp (mem_selfConjugates.mp hμ))
    have hTn : T ∈ armSets n := by
      rw [mem_armSets, ← YoungDiagram.card_ofArms, hT, YoungDiagram.card_ofPartition]
    refine ⟨T, hTn, YoungDiagram.ofPartition_injective ?_⟩
    rw [YoungDiagram.ofPartition_toPartition, hT]

/-- The partitions of `n` into distinct odd parts correspond to the finite sets `T` with
`∑_{t ∈ T} (2t + 1) = n`, through `T ↦ {2t + 1 | t ∈ T}`. -/
private theorem card_armSets_eq_card_oddDistincts (n : ℕ) :
    #(armSets n) = #(oddDistincts n) := by
  have hinj : Function.Injective fun t : ℕ ↦ 2 * t + 1 := fun a b h ↦ by
    simp only at h
    omega
  refine card_bij (fun T hT ↦ ⟨T.val.map (2 * · + 1), @fun i hi ↦ by
    obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp hi
    omega, by rw [← mem_armSets.mp hT, sum_eq_multiset_sum]⟩) ?_ ?_ ?_
  · intro T hT
    refine mem_oddDistincts.mpr ⟨fun i hi ↦ ?_, T.nodup.map hinj⟩
    obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp hi
    exact odd_two_mul_add_one t
  · intro T₁ h₁ T₂ h₂ h
    exact Finset.val_injective (Multiset.map_injective hinj (congrArg Nat.Partition.parts h))
  · intro μ hμ
    obtain ⟨hodd, hnodup⟩ := mem_oddDistincts.mp hμ
    have hmod (x : ℕ) (hx : x ∈ μ.parts) : x % 2 = 1 := Nat.odd_iff.mp (hodd x hx)
    let T : Finset ℕ := ⟨μ.parts.map (· / 2), hnodup.map_on fun x hx y hy h ↦ by
      have := hmod x hx
      have := hmod y hy
      omega⟩
    have hmap : T.val.map (2 * · + 1) = μ.parts := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id μ.parts]
      exact Multiset.map_congr rfl fun x hx ↦ by
        have := hmod x hx
        rw [Function.comp_apply, id]
        omega
    have hTn : T ∈ armSets n := by
      rw [mem_armSets, sum_eq_multiset_sum, hmap, μ.parts_sum]
    exact ⟨T, hTn, Nat.Partition.ext hmap⟩

/-- **Self-conjugate partitions** (Stanley, *EC1*, Proposition 1.8.4): the number of
self-conjugate partitions of `n` equals the number of partitions of `n` into distinct odd
parts. -/
theorem card_selfConjugates_eq_card_oddDistincts (n : ℕ) :
    #(selfConjugates n) = #(oddDistincts n) := by
  rw [← card_armSets_eq_card_selfConjugates, card_armSets_eq_card_oddDistincts]

/-! ### Generating functions -/

/-- The generating function of the partitions into distinct odd parts, over a commutative
semiring with a Hausdorff topology. -/
private theorem hasProd_oddDistincts_of_t2Space (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] :
    HasProd (fun i : ℕ ↦ (1 + X ^ (2 * i + 1) : R⟦X⟧))
      (PowerSeries.mk fun n ↦ (#(oddDistincts n) : R)) := by
  let f : ℕ → ℕ → R := fun i c ↦ if ¬ Even i ∧ c = 1 then 1 else 0
  have h := hasProd_genFun f
  have hF (i : ℕ) : (1 + ∑' j : ℕ, f (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1)) : R⟦X⟧) =
      if ¬ Even (i + 1) then 1 + X ^ (i + 1) else 1 := by
    rw [tsum_eq_single 0 fun j hj ↦ by simp [f, hj]]
    split_ifs with hi
    · simp [f, Nat.not_odd_iff_even.mpr hi]
    · simp [f, Nat.not_even_iff_odd.mp hi]
  simp_rw [hF] at h
  have hg : Function.Injective fun i : ℕ ↦ 2 * i := fun a b hab ↦ by simpa using hab
  rw [← hg.hasProd_iff fun x hx ↦ ?_] at h
  · convert h using 1
    · ext1 i
      simp
    · refine PowerSeries.ext fun n ↦ ?_
      rw [coeff_mk, coeff_genFun]
      simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, f,
        prod_boole, sum_boole]
      congr 2
      ext μ
      simp only [mem_oddDistincts, mem_filter, mem_univ, true_and, Multiset.mem_toFinset,
        Multiset.nodup_iff_count_le_one, ← Nat.not_even_iff_odd]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        exact ⟨h1 i hi, le_antisymm (h2 i) (Multiset.one_le_count_iff_mem.mpr hi)⟩
      · intro hμ
        refine ⟨fun i hi ↦ (hμ i hi).1, fun i ↦ ?_⟩
        by_cases hi : i ∈ μ.parts
        · exact (hμ i hi).2.le
        · rw [Multiset.count_eq_zero.mpr hi]
          exact zero_le_one
  · have : ¬ Even (x + 1) → x ∈ Set.range fun i : ℕ ↦ 2 * i := fun hx' ↦ by
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hx'
      exact ⟨k, by beta_reduce; omega⟩
    simp only [ite_eq_right_iff]
    exact fun h' ↦ absurd (this h') hx

/-- The generating function of the partitions into distinct odd parts: over a commutative
topological semiring `R`,
`∑ₙ #{partitions of n into distinct odd parts} Xⁿ = ∏_{i ≥ 0} (1 + X^{2i+1})` in `R⟦X⟧`, for the
coefficientwise topology. The coefficients of the partial products are eventually constant, so
the product converges for the discrete topology on `R`, hence for every topology. -/
theorem hasProd_oddDistincts (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦ (1 + X ^ (2 * i + 1) : R⟦X⟧))
      (PowerSeries.mk fun n ↦ (#(oddDistincts n) : R)) := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  have hle (x : R) : pure x ≤ nhds x := pure_le_nhds x
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h := hasProd_oddDistincts_of_t2Space R
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d
  rw [nhds_discrete] at hd
  exact hd.mono_right (hle _)

/-- **Generating function of self-conjugate partitions** (Stanley, *EC1*, (1.80)): over a
commutative topological semiring `R`,
`∑ₙ #{self-conjugate partitions of n} Xⁿ = ∏_{i ≥ 0} (1 + X^{2i+1})` in `R⟦X⟧`, for the
coefficientwise topology. -/
theorem hasProd_selfConjugates (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦ (1 + X ^ (2 * i + 1) : R⟦X⟧))
      (PowerSeries.mk fun n ↦ (#(selfConjugates n) : R)) := by
  simpa only [card_selfConjugates_eq_card_oddDistincts] using hasProd_oddDistincts R

end Nat.Partition
