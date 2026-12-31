/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExteriorWeights.Extremal
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Card
import TauCeti.Data.Nat.Choose.Cast

/-!
# Occupancy ratios of Eulerian exterior weights

Let `w` be a list of `m` integer weights and `S` a `k`-subset of least total weight, with heaviest
weight `v`. Such a subset contains every index lighter than `v` together with `r` indices of
weight `v` (`TauCeti.mem_of_weight_lt_of_forall_sum_le`). Every other `k`-subset exceeds the least
weight by the deficit from `v` of the lighter indices it omits plus the excess over `v` of the
heavier indices it selects. Sorting the `k`-subsets by these two sets of indices expands the
multiplicity of each weight of the `k`th exterior power above the least one as a sum of binomial
coefficients. Writing `h(i)` for the number of indices of weight `i`, the weight two above the
least has five kinds of `k`-subsets, and its multiplicity is a sum of five products of binomial
coefficients of the `h(i)`.

When the multiplicities form the Eulerian row `d A(n, ·)` (`TauCeti.hasEulerianExteriorWeights`),
the least weight has multiplicity `d = h(v).choose r`. Dividing by it, with `t = h(v) - r`, gives
the identity of Lawrence and Sawin for the five occupancy ratios at the weight two above the least:
their sum is `A(n, 2)`. The two occupancy ratios `R_a = h(v - 1) t / (r + 1)` and
`R_b = h(v + 1) r / (t + 1)` at the weight one above the least satisfy the product bound
`R_a R_b ≤ h(v - 1) h(v + 1)`, strict when both factors are positive. These are numerical inputs
to the exclusion of exterior-power realizations of Eulerian rows of length at least five.

## Main results

* `TauCeti.wedgeMultiplicity_sum_add_eq_sum_powerset`: the expansion of the multiplicity of each
  weight above the least one.
* `TauCeti.wedgeMultiplicity_sum_add_two_eq_of_forall_sum_le`: the multiplicity of the weight two
  above the least.
* `TauCeti.hasEulerianExteriorWeights.occupancy_ratios_sum_eq_eulerianNumber_two`: the five
  occupancy ratios at the weight `s + 2` add up to `A(n, 2)`.
* `TauCeti.occupancy_ratios_mul_le` and `TauCeti.occupancy_ratios_mul_lt`: the product bound.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Appendix B.2, equations (13) and (14), and Lemma B.10.
-/

public section

open scoped Finset

namespace TauCeti

variable {m : ℕ} {w : Fin m → ℤ}

/-- Measured from a weight `v`, the total weight of a subset `U` is `#U * v`, minus the total
deficit of all indices lighter than `v`, plus the deficit of the lighter indices that `U` omits and
the excess of the heavier indices that `U` selects. -/
private theorem sum_add_sum_filter_lt_sub_eq (U : Finset (Fin m)) (v : ℤ) :
    ∑ a ∈ U, w a + ∑ a with w a < v, (v - w a) =
      #U * v + (∑ a ∈ ({a | w a < v} : Finset (Fin m)) \ U, (v - w a) +
        ∑ a ∈ U with v < w a, (w a - v)) := by
  have hL := Finset.sum_inter_add_sum_sdiff ({a | w a < v} : Finset (Fin m)) U
    (fun a => v - w a)
  have hU : ∑ a ∈ U, (w a - v) = ∑ a ∈ U with w a < v, (w a - v) +
      ∑ a ∈ U with v < w a, (w a - v) := by
    rw [← Finset.sum_filter_add_sum_filter_not U (fun a => w a < v)]
    congr 1
    refine (Finset.sum_subset (fun a ha => by
      simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩)
      fun a ha ha' => ?_).symm
    simp only [Finset.mem_filter, not_and] at ha ha'
    have := ha' ha.1
    omega
  have hinter : ({a | w a < v} : Finset (Fin m)) ∩ U = U.filter (w · < v) := by
    ext a
    simp [and_comm]
  rw [hinter] at hL
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hU
  have hneg : ∑ a ∈ U with w a < v, (v - w a) = -∑ a ∈ U with w a < v, (w a - v) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Assembling a subset from parts `L \ M`, `B` and `C` below, at and above the weight `v`, where
`L` is the set of indices lighter than `v`: the parts are recovered by filtering, and `M` is the set
of indices lighter than `v` that it omits. -/
private theorem filter_sdiff_union_union {v : ℤ} {M B C : Finset (Fin m)}
    (hM : ∀ a ∈ M, w a < v) (hB : ∀ a ∈ B, w a = v) (hC : ∀ a ∈ C, v < w a) :
    let U := (({a | w a < v} : Finset (Fin m)) \ M) ∪ B ∪ C
    U.filter (w · < v) = ({a | w a < v} : Finset (Fin m)) \ M ∧ U.filter (w · = v) = B ∧
      U.filter (v < w ·) = C ∧ ({a | w a < v} : Finset (Fin m)) \ U = M := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext a
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have := hM a; have := hB a; have := hC a
    grind

/-- A subset is the union of its parts below, at and above the weight `v`. -/
private theorem filter_union_filter_union_filter (U : Finset (Fin m)) (v : ℤ) :
    U.filter (w · < v) ∪ U.filter (w · = v) ∪ U.filter (v < w ·) = U := by
  ext a
  simp only [Finset.mem_union, Finset.mem_filter]
  grind

/-- The `k`-subsets omitting exactly the indices `M` among those lighter than `v` and selecting
exactly the indices `C` among those heavier than `v` correspond to their parts of weight `v`, which
have `k + #M - #C - #{a | w a < v}` elements. -/
private theorem card_filter_sdiff_eq_and_filter_eq (k : ℕ) (v : ℤ) {M C : Finset (Fin m)}
    (hM : ∀ a ∈ M, w a < v) (hC : ∀ a ∈ C, v < w a) :
    #{U ∈ Finset.univ.powersetCard k |
        ({a | w a < v} : Finset (Fin m)) \ U = M ∧ U.filter (v < w ·) = C} =
      if #C + #{a | w a < v} ≤ k + #M then
        (#{a | w a = v}).choose (k + #M - #C - #{a | w a < v}) else 0 := by
  set L : Finset (Fin m) := {a | w a < v} with hLdef
  have hML : M ⊆ L := fun a ha => by simp [L, hM a ha]
  have hcardLM : #(L \ M) = #L - #M := Finset.card_sdiff_of_subset hML
  have hMle : #M ≤ #L := Finset.card_le_card hML
  -- A subset is split by its weights into its parts below, at and above `v`.
  have hcard (U : Finset (Fin m)) (hU : U.filter (w · < v) = L \ M)
      (hUC : U.filter (v < w ·) = C) :
      #U = #L - #M + #(U.filter (w · = v)) + #C := by
    have := Finset.card_filter_lt_add_card_filter_eq_add_card_filter_lt U w v
    rw [hU, hUC, hcardLM] at this
    omega
  have hlow (U : Finset (Fin m)) (hU : L \ U = M) : U.filter (w · < v) = L \ M := by
    rw [← hU]
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff, L, Finset.mem_univ, true_and]
    tauto
  split_ifs with hle
  · rw [← Finset.card_powersetCard (k + #M - #C - #L) ({a | w a = v} : Finset (Fin m))]
    refine Finset.card_nbij' (fun U => U.filter (w · = v)) (fun B => (L \ M) ∪ B ∪ C)
      ?_ ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hU ⊢
      refine ⟨Finset.filter_subset_filter _ (Finset.subset_univ U), ?_⟩
      have := hcard U (hlow U hU.2.1) hU.2.2
      omega
    · intro B hB
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hB ⊢
      obtain ⟨h1, h2, h3, h4⟩ :=
        filter_sdiff_union_union hM (fun a ha => by simpa using hB.1 ha) hC
      refine ⟨?_, h4, h3⟩
      have := hcard _ h1 h3
      rw [h2] at this
      rw [← hLdef] at this
      omega
    · intro U hU
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hU
      rw [← hlow U hU.2.1, ← hU.2.2]
      exact filter_union_filter_union_filter U v
    · intro B hB
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hB
      exact (filter_sdiff_union_union hM (fun a ha => by simpa using hB.1 ha) hC).2.1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro U hU ⟨hUM, hUC⟩
    have := hcard U (hlow U hUM) hUC
    rw [(Finset.mem_powersetCard.mp hU).2] at this
    omega

variable {S : Finset (Fin m)}

/-- Let `S` contain every index lighter than `v` and only indices of weight at most `v`. Every
subset `U` of the same size weighs `∑ a ∈ S, w a` plus the deficit from `v` of the indices lighter
than `v` that `U` omits, plus the excess over `v` of the indices heavier than `v` that `U`
selects. -/
private theorem sum_eq_sum_add_of_forall_lt_mem {v : ℤ} (hlow : ∀ a, w a < v → a ∈ S)
    (hle : ∀ a ∈ S, w a ≤ v) {U : Finset (Fin m)} (hU : U.card = S.card) :
    ∑ a ∈ U, w a = ∑ a ∈ S, w a +
      (∑ a ∈ ({a | w a < v} : Finset (Fin m)) \ U, (v - w a) +
        ∑ a ∈ U with v < w a, (w a - v)) := by
  have hlow' : ({a | w a < v} : Finset (Fin m)) \ S = ∅ := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and, not_not]
    exact hlow a
  have hhigh : S.filter (v < w ·) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
    exact hle a
  have hSeq := sum_add_sum_filter_lt_sub_eq (w := w) S v
  have hUeq := sum_add_sum_filter_lt_sub_eq (w := w) U v
  rw [hlow', hhigh, Finset.sum_empty, Finset.sum_empty] at hSeq
  rw [hU] at hUeq
  linarith

/-- **Expansion around the lightest occupancy.** Let `S` be a `k`-subset containing every index
lighter than `v` and only indices of weight at most `v`, hence of least total weight among the
`k`-subsets, and let `r` be its number of indices of weight `v`, so that `#{a | w a < v} + r = k`.
The weight `∑ a ∈ S, w a + q` occurs in the `k`th exterior power with multiplicity the sum, over
the sets `M` of indices lighter than `v` and `C` of indices heavier than `v` whose deficit from `v`
and excess over `v` add up to `q`, of the number `#{a | w a = v}.choose (r + #M - #C)` of ways to
complete the indices lighter than `v` outside `M`, together with `C`, by indices of weight `v` to a
`k`-subset; a pair `(M, C)` with `r + #M < #C` contributes nothing. -/
theorem wedgeMultiplicity_sum_add_eq_sum_powerset {v : ℤ} (hlow : ∀ a, w a < v → a ∈ S)
    (hle : ∀ a ∈ S, w a ≤ v) {r : ℕ} (hr : #{a | w a < v} + r = S.card) (q : ℤ) :
    wedgeMultiplicity w S.card (∑ a ∈ S, w a + q) =
      ∑ M ∈ ({a | w a < v} : Finset (Fin m)).powerset,
        ∑ C ∈ ({a | v < w a} : Finset (Fin m)).powerset,
          if ∑ a ∈ M, (v - w a) + ∑ a ∈ C, (w a - v) = q ∧ #C ≤ r + #M then
            (#{a | w a = v}).choose (r + #M - #C) else 0 := by
  set L : Finset (Fin m) := {a | w a < v} with hLdef
  set G : Finset (Fin m) := {a | v < w a}
  -- Sort the `k`-subsets by the lighter indices they omit and the heavier indices they select.
  rw [wedgeMultiplicity_def, Finset.card_eq_sum_card_fiberwise
    (f := fun U => (L \ U, U.filter (v < w ·))) (t := L.powerset ×ˢ G.powerset)
    (fun U _ => Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.mem_powerset.mpr fun a ha => by simp [G, (Finset.mem_filter.mp ha).2]⟩),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun M hM => Finset.sum_congr rfl fun C hC => ?_
  have hM' : ∀ a ∈ M, w a < v := fun a ha => by simpa [L] using Finset.mem_powerset.mp hM ha
  have hC' : ∀ a ∈ C, v < w a := fun a ha => by simpa [G] using Finset.mem_powerset.mp hC ha
  rw [Finset.filter_filter, ite_and]
  by_cases hq : ∑ a ∈ M, (v - w a) + ∑ a ∈ C, (w a - v) = q
  · -- The weight condition holds on the whole fibre.
    have hfilter : ((Finset.univ.powersetCard S.card).filter fun U =>
        ∑ a ∈ U, w a = ∑ a ∈ S, w a + q ∧ (L \ U, U.filter (v < w ·)) = (M, C)) =
        (Finset.univ.powersetCard S.card).filter fun U =>
          L \ U = M ∧ U.filter (v < w ·) = C := by
      refine Finset.filter_congr fun U hU => ?_
      rw [Prod.mk.injEq]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [sum_eq_sum_add_of_forall_lt_mem hlow hle (Finset.mem_powersetCard.mp hU).2, h.1, h.2, hq]
    have hfiber := card_filter_sdiff_eq_and_filter_eq (w := w) S.card v hM' hC'
    rw [← hLdef] at hfiber
    rw [ite_eq_left hq, hfilter, hfiber, ← hr]
    split_ifs with h₁ h₂ h₂
    · congr 1
      omega
    · omega
    · omega
    · rfl
  · rw [ite_eq_right hq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro U hU ⟨hsum, hMC⟩
    rw [Prod.mk.injEq] at hMC
    rw [sum_eq_sum_add_of_forall_lt_mem hlow hle (Finset.mem_powersetCard.mp hU).2, hMC.1,
      hMC.2] at hsum
    exact hq (by linarith)

/-! ### Subsets of small total gap -/

section SmallGap

variable {α : Type*} {X : Finset α} {g : α → ℤ}

/-- A subset of `X`, on which `g` is positive, has at most as many elements as its total `g`. -/
private theorem card_le_sum_of_subset (hX : ∀ a ∈ X, 0 < g a) {M : Finset α} (hM : M ⊆ X) :
    (#M : ℤ) ≤ ∑ a ∈ M, g a := by
  simpa using Finset.card_nsmul_le_sum M g 1 fun a ha => hX a (hM ha)

/-- Only the empty subset of `X` has total `g` equal to `0`. -/
private theorem sum_powerset_ite_sum_eq_zero (hX : ∀ a ∈ X, 0 < g a) (ψ : ℕ → ℕ) :
    ∑ M ∈ X.powerset, (if ∑ a ∈ M, g a = 0 then ψ #M else 0) = ψ 0 := by
  rw [← Finset.sum_filter]
  have : X.powerset.filter (fun M => ∑ a ∈ M, g a = 0) = {∅} := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    refine ⟨fun ⟨hM, hsum⟩ => Finset.card_eq_zero.mp ?_,
      fun h => h ▸ ⟨Finset.empty_subset _, by simp⟩⟩
    have := card_le_sum_of_subset hX hM
    rw [hsum] at this
    omega
  simp [this]

/-- The subsets of `X` with total `g` equal to `1` are the singletons of the points where `g`
equals `1`. -/
private theorem sum_powerset_ite_sum_eq_one (hX : ∀ a ∈ X, 0 < g a) (ψ : ℕ → ℕ) :
    ∑ M ∈ X.powerset, (if ∑ a ∈ M, g a = 1 then ψ #M else 0) =
      #{a ∈ X | g a = 1} * ψ 1 := by
  rw [← Finset.sum_filter]
  have : X.powerset.filter (fun M => ∑ a ∈ M, g a = 1) =
      (X.filter (g · = 1)).map ⟨fun a => {a}, Finset.singleton_injective⟩ := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hM, hsum⟩
      have := card_le_sum_of_subset hX hM
      obtain ⟨a, rfl⟩ : ∃ a, M = {a} := Finset.card_eq_one.mp (by
        rcases Nat.lt_or_ge #M 1 with h | h
        · rw [Nat.lt_one_iff, Finset.card_eq_zero] at h
          simp [h] at hsum
        · omega)
      exact ⟨a, ⟨Finset.singleton_subset_iff.mp hM, by simpa using hsum⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hga⟩, rfl⟩
      exact ⟨Finset.singleton_subset_iff.mpr ha, by simpa using hga⟩
  simp [this, Finset.sum_map]

/-- The subsets of `X` with total `g` equal to `2` are the singletons of the points where `g`
equals `2` and the pairs of points where `g` equals `1`. -/
private theorem sum_powerset_ite_sum_eq_two (hX : ∀ a ∈ X, 0 < g a) (ψ : ℕ → ℕ) :
    ∑ M ∈ X.powerset, (if ∑ a ∈ M, g a = 2 then ψ #M else 0) =
      #{a ∈ X | g a = 2} * ψ 1 + (#{a ∈ X | g a = 1}).choose 2 * ψ 2 := by
  classical
  rw [← Finset.sum_filter]
  have : X.powerset.filter (fun M => ∑ a ∈ M, g a = 2) =
      (X.filter (g · = 2)).map ⟨fun a => {a}, Finset.singleton_injective⟩ ∪
        (X.filter (g · = 1)).powersetCard 2 := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hM, hsum⟩
      have hcard := card_le_sum_of_subset hX hM
      rcases Nat.lt_or_ge #M 2 with h | h
      · obtain ⟨a, rfl⟩ : ∃ a, M = {a} := Finset.card_eq_one.mp (by
          rcases Nat.lt_or_ge #M 1 with h' | h'
          · rw [Nat.lt_one_iff, Finset.card_eq_zero] at h'
            simp [h'] at hsum
          · omega)
        exact Or.inl ⟨a, ⟨Finset.singleton_subset_iff.mp hM, by simpa using hsum⟩, rfl⟩
      · obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a ≠ b ∧ M = {a, b} :=
          Finset.card_eq_two.mp (by omega)
        have ha := hX a (hM (by simp))
        have hb := hX b (hM (by simp))
        rw [Finset.sum_pair hab] at hsum
        refine Or.inr ⟨fun c hc => ?_, Finset.card_pair hab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hM (by simp), by omega⟩
        · exact Finset.mem_filter.mpr ⟨hM (by simp), by omega⟩
    · rintro (⟨a, ⟨ha, hga⟩, rfl⟩ | ⟨hM, hcard⟩)
      · exact ⟨Finset.singleton_subset_iff.mpr ha, by simpa using hga⟩
      · refine ⟨hM.trans (Finset.filter_subset _ _), ?_⟩
        rw [Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp (hM ha)).2]
        simp [hcard]
  have hdisj : Disjoint ((X.filter (g · = 2)).map ⟨fun a => {a}, Finset.singleton_injective⟩)
      ((X.filter (g · = 1)).powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro M hM hM'
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hM
    simpa using (Finset.mem_powersetCard.mp hM').2
  rw [this, Finset.sum_union hdisj, Finset.sum_map,
    Finset.sum_congr rfl fun M hM => congrArg ψ (Finset.mem_powersetCard.mp hM).2]
  simp

variable {Y : Finset α} {g' : α → ℤ}

/-- Pairs of subsets of `X` and `Y` with total gap `2`: a singleton of gap `2` or a pair of
singletons of gap `1` in `X`, a singleton of gap `1` in each, or a singleton of gap `2` or a pair of
singletons of gap `1` in `Y`. -/
private theorem sum_powerset_sum_powerset_ite_eq_two (hX : ∀ a ∈ X, 0 < g a)
    (hY : ∀ a ∈ Y, 0 < g' a) (F : ℕ → ℕ → ℕ) :
    ∑ M ∈ X.powerset, ∑ C ∈ Y.powerset,
        (if ∑ a ∈ M, g a + ∑ a ∈ C, g' a = 2 then F #M #C else 0) =
      #{a ∈ X | g a = 2} * F 1 0 + (#{a ∈ X | g a = 1}).choose 2 * F 2 0 +
        #{a ∈ X | g a = 1} * (#{a ∈ Y | g' a = 1} * F 1 1) +
        (#{a ∈ Y | g' a = 2} * F 0 1 + (#{a ∈ Y | g' a = 1}).choose 2 * F 0 2) := by
  have hsplit : ∀ M ∈ X.powerset, ∀ C ∈ Y.powerset,
      (if ∑ a ∈ M, g a + ∑ a ∈ C, g' a = 2 then F #M #C else 0) =
        (if ∑ a ∈ M, g a = 2 then (if ∑ a ∈ C, g' a = 0 then F #M #C else 0) else 0) +
        (if ∑ a ∈ M, g a = 1 then (if ∑ a ∈ C, g' a = 1 then F #M #C else 0) else 0) +
        (if ∑ a ∈ M, g a = 0 then (if ∑ a ∈ C, g' a = 2 then F #M #C else 0) else 0) :=
    fun M hM C hC => by
      have := card_le_sum_of_subset hX (Finset.mem_powerset.mp hM)
      have := card_le_sum_of_subset hY (Finset.mem_powerset.mp hC)
      split_ifs <;> omega
  rw [Finset.sum_congr rfl fun M hM => Finset.sum_congr rfl (hsplit M hM)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp_rw [sum_powerset_ite_sum_eq_zero hY, sum_powerset_ite_sum_eq_one hY,
    sum_powerset_ite_sum_eq_two hY]
  rw [sum_powerset_ite_sum_eq_two hX (fun i => F i 0),
    sum_powerset_ite_sum_eq_one hX (fun i => #{a ∈ Y | g' a = 1} * F i 1),
    sum_powerset_ite_sum_eq_zero hX
      (fun i => #{a ∈ Y | g' a = 2} * F i 1 + (#{a ∈ Y | g' a = 1}).choose 2 * F i 2)]

end SmallGap

/-! ### The weight two above the least -/

/-- The indices lighter than `v` with deficit `j > 0` from `v` are those of weight `v - j`. -/
private theorem card_filter_lt_filter_sub_eq (v : ℤ) {j : ℤ} (hj : 0 < j) :
    #{a ∈ ({a | w a < v} : Finset (Fin m)) | v - w a = j} = #{a | w a = v - j} := by
  rw [Finset.filter_filter]
  exact congrArg Finset.card (Finset.filter_congr fun a _ => by omega)

/-- The indices heavier than `v` with excess `j > 0` over `v` are those of weight `v + j`. -/
private theorem card_filter_gt_filter_sub_eq (v : ℤ) {j : ℤ} (hj : 0 < j) :
    #{a ∈ ({a | v < w a} : Finset (Fin m)) | w a - v = j} = #{a | w a = v + j} := by
  rw [Finset.filter_filter]
  exact congrArg Finset.card (Finset.filter_congr fun a _ => by omega)

/-- A subset of least total weight with heaviest weight `v` selects at least one index of
weight `v` beyond the `#{a | w a < v}` lighter ones. -/
private theorem one_le_of_forall_sum_le
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v : ℤ} (hv : IsGreatest (w '' S) v) {r : ℕ} (hr : #{a | w a < v} + r = S.card) :
    1 ≤ r := by
  obtain ⟨j, hj, hjv⟩ := hv.1
  have hsub : insert j ({a | w a < v} : Finset (Fin m)) ⊆ S := Finset.insert_subset hj
    fun a ha => mem_of_weight_lt_of_forall_sum_le hS hj (by simpa [hjv] using ha)
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hjv])] at this
  omega

/-- Let `S` be a subset of least total weight among those of its size `k`, with heaviest weight
`v`, and `r = k - #{a | w a < v}` its number of indices of weight `v`. Writing `h(i)` for the
number of indices of weight `i`, the weight two above the least occurs in the `k`th exterior power
with multiplicity
`h(v - 2) * h(v).choose (r + 1) + h(v - 1).choose 2 * h(v).choose (r + 2) +`
`h(v - 1) * h(v + 1) * h(v).choose r + h(v + 1).choose 2 * h(v).choose (r - 2) +`
`h(v + 2) * h(v).choose (r - 1)`, where the fourth term is present only when `2 ≤ r`. Compared
with `S`, the five terms count the subsets that trade one index of weight `v - 2` for one of weight
`v`, two of weight `v - 1` for two of weight `v`, one of weight `v - 1` for one of weight `v + 1`,
two of weight `v` for two of weight `v + 1`, or one of weight `v` for one of weight `v + 2`. -/
theorem wedgeMultiplicity_sum_add_two_eq_of_forall_sum_le
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v : ℤ} (hv : IsGreatest (w '' S) v) {r : ℕ} (hr : #{a | w a < v} + r = S.card) :
    wedgeMultiplicity w S.card (∑ a ∈ S, w a + 2) =
      #{a | w a = v - 2} * (#{a | w a = v}).choose (r + 1) +
        (#{a | w a = v - 1}).choose 2 * (#{a | w a = v}).choose (r + 2) +
        #{a | w a = v - 1} * #{a | w a = v + 1} * (#{a | w a = v}).choose r +
        (#{a | w a = v + 1}).choose 2 *
          (if 2 ≤ r then (#{a | w a = v}).choose (r - 2) else 0) +
        #{a | w a = v + 2} * (#{a | w a = v}).choose (r - 1) := by
  have hr1 := one_le_of_forall_sum_le hS hv hr
  obtain ⟨j, hj, hjv⟩ := hv.1
  rw [wedgeMultiplicity_sum_add_eq_sum_powerset
    (fun a ha => mem_of_weight_lt_of_forall_sum_le hS hj (by omega))
    (fun a ha => hv.2 (Set.mem_image_of_mem w ha)) hr]
  simp only [ite_and]
  refine (sum_powerset_sum_powerset_ite_eq_two (X := {a | w a < v}) (Y := {a | v < w a})
    (g := fun a => v - w a) (g' := fun a => w a - v) (fun a ha => by simpa using ha)
    (fun a ha => by simpa using ha)
    (fun i j => if j ≤ r + i then (#{a | w a = v}).choose (r + i - j) else 0)).trans ?_
  rw [card_filter_lt_filter_sub_eq v one_pos, card_filter_gt_filter_sub_eq v one_pos,
    card_filter_lt_filter_sub_eq v two_pos, card_filter_gt_filter_sub_eq v two_pos]
  simp only [Nat.zero_le, ite_true, Nat.sub_zero, add_zero, le_add_iff_nonneg_left,
    Nat.add_sub_cancel, ite_eq_left hr1]
  ring

/-! ### Occupancy ratios of an Eulerian row -/

/-- Ratios of neighbouring binomial coefficients of `r + t` in the rationals: moving from
`(r + t).choose r` one or two steps up or down. -/
private theorem cast_choose_ratios (r t : ℕ) (hr : 1 ≤ r) :
    ((r + t).choose (r + 1) : ℚ) = (r + t).choose r * t / (r + 1) ∧
      ((r + t).choose (r + 2) : ℚ) = (r + t).choose r * t * (t - 1) / ((r + 1) * (r + 2)) ∧
      ((r + t).choose (r - 1) : ℚ) = (r + t).choose r * r / (t + 1) ∧
      ((if 2 ≤ r then (r + t).choose (r - 2) else 0 : ℕ) : ℚ) =
        (r + t).choose r * r * (r - 1) / ((t + 1) * (t + 2)) := by
  have key (j : ℕ) :
      ((r + t).choose j : ℚ) * ((r : ℚ) + t - j) = (j + 1) * (r + t).choose (j + 1) := by
    simpa using Nat.cast_choose_mul_sub (R := ℚ) (r + t) j
  have h1 := key r
  have h2 := key (r + 1)
  have h3 := key (r - 1)
  rw [Nat.sub_add_cancel hr, Nat.cast_sub hr] at h3
  push_cast at h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff (by positivity)]
    linear_combination -h1
  · rw [eq_div_iff (by positivity)]
    linear_combination -(r + 1 : ℚ) * h2 - (t - 1 : ℚ) * h1
  · rw [eq_div_iff (by positivity)]
    linear_combination h3
  · rw [eq_div_iff (by positivity)]
    split_ifs with h2r
    · have h4 := key (r - 2)
      rw [show r - 2 + 1 = r - 1 by omega, Nat.cast_sub h2r] at h4
      push_cast at h4
      linear_combination (t + 1 : ℚ) * h4 + (r - 1 : ℚ) * h3
    · obtain rfl : r = 1 := by omega
      simp

/-- For a weight list with an Eulerian row, the multiplicity of every weight `s + q` with `q > 0`
is `d` times the Eulerian number `A(n, q)`, including the zero multiplicities beyond the row. -/
private theorem hasEulerianExteriorWeights.multiplicity_add_natCast {k n d : ℕ} {s : ℤ}
    (h : hasEulerianExteriorWeights w k n d s) {q : ℕ} (hq : 0 < q) :
    wedgeMultiplicity w k (s + q) = d * eulerianNumber n q := by
  rcases lt_or_ge q n with hqn | hqn
  · exact h.multiplicity_nat hqn
  · have hz : eulerianNumber n q = 0 := eulerianNumber_eq_zero_of_sub_one_lt (by omega)
    rw [h.multiplicity, hz, Nat.mul_zero, ite_eq_right_iff]
    intro hrow
    omega

namespace hasEulerianExteriorWeights

variable {k n d : ℕ} {s : ℤ}

/-- **The second occupancy-ratio identity.** Let the `k`th exterior power of `w` have the
Eulerian row `d A(n, ·)` starting at `s`, let `S` be a `k`-subset of the least weight `s`, with
heaviest weight `v`, and let `r` and `t` be the numbers of indices of weight `v` inside and outside
`S`, so that `d = (r + t).choose r`. Writing `h(i)` for the number of indices of weight `i`, the
five occupancy ratios at the weight `s + 2`, the counts of the five kinds of `k`-subsets of that
weight divided by `d`, add up to `A(n, 2)`:
`h(v - 2) t / (r + 1) + h(v - 1) (h(v - 1) - 1) t (t - 1) / (2 (r + 1) (r + 2)) +`
`h(v - 1) h(v + 1) + h(v + 1) (h(v + 1) - 1) r (r - 1) / (2 (t + 1) (t + 2)) +`
`r h(v + 2) / (t + 1) = A(n, 2)`. -/
theorem occupancy_ratios_sum_eq_eulerianNumber_two (h : hasEulerianExteriorWeights w k n d s)
    (hS : S.card = k) (hSs : ∑ a ∈ S, w a = s) {v : ℤ} (hv : IsGreatest (w '' S) v)
    {r t : ℕ} (hr : #{a | w a < v} + r = k) (ht : r + t = #{a | w a = v}) :
    (#{a | w a = v - 2} * t / (r + 1) +
        #{a | w a = v - 1} * (#{a | w a = v - 1} - 1) * t * (t - 1) / (2 * (r + 1) * (r + 2)) +
        #{a | w a = v - 1} * #{a | w a = v + 1} +
        #{a | w a = v + 1} * (#{a | w a = v + 1} - 1) * r * (r - 1) / (2 * (t + 1) * (t + 2)) +
        r * #{a | w a = v + 2} / (t + 1) : ℚ) = eulerianNumber n 2 := by
  have hmin := h.forall_sum_le_of_sum_eq hS hSs
  subst hS hSs
  have hd : d = (r + t).choose r := by
    rw [h.eq_choose rfl rfl hv, ← ht]
    congr 1
    omega
  have hr1 := one_le_of_forall_sum_le hmin hv hr
  have hW := wedgeMultiplicity_sum_add_two_eq_of_forall_sum_le hmin hv hr
  have hrow := h.multiplicity_add_natCast two_pos
  rw [Nat.cast_ofNat] at hrow
  rw [hrow, ← ht, ← hd] at hW
  obtain ⟨e1, e2, e3, e4⟩ := cast_choose_ratios r t hr1
  have hWq : (d : ℚ) * eulerianNumber n 2 =
      #{a | w a = v - 2} * (r + t).choose (r + 1) +
        ((#{a | w a = v - 1}).choose 2 : ℕ) * (r + t).choose (r + 2) +
        #{a | w a = v - 1} * #{a | w a = v + 1} * d +
        ((#{a | w a = v + 1}).choose 2 : ℕ) *
          ((if 2 ≤ r then (r + t).choose (r - 2) else 0 : ℕ) : ℚ) +
        #{a | w a = v + 2} * (r + t).choose (r - 1) := by
    exact_mod_cast hW
  rw [e1, e2, e3, e4, Nat.cast_choose_two, Nat.cast_choose_two, ← hd] at hWq
  have hd0 : (d : ℚ) ≠ 0 := by
    rw [hd, Nat.cast_ne_zero]
    exact (Nat.choose_pos (by omega)).ne'
  refine mul_left_cancel₀ hd0 ?_
  rw [hWq]
  field_simp

end hasEulerianExteriorWeights

/-- **The product bound for occupancy ratios.** For natural numbers `a, b, r, t`, the product of
`a t / (r + 1)` and `b r / (t + 1)` is at most `a b`; this bounds the product of the two occupancy
ratios `R_a` and `R_b` by `h(v - 1) h(v + 1)`. -/
theorem occupancy_ratios_mul_le (a b r t : ℕ) :
    (a * t / (r + 1) : ℚ) * (b * r / (t + 1)) ≤ a * b := by
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  have : (0 : ℚ) ≤ a * b := by positivity
  nlinarith [mul_nonneg this (by positivity : (0 : ℚ) ≤ r + t + 1)]

/-- **The strict product bound for occupancy ratios.** If `a` and `b` are positive, the product of
`a t / (r + 1)` and `b r / (t + 1)` is less than `a b`; this bounds the product of the two
occupancy ratios `R_a` and `R_b` strictly by `h(v - 1) h(v + 1)` when both are positive. -/
theorem occupancy_ratios_mul_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (r t : ℕ) :
    (a * t / (r + 1) : ℚ) * (b * r / (t + 1)) < a * b := by
  rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
  have : (0 : ℚ) < a * b := by positivity
  nlinarith [mul_pos this (by positivity : (0 : ℚ) < r + t + 1)]

end TauCeti
