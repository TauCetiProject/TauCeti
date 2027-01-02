/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExteriorWeights.Extremal
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Powerset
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
the two identities of Lawrence and Sawin for the occupancy ratios: the two occupancy ratios
`R_a = h(v - 1) t / (r + 1)` and `R_b = h(v + 1) r / (t + 1)` at the weight one above the least add
up to `A(n, 1)`, and the five occupancy ratios at the weight two above the least add up to
`A(n, 2)`. The ratios `R_a` and `R_b` also satisfy the product bound
`R_a R_b ≤ h(v - 1) h(v + 1)`, strict when both factors are positive; this is the case of natural
number casts of the ordered-field inequalities `TauCeti.mul_div_add_one_mul_mul_div_add_one_le_mul`
and `TauCeti.mul_div_add_one_mul_mul_div_add_one_lt_mul` in `TauCeti.Algebra.Order.Field.Basic`.
These are numerical inputs to the exclusion of exterior-power realizations of Eulerian rows of
length at least five.

## Main results

* `TauCeti.wedgeMultiplicity_sum_add_eq_sum_powerset`: the expansion of the multiplicity of each
  weight above the least one.
* `TauCeti.wedgeMultiplicity_sum_add_two_eq_of_forall_sum_le`: the multiplicity of the weight two
  above the least.
* `TauCeti.hasEulerianExteriorWeights.occupancy_ratios_sum_eq_eulerianNumber_one`: the two
  occupancy ratios at the weight `s + 1` add up to `A(n, 1)`.
* `TauCeti.hasEulerianExteriorWeights.occupancy_ratios_sum_eq_eulerianNumber_two`: the five
  occupancy ratios at the weight `s + 2` add up to `A(n, 2)`.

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

/-- The `k`-subsets omitting exactly the indices `M` among those lighter than `v` and selecting
exactly the indices `C` among those heavier than `v` are those containing the indices lighter than
`v` outside `M`, together with `C`, and otherwise only indices of weight `v`; there are
`#{a | w a = v}.choose (k + #M - #C - #{a | w a < v})` of them. -/
private theorem card_filter_sdiff_eq_and_filter_eq (k : ℕ) (v : ℤ) {M C : Finset (Fin m)}
    (hM : ∀ a ∈ M, w a < v) (hC : ∀ a ∈ C, v < w a) :
    #{U ∈ Finset.univ.powersetCard k |
        ({a | w a < v} : Finset (Fin m)) \ U = M ∧ U.filter (v < w ·) = C} =
      if #C + #{a | w a < v} ≤ k + #M then
        (#{a | w a = v}).choose (k + #M - #C - #{a | w a < v}) else 0 := by
  set L : Finset (Fin m) := {a | w a < v}
  set E : Finset (Fin m) := {a | w a = v}
  set A := (L \ M) ∪ C
  have hML : M ⊆ L := fun a ha => by simp [L, hM a ha]
  have hfib : {U ∈ (Finset.univ : Finset (Fin m)).powersetCard k |
      L \ U = M ∧ U.filter (v < w ·) = C} =
      ((A ∪ E).powersetCard k).filter (A ⊆ ·) := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powersetCard, true_and, Finset.subset_iff,
      Finset.ext_iff, Finset.mem_sdiff, Finset.mem_union, A, L, E, Finset.mem_univ]
    have := hM; have := hC
    grind
  have hA : #A = #L - #M + #C := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a ha haC => by
      have := hC a haC
      simp [L] at ha
      omega), Finset.card_sdiff_of_subset hML]
  have hAE : Disjoint A E := Finset.disjoint_left.mpr fun a ha haE => by
    simp only [A, L, E, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha haE
    rcases ha with ha | ha
    · omega
    · have := hC a ha
      omega
  have hMle : #M ≤ #L := Finset.card_le_card hML
  rw [hfib]
  split_ifs with hle
  · rw [Finset.card_filter_powersetCard_subset A (A ∪ E) k Finset.subset_union_left (by omega),
      Finset.card_union_of_disjoint hAE, hA]
    congr 1 <;> omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro U hU hAU
    have := Finset.card_le_card hAU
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
  have hSeq := sum_filter_lt_sub_eq hlow hle
  have hUeq := sum_add_sum_filter_lt_sub_eq (w := w) U v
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
  refine (Finset.sum_powerset_sum_powerset_ite_eq_two (X := {a | w a < v}) (Y := {a | v < w a})
    (g := fun a => v - w a) (g' := fun a => w a - v) (fun a ha => by simpa using ha)
    (fun a ha => by simpa using ha)
    (fun M C => if #C ≤ r + #M then (#{a | w a = v}).choose (r + #M - #C) else 0)).trans ?_
  simp only [Finset.card_singleton, Finset.card_empty, Finset.sum_const, Nat.zero_le, ite_true,
    Nat.sub_zero, add_zero]
  rw [Finset.sum_powersetCard 2 _ fun i => (#{a | w a = v}).choose (r + i),
    Finset.sum_powersetCard 2 _ fun i => if i ≤ r then (#{a | w a = v}).choose (r - i) else 0,
    card_filter_lt_filter_sub_eq v one_pos, card_filter_gt_filter_sub_eq v one_pos,
    card_filter_lt_filter_sub_eq v two_pos, card_filter_gt_filter_sub_eq v two_pos]
  simp only [smul_eq_mul, le_add_iff_nonneg_left, Nat.zero_le, ite_true, Nat.add_sub_cancel,
    ite_eq_left hr1]
  ring

/-! ### Occupancy ratios of an Eulerian row -/

namespace hasEulerianExteriorWeights

variable {k n d : ℕ} {s : ℤ}

/-- **The first occupancy-ratio identity.** Let the `k`th exterior power of `w` have the Eulerian
row `d A(n, ·)` starting at `s`, let `S` be a `k`-subset of the least weight `s`, with heaviest
weight `v`, and let `r` and `t` be the numbers of indices of weight `v` inside and outside `S`, so
that `d = (r + t).choose r`. Writing `h(i)` for the number of indices of weight `i`, the two
occupancy ratios at the weight `s + 1`, the counts of the two kinds of `k`-subsets of that weight
divided by `d`, add up to `A(n, 1)`:
`R_a + R_b = h(v - 1) t / (r + 1) + h(v + 1) r / (t + 1) = A(n, 1)`. This is
`TauCeti.hasEulerianExteriorWeights.eulerianNumber_one_mul_eq` with the denominators restored. -/
theorem occupancy_ratios_sum_eq_eulerianNumber_one (h : hasEulerianExteriorWeights w k n d s)
    (hS : S.card = k) (hSs : ∑ a ∈ S, w a = s) {v : ℤ} (hv : IsGreatest (w '' S) v)
    {r t : ℕ} (hr : #{a | w a < v} + r = k) (ht : r + t = #{a | w a = v}) :
    (#{a | w a = v - 1} * t / (r + 1) + #{a | w a = v + 1} * r / (t + 1) : ℚ) =
      eulerianNumber n 1 := by
  have h1 := h.eulerianNumber_one_mul_eq hS hSs hv
  rw [show k - #{a | w a < v} = r by omega, show #{a | w a = v} - r = t by omega] at h1
  have h1q : (eulerianNumber n 1 : ℚ) * ((r + 1) * (t + 1)) =
      #{a | w a = v - 1} * t * (t + 1) + #{a | w a = v + 1} * r * (r + 1) := by
    exact_mod_cast h1
  rw [div_add_div _ _ (by positivity) (by positivity), div_eq_iff (by positivity)]
  linear_combination -h1q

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
  have hrow := h.multiplicity_nat_of_pos two_pos
  rw [Nat.cast_ofNat] at hrow
  rw [hrow, ← ht, ← hd] at hW
  have e4 : ((if 2 ≤ r then (r + t).choose (r - 2) else 0 : ℕ) : ℚ) =
      (r + t).choose r * r * (r - 1) / ((t + 1) * (t + 2)) := by
    split_ifs with h2r
    · exact Nat.cast_add_choose_sub_two h2r t
    · obtain rfl : r = 1 := by omega
      simp
  have hWq : (d : ℚ) * eulerianNumber n 2 =
      #{a | w a = v - 2} * (r + t).choose (r + 1) +
        ((#{a | w a = v - 1}).choose 2 : ℕ) * (r + t).choose (r + 2) +
        #{a | w a = v - 1} * #{a | w a = v + 1} * d +
        ((#{a | w a = v + 1}).choose 2 : ℕ) *
          ((if 2 ≤ r then (r + t).choose (r - 2) else 0 : ℕ) : ℚ) +
        #{a | w a = v + 2} * (r + t).choose (r - 1) := by
    exact_mod_cast hW
  rw [Nat.cast_add_choose_add_one, Nat.cast_add_choose_add_two, Nat.cast_add_choose_sub_one hr1, e4,
    Nat.cast_choose_two, Nat.cast_choose_two, ← hd] at hWq
  have hd0 : (d : ℚ) ≠ 0 := by
    rw [hd, Nat.cast_ne_zero]
    exact (Nat.choose_pos (by omega)).ne'
  refine mul_left_cancel₀ hd0 ?_
  rw [hWq]
  field_simp

end hasEulerianExteriorWeights

end TauCeti
