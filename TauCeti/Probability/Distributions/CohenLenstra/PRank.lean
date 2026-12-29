/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.CohenLenstra.Basic
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Binomial
import TauCeti.GroupTheory.FiniteAbelian.InverseAutSum

/-!
# The rank law of the Cohen–Lenstra distribution

The `p`-rank of a finite abelian `p`-group `A` is the number `k` of its cyclic factors, so that
`A` has `p ^ k` elements killed by `p`. This file computes its law under the Cohen–Lenstra
distribution `μ_{p,u}`:

`μ_{p,u}(p-rank = k) = p ^ (-k (k + u)) ∏_{i ≥ 1} (1 - p ^ (-i)) /
  (∏_{i=1}^{k} (1 - p ^ (-i)) ∏_{i=1}^{k+u} (1 - p ^ (-i)))`.

For odd `p` and `u = 0` it is the conjectural law of the `p`-rank of the class groups of imaginary
quadratic fields, and for `u = 1` that of real quadratic fields.

## Proof

Put `q = p⁻¹`. The groups of order `p ^ (m + k)` and rank `k` contribute
`q ^ (k ^ 2 + m) [m + k - 1, m]_q / (q; q)_k` to the sum of the inverse automorphism counts
(`TauCeti.FinAbPGroupClass.sum_filter_card_parts_inv_natCard_addEquiv_toGroup`), so with the weights
`|A| ^ (-u) = q ^ (u (m + k))` the groups of rank `k` contribute

`q ^ (k (k + u)) / (q; q)_k ∑_m [m + k - 1, m]_q (q ^ (u + 1)) ^ m =
  q ^ (k (k + u)) / ((q; q)_k (q ^ (u + 1); q)_k)`

by the q-binomial series (`TauCeti.hasSum_gaussianBinomial_mul_pow`). Multiplying by the constant
`c_{p,u}` gives the law, because `(q; q)_{k + u} c_{p,u} = (q; q)_u (q ^ (u + 1); q)_k c_{p,u}` and
`(q; q)_u c_{p,u} = c_{p,0}`.

## Main results

* `TauCeti.Probability.hasSum_indicator_inv_natCard_pow_mul_natCard_addEquiv_toGroup`: the weighted
  inverse automorphism sum over the groups of rank `k`.
* `TauCeti.Probability.cohenLenstraPMF_toOuterMeasure_card_parts_eq`: the law of the number of
  parts of the partition of a class.
* `TauCeti.Probability.cohenLenstraPMF_toOuterMeasure_natCard_torsionBy_eq`: **the `p`-rank law**,
  the mass of the groups with exactly `p ^ k` elements killed by `p`.

## References

* M. M. Wood, *Random integral matrices and the Cohen–Lenstra heuristics*, Amer. J. Math. 141
  (2019); arXiv:1504.04391, Corollary 3.5.
* H. Cohen and H. W. Lenstra, *Heuristics on class groups of number fields*, in *Number Theory
  Noordwijkerhout 1983*, Lecture Notes in Math. 1068, Springer, 1984.
-/

public section

open scoped ENNReal

open TauCeti.FinAbPGroupClass

namespace TauCeti.Probability

variable {p : ℕ}

/-- **The weighted inverse automorphism sum over the groups of rank `k`.** For a prime `p`, with
`q = p⁻¹`, the sum of `1 / (|A| ^ u |Aut A|)` over the isomorphism classes of finite abelian
`p`-groups `A` with exactly `k` cyclic factors is
`q ^ (k (k + u)) / ((q; q)_k (q ^ (u + 1); q)_k)`. -/
theorem hasSum_indicator_inv_natCard_pow_mul_natCard_addEquiv_toGroup (hp : p.Prime) (u k : ℕ) :
    HasSum ({A : FinAbPGroupClass | Multiset.card A.2.parts = k}.indicator fun A ↦
        ((Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A))⁻¹)
      ((p : ℝ)⁻¹ ^ (k * (k + u)) / (qPochhammer (p : ℝ)⁻¹ (p : ℝ)⁻¹ k *
        qPochhammer ((p : ℝ)⁻¹ ^ (u + 1)) (p : ℝ)⁻¹ k)) := by
  set q : ℝ := (p : ℝ)⁻¹ with hq_def
  set f : FinAbPGroupClass → ℝ := {A : FinAbPGroupClass | Multiset.card A.2.parts = k}.indicator
    fun A ↦ ((Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A))⁻¹ with hf_def
  have hq : ‖q‖ < 1 := RCLike.norm_natCast_inv_lt_one (K := ℝ) hp.one_lt
  have hz : ‖q ^ (u + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq u.succ_ne_zero
  have hf0 (A : FinAbPGroupClass) : 0 ≤ f A := Set.indicator_nonneg (fun _ _ ↦ by positivity) A
  -- The classes of order `p ^ n` and rank `k`.
  have hn (n : ℕ) : ∑ μ : n.Partition, f ⟨n, μ⟩ = q ^ (u * n) *
      ∑ μ : n.Partition with Multiset.card μ.parts = k,
        ((Nat.card (toGroup p ⟨n, μ⟩ ≃+ toGroup p ⟨n, μ⟩) : ℝ))⁻¹ := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [hf_def, Set.indicator_apply, Set.mem_ofPred_eq, card_toGroup, mul_inv, Nat.cast_pow,
      mul_ite, mul_zero, hq_def, inv_pow]
    rw [← pow_mul, mul_comm n u]
  -- Those of order `p ^ (m + k)` give the terms of the q-binomial series.
  have hsum : HasSum (fun n ↦ ∑ μ : n.Partition, f ⟨n, μ⟩)
      (q ^ (k * (k + u)) / (qPochhammer q q k * qPochhammer (q ^ (u + 1)) q k)) := by
    refine ((add_left_injective k).hasSum_iff fun n hnk ↦ ?_).1 ?_
    · refine Finset.sum_eq_zero fun μ _ ↦ Set.indicator_of_notMem (fun hμ ↦ hnk ?_) _
      have hle : Multiset.card μ.parts ≤ n := μ.card_parts_le
      exact ⟨n - k, Nat.sub_add_cancel (hμ ▸ hle)⟩
    · rw [div_mul_eq_div_mul_one_div, one_div]
      refine ((hasSum_gaussianBinomial_mul_pow hq hz k).mul_left _).congr_fun fun m ↦ ?_
      rw [Function.comp_apply, hn, sum_filter_card_parts_inv_natCard_addEquiv_toGroup hp]
      ring
  have hs : Summable f := by
    refine (summable_sigma_of_nonneg hf0).2 ⟨fun _ ↦ .of_finite, ?_⟩
    simpa only [tsum_fintype] using hsum.summable
  exact (hs.hasSum.sigma fun n ↦ hasSum_fintype _).unique hsum ▸ hs.hasSum

/-- **The law of the number of cyclic factors** under the Cohen–Lenstra distribution: for a prime
`p`, with `q = p⁻¹`, the classes whose partition has exactly `k` parts have total mass
`q ^ (k (k + u)) c_{p,0} / ((q; q)_k (q; q)_{k + u})`, where
`c_{p,0} = ∏_{i ≥ 1} (1 - p ^ (-i))`. -/
theorem cohenLenstraPMF_toOuterMeasure_card_parts_eq (hp : p.Prime) (u k : ℕ) :
    (cohenLenstraPMF hp u).toOuterMeasure {A | Multiset.card A.2.parts = k} =
      ENNReal.ofReal ((p : ℝ)⁻¹ ^ (k * (k + u)) * cohenLenstraConstant p 0 /
        (qPochhammer (p : ℝ)⁻¹ (p : ℝ)⁻¹ k * qPochhammer (p : ℝ)⁻¹ (p : ℝ)⁻¹ (k + u))) := by
  have hq := RCLike.norm_natCast_inv_lt_one (K := ℝ) hp.one_lt
  have h := (hasSum_indicator_inv_natCard_pow_mul_natCard_addEquiv_toGroup hp u k).mul_left
    (cohenLenstraConstant p u)
  have h0 (A : FinAbPGroupClass) : 0 ≤ cohenLenstraConstant p u *
      {A : FinAbPGroupClass | Multiset.card A.2.parts = k}.indicator (fun A ↦
        ((Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A))⁻¹) A :=
    mul_nonneg (cohenLenstraConstant_nonneg p u) (Set.indicator_nonneg (fun _ _ ↦ by positivity) A)
  rw [PMF.toOuterMeasure_apply]
  calc
    _ = ∑' A, ENNReal.ofReal (cohenLenstraConstant p u *
        {A : FinAbPGroupClass | Multiset.card A.2.parts = k}.indicator (fun A ↦
          ((Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A))⁻¹) A) := by
      refine tsum_congr fun A ↦ ?_
      by_cases hA : A ∈ {A : FinAbPGroupClass | Multiset.card A.2.parts = k}
      · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, cohenLenstraPMF_apply,
          cohenLenstraWeight_def, div_eq_mul_inv]
      · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA, mul_zero, ENNReal.ofReal_zero]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg h0 h.summable, h.tsum_eq]
      congr 1
      -- `c_{p,0} = (q; q)_u c_{p,u}` and `(q; q)_{k + u} = (q; q)_u (q ^ (u + 1); q)_k`.
      have hu := qPochhammer_ne_zero_of_norm_lt_one hq hq.le u
      rw [cohenLenstraConstant_eq_qPochhammer_mul p 0 u, zero_add, pow_one, zero_add,
        add_comm k u, ← qPochhammer_self_mul_qPochhammer_pow_succ, ← mul_div_assoc,
        ← mul_div_mul_left _ _ hu]
      congr 1 <;> ring

/-- **The `p`-rank law of the Cohen–Lenstra distribution.** For a prime `p` and `u ≥ 0`, a random
finite abelian `p`-group `A` with law `μ_{p,u}` has `p`-rank `k`, that is, exactly `p ^ k` elements
killed by `p`, with probability

`p ^ (-k (k + u)) ∏_{i=1}^{k} (1 - p ^ (-i))⁻¹ ∏_{i=1}^{k+u} (1 - p ^ (-i))⁻¹
  ∏_{i ≥ 1} (1 - p ^ (-i))`. -/
theorem cohenLenstraPMF_toOuterMeasure_natCard_torsionBy_eq (hp : p.Prime) (u k : ℕ) :
    (cohenLenstraPMF hp u).toOuterMeasure
        {A | Nat.card (AddSubgroup.torsionBy (toGroup p A) (p : ℤ)) = p ^ k} =
      ENNReal.ofReal ((p : ℝ)⁻¹ ^ (k * (k + u)) * cohenLenstraConstant p 0 /
        (qPochhammer (p : ℝ)⁻¹ (p : ℝ)⁻¹ k * qPochhammer (p : ℝ)⁻¹ (p : ℝ)⁻¹ (k + u))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simp only [card_torsionBy_prime, (Nat.pow_right_injective hp.two_le).eq_iff,
    cohenLenstraPMF_toOuterMeasure_card_parts_eq]

end TauCeti.Probability
