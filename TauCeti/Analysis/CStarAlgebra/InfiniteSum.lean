/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Series of nonnegative elements of a C⋆-algebra

Criteria for the convergence of series of nonnegative elements of a (possibly nonunital)
C⋆-algebra `A`. The norm of `A` is monotone on nonnegative elements, but the terms of a convergent
series of nonnegative elements need not have summable norms, so that the comparison test for
absolutely convergent series does not apply.

* `TauCeti.CStarAlgebra.norm_sum_sub_le`: finite sums of increments of a bounded increasing
  sequence of positive elements satisfy the same norm bound.
* `TauCeti.CStarAlgebra.summable_mul_of_nonneg_of_le`: a comparison test after right
  multiplication, using `TauCeti.CStarAlgebra.norm_mul_sq_le_of_nonneg_of_le`.
* `TauCeti.CStarAlgebra.summable_of_nonneg_of_le`: the comparison test. If `0 ≤ b i ≤ c i` and
  `∑ i, c i` converges in norm, so does `∑ i, b i`.
* `TauCeti.CStarAlgebra.summable_sigma_of_nonneg`: a nonnegative family over a sigma type is
  summable if and only if its iterated sums converge.
* `TauCeti.CStarAlgebra.hasSum_mul_of_nonneg`: if the finite partial sums of the nonnegative family
  `b` have norm at most `1` and some of them approximate `a` in the form `(∑ i ∈ s, b i) * a`, then
  `∑ i, b i * a` converges to `a` along all finite sets of indices. The partial sums of `b` need not
  converge in norm. This is how a series of nonnegative elements sums to `1` in the strict topology
  of the multiplier algebra.
* `TauCeti.CStarAlgebra.norm_sum_le_one_of_forall_hasSum_mul`: conversely, if `∑ i, b i * a = a` for
  every `a : A`, then the finite partial sums of `b` have norm at most `1`.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.4.
-/

public section

open Filter Topology Unitization
open scoped CStarAlgebra ComplexOrder

namespace TauCeti.CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {ι : Type*}

/-- **Comparison test in a C⋆-algebra.** If `0 ≤ b i ≤ c i` for all `i` and `∑ i, c i` converges in
norm, then so does `∑ i, b i`. The norms of the terms need not be summable. -/
theorem summable_of_nonneg_of_le {b c : ι → A} (hb : ∀ i, 0 ≤ b i) (hbc : ∀ i, b i ≤ c i)
    (hc : Summable c) : Summable b := by
  rw [summable_iff_vanishing_norm] at hc ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := hc ε hε
  refine ⟨s, fun t ht ↦ lt_of_le_of_lt ?_ (hs t ht)⟩
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (Finset.sum_le_sum fun i _ ↦ hbc i)
    (Finset.sum_nonneg fun i _ ↦ hb i)

/-- A family of nonnegative elements over a sigma type is summable if and only if each of its
partial families `k ↦ b ⟨i, k⟩` is, and the sums of these are summable over `i`. -/
theorem summable_sigma_of_nonneg {κ : ι → Type*} {b : (Σ i, κ i) → A} (hb : ∀ p, 0 ≤ b p) :
    Summable b ↔ (∀ i, Summable fun k ↦ b ⟨i, k⟩) ∧ Summable fun i ↦ ∑' k, b ⟨i, k⟩ := by
  classical
  refine ⟨fun h ↦ ⟨h.sigma_factor, h.sigma⟩, fun ⟨hrow, hsum⟩ ↦ ?_⟩
  rw [summable_iff_vanishing_norm] at hsum ⊢
  intro ε hε
  obtain ⟨S, hS⟩ := hsum (ε / 2) (by positivity)
  have hδ : 0 < ε / 2 / (S.card + 1) := by positivity
  choose t ht using fun i ↦ summable_iff_vanishing_norm.mp (hrow i) _ hδ
  refine ⟨S.sigma t, fun u hu ↦ ?_⟩
  -- group the terms of `u` by their first index
  set I := u.image Sigma.fst
  set r : ι → A := fun i ↦ ∑ k ∈ u.preimage (Sigma.mk i) sigma_mk_injective.injOn, b ⟨i, k⟩
  have hur : ∑ p ∈ u, b p = ∑ i ∈ I, r i := by
    rw [Finset.sum_sigma', Finset.sigma_image_fst_preimage_mk]
  have hr (i : ι) : 0 ≤ r i := Finset.sum_nonneg fun k _ ↦ hb ⟨i, k⟩
  have hrS : ∀ i ∈ S, ‖r i‖ ≤ ε / 2 / (S.card + 1) := fun i hi ↦ by
    refine (ht i _ (Finset.disjoint_left.mpr fun k hk hkt ↦ ?_)).le
    exact Finset.disjoint_left.mp hu (Finset.mem_preimage.mp hk) (Finset.mem_sigma.mpr ⟨hi, hkt⟩)
  have hin : ‖∑ i ∈ I with i ∈ S, r i‖ ≤ ε / 2 := by
    refine (norm_sum_le_of_le _ fun i hi ↦ hrS i (Finset.mem_filter.mp hi).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_left_comm]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr ?_)
    have hcard : (I.filter (· ∈ S)).card ≤ S.card :=
      Finset.card_le_card fun i hi ↦ (Finset.mem_filter.mp hi).2
    exact_mod_cast hcard.trans S.card.le_succ
  have hout : ‖∑ i ∈ I with i ∉ S, r i‖ < ε / 2 := by
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (Finset.sum_le_sum fun i _ ↦ (hrow i).sum_le_tsum _ fun k _ ↦ hb ⟨i, k⟩)
      (Finset.sum_nonneg fun i _ ↦ hr i)).trans_lt (hS _ ?_)
    exact Finset.disjoint_left.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  rw [hur, ← Finset.sum_filter_add_sum_filter_not I (· ∈ S)]
  linarith [norm_add_le (∑ i ∈ I with i ∈ S, r i) (∑ i ∈ I with i ∉ S, r i)]

/-- Let `b` be a family of nonnegative elements whose finite partial sums have norm at most `1`. If
`a` is approximated by the products `(∑ i ∈ s, b i) * a` for some finite sets `s`, then
`∑ i, b i * a = a`, with convergence along all finite sets of indices. -/
theorem hasSum_mul_of_nonneg {b : ι → A} (hb : ∀ i, 0 ≤ b i)
    (hb₁ : ∀ s : Finset ι, ‖∑ i ∈ s, b i‖ ≤ 1) {a : A}
    (ha : ∀ ε > 0, ∃ s : Finset ι, ‖a - (∑ i ∈ s, b i) * a‖ < ε) :
    HasSum (fun i ↦ b i * a) a := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < (ε / 2) ^ 2 / (‖a‖ + 1) := by positivity
  obtain ⟨s, hs⟩ := ha _ hδ
  refine ⟨s, fun t hst ↦ ?_⟩
  -- the defect `a - B * a` is controlled, for all `B ≥ ∑ i ∈ s, b i`, by its value at `s`
  have key : ‖a - (∑ i ∈ t, b i) * a‖ ≤ ε / 2 := by
    refine CStarAlgebra.norm_sub_mul_self_le_of_inr a (Finset.sum_nonneg fun i _ ↦ hb i)
      (Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ ↦ hb i) (hb₁ t) (by positivity) ?_
    have h : star (a : A⁺¹) * (1 - ((∑ i ∈ s, b i : A) : A⁺¹)) * (a : A⁺¹) =
        ((star a * (a - (∑ i ∈ s, b i) * a) : A) : A⁺¹) := by
      rw [inr_mul, inr_sub, inr_mul, inr_star, mul_assoc, sub_mul, one_mul]
    rw [h, norm_inr]
    calc ‖star a * (a - (∑ i ∈ s, b i) * a)‖ ≤ ‖a‖ * ((ε / 2) ^ 2 / (‖a‖ + 1)) := by
          refine (norm_mul_le _ _).trans ?_
          rw [norm_star]
          gcongr
      _ ≤ (ε / 2) ^ 2 := by
          rw [mul_div_left_comm]
          exact mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).mpr (by linarith))
  rw [← Finset.sum_mul, dist_comm, dist_eq_norm]
  linarith

/-- If `b` is a family of nonnegative elements with `∑ i, b i * a = a` for every `a : A`, then the
finite partial sums of `b` have norm at most `1`. -/
theorem norm_sum_le_one_of_forall_hasSum_mul {b : ι → A} (hb : ∀ i, 0 ≤ b i)
    (h : ∀ a : A, HasSum (fun i ↦ b i * a) a) (s : Finset ι) : ‖∑ i ∈ s, b i‖ ≤ 1 := by
  set B := ∑ i ∈ s, b i with hB
  have hB₀ : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hb i
  -- with `c = √B`, comparing partial sums in `∑ i, c * b i * c = c * c` gives `B * B ≤ B`
  set c := CFC.sqrt B
  have hcc : c * c = B := CFC.sqrt_mul_sqrt_self B
  have hc : IsSelfAdjoint c := .of_nonneg (CFC.sqrt_nonneg B)
  have hle : star B * B ≤ B := by
    have h' : ∑ i ∈ s, c * (b i * c) ≤ c * c := by
      refine sum_le_hasSum s (fun i _ ↦ ?_) ((h c).mul_left c)
      simpa [hc.star_eq, mul_assoc] using star_left_conjugate_nonneg (hb i) c
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← hB, hcc] at h'
    refine le_of_eq_of_le ?_ h'
    rw [(IsSelfAdjoint.of_nonneg hB₀).star_eq]
    simp only [← hcc, mul_assoc]
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg B)
  rw [CStarRing.norm_star_mul_self] at hn
  by_contra! hlt
  nlinarith

variable {E : Type*} [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

/-- Finite sums of increments of an increasing positive sequence satisfy the same uniform
norm bound as the sequence, even for nonconsecutive indices. -/
theorem norm_sum_sub_le {v : ℕ → E} {C : ℝ} (hv0 : 0 ≤ v 0) (hv : ∀ n, ‖v n‖ ≤ C)
    (hmono : ∀ n, v n ≤ v (n + 1)) (s : Finset ℕ) : ‖∑ n ∈ s, (v (n + 1) - v n)‖ ≤ C := by
  have ht0 : ∀ n, 0 ≤ v (n + 1) - v n := fun n => sub_nonneg.mpr (hmono n)
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
    (Finset.sum_nonneg fun i _ => ht0 i)).trans (hv n)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hn fun i _ _ => ht0 i).trans ?_
  rw [Finset.sum_range_sub v]
  exact sub_le_self _ hv0

/-- A comparison test after right multiplication. If the partial sums of a positive family
are bounded, summability after multiplication by `y` descends from a dominating family. -/
theorem summable_mul_of_nonneg_of_le {ι : Type*} {f t : ι → E} (hf0 : ∀ n, 0 ≤ f n)
    (hft : ∀ n, f n ≤ t n) {C : ℝ} (hf1 : ∀ s : Finset ι, ‖∑ n ∈ s, f n‖ ≤ C) {y : E}
    (hty : Summable fun n => t n * y) : Summable fun n => f n * y := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hC := (norm_nonneg _).trans (hf1 ∅)
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hty (ε ^ 2 / (C * ‖y‖ + 1)) (by positivity)
  refine ⟨s, fun u hu => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have h := hs u hu
  rw [← Finset.sum_mul, lt_div_iff₀ (by positivity)] at h
  rw [← Finset.sum_mul]
  refine (norm_mul_sq_le_of_nonneg_of_le (Finset.sum_nonneg fun n _ => hf0 n)
    (Finset.sum_le_sum fun n _ => hft n) y).trans_lt (lt_of_le_of_lt ?_ h)
  rw [← mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hf1 u) (norm_nonneg _)) zero_le_one)
    (norm_nonneg _)

end TauCeti.CStarAlgebra
