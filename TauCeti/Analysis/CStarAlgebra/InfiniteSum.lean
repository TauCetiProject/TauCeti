/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-!
# Series of nonnegative elements of a C⋆-algebra

Criteria for the convergence of series of nonnegative elements of a (possibly nonunital)
C⋆-algebra `A`. The norm of `A` is monotone on nonnegative elements, but the terms of a convergent
series of nonnegative elements need not have summable norms, so that the comparison test for
absolutely convergent series does not apply.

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
  have hicc (u : Finset ι) : ((∑ i ∈ u, b i : A) : A⁺¹) ∈ Set.Icc (0 : A⁺¹) 1 :=
    CStarAlgebra.inr_mem_Icc_iff_norm_le.mpr ⟨Finset.sum_nonneg fun i _ ↦ hb i, hb₁ u⟩
  have hle : ((∑ i ∈ s, b i : A) : A⁺¹) ≤ ((∑ i ∈ t, b i : A) : A⁺¹) :=
    (inr_le_inr_iff ℂ).mpr (Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ ↦ hb i)
  -- the defect `a - B a` is controlled, for all `B ≥ ∑ i ∈ s, b i`, by its value at `s`
  have key : ‖(a : A⁺¹) - ((∑ i ∈ t, b i : A) : A⁺¹) * (a : A⁺¹)‖ ≤ ε / 2 := by
    refine CStarAlgebra.norm_sub_mul_self_le (a : A⁺¹) (hicc s).1 ⟨hle, (hicc t).2⟩
      (by positivity) ?_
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
  rw [← inr_mul, ← inr_sub, norm_inr] at key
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
    nth_rw 1 [← hcc]
    rw [mul_assoc, ← hcc, mul_assoc]
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg B)
  rw [CStarRing.norm_star_mul_self] at hn
  by_contra! hlt
  nlinarith

end TauCeti.CStarAlgebra
