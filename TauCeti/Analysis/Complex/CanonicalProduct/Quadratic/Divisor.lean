/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CanonicalProduct.Divisor
import TauCeti.Analysis.Complex.CanonicalProduct.Quadratic.Basic

/-!
# Paired quadratic divisor products

Throughout, assume the inverse squares of the zero norms are summable with multiplicities.
When opposite points have equal zero multiplicities, pairing them collapses the genus-one product
`TauCeti.divisorProductOne f z` into a product of the factors `1 - z ^ 2 / ρ ^ 2` over any family
that represents each pair once (`TauCeti.hasProd_divisorProductOne_of_neg_eq`).

When an even entire function `g` has all its zeros on the imaginary axis, this gives the paired
quadratic factors `1 + z ^ 2 / (Im ρ) ^ 2` over the upper half-plane
(`Differentiable.hasProd_divisorProductOne_im_pos`). Their product can be flattened into
a `0`-padded `ℕ`-indexed sequence (`Differentiable.exists_paired_seq_divisorProductOne`).

## Main results

* `TauCeti.hasProd_divisorProductOne_of_neg_eq`: `divisorProductOne f z` as the product of the
  factors `1 - z ^ 2 / a i ^ 2` when opposite zeros have equal multiplicities.
* `Differentiable.hasProd_divisorProductOne_im_pos`: `divisorProductOne g z` as a product over
  `{ρ ∈ d.support | 0 < ρ.im}`.
* `Differentiable.exists_paired_seq_divisorProductOne`: represents `divisorProductOne g` by a
  nonnegative sequence `γ : ℕ → ℝ` with `Summable (fun n ↦ (γ n)⁻¹ ^ 2)`.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions*, Ann. of Math. (2) **186**
  (2017), no. 3, 767–911, Appendix B.1, (B.3), p. 902.
-/

public section

open Complex Filter Metric Topology
open scoped BigOperators

namespace TauCeti

/-- **Pairing opposite zeros.** Assume the inverse squares of the zero norms are summable
with multiplicities and opposite points have equal zero multiplicities. If the squares `a i ^ 2`
are distinct and include the square of every nonzero point of positive divisor, the genus-one
product of `f` is the product of `1 - z ^ 2 / a i ^ 2` with multiplicities. Points of nonpositive
divisor and the origin contribute factors of `1`. -/
theorem hasProd_divisorProductOne_of_neg_eq {ι : Type*} {f : ℂ → ℂ}
    (hneg : ∀ ρ, (MeromorphicOn.divisor f Set.univ (-ρ)).toNat =
      (MeromorphicOn.divisor f Set.univ ρ).toNat)
    (hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2))
    {a : ι → ℂ} (ha : Function.Injective fun i ↦ a i ^ 2)
    (hmem : ∀ ρ, 0 < MeromorphicOn.divisor f Set.univ ρ → ρ ≠ 0 → ∃ i, a i ^ 2 = ρ ^ 2)
    (z : ℂ) :
    HasProd (fun i ↦ (1 - z ^ 2 / a i ^ 2) ^ (MeromorphicOn.divisor f Set.univ (a i)).toNat)
      (divisorProductOne f z) := by
  have hprod := hasProd_divisorProductOne hsum z
  generalize MeromorphicOn.divisor f Set.univ = d at hneg hmem hprod
  have hd {u v : ℂ} (h : u ^ 2 = v ^ 2) : (d u).toNat = (d v).toNat := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
    exacts [rfl, hneg v]
  have hsqrt (c : ℂ) : ∃ r : ℂ, r ^ 2 = c := ⟨_, cpow_nat_inv_pow c two_ne_zero⟩
  choose r hr using hsqrt
  -- The product over the square roots of `c` is a single quadratic factor.
  have hfiber (c : ℂ) : HasProd (fun ρ : {ρ : ℂ // ρ ^ 2 = c} ↦
      weierstrassFactor 1 ((ρ : ℂ)⁻¹ * z) ^ (d ρ).toNat)
      ((1 - z ^ 2 / c) ^ (d (r c)).toNat) := by
    let s : Finset ℂ := {r c, -r c}
    have hs (ρ : ℂ) : ρ ∈ (s : Set ℂ) ↔ ρ ^ 2 = c := by
      rw [← hr c, sq_eq_sq_iff_eq_or_eq_neg, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
    have hval : ∏ ρ ∈ s, weierstrassFactor 1 (ρ⁻¹ * z) ^ (d ρ).toNat =
        (1 - z ^ 2 / c) ^ (d (r c)).toNat := by
      rcases eq_or_ne (r c) 0 with h0 | h0
      · obtain rfl : c = 0 := by rw [← hr c, h0, zero_pow two_ne_zero]
        simp [s, h0]
      · rw [Finset.prod_pair (self_ne_neg.2 h0), hneg,
          weierstrassFactor_one_left_inv_mul_pow_mul_neg_inv_mul_pow, hr c]
    rw [← hval, ← (Equiv.subtypeEquivRight hs).hasProd_iff]
    simpa only [Function.comp_def, Equiv.subtypeEquivRight_apply_coe] using
      s.hasProd fun ρ ↦ weierstrassFactor 1 (ρ⁻¹ * z) ^ (d ρ).toNat
  have h := ((Equiv.sigmaFiberEquiv fun ρ : ℂ ↦ ρ ^ 2).hasProd_iff.2 hprod).sigma hfiber
  refine ((ha.hasProd_iff fun c hc ↦ ?_).2 h).congr_fun fun i ↦ ?_
  · -- A square `c` outside the family is `0` or the square of a point of multiplicity zero.
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have hdr : (d (r c)).toNat = 0 := by
        apply Int.toNat_eq_zero.mpr
        by_contra hne
        obtain ⟨i, hi⟩ := hmem (r c) (lt_of_not_ge hne) fun h0 ↦
          hc0 (by rw [← hr c, h0, zero_pow two_ne_zero])
        exact hc ⟨i, hi.trans (hr c)⟩
      simp [hdr]
  · simp only [Function.comp_apply, hd (hr (a i ^ 2))]

end TauCeti

open TauCeti

namespace Differentiable

/-- Grouping each upper-half-plane zero `ρ` (`Im ρ > 0`) of an even entire function `g` with `-ρ`
exhibits `divisorProductOne g z` as a convergent product over `{ρ ∈ d.support | 0 < ρ.im}`, when all
zeros of `g` are on the imaginary axis and the inverse squares of their norms are summable
with multiplicities. -/
theorem hasProd_divisorProductOne_im_pos {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (heven : g.Even) (hzeros : ∀ z : ℂ, g z = 0 → z.re = 0)
    (hsum : Summable (fun ρ : (MeromorphicOn.divisor g Set.univ).support ↦
      ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2))
    (z : ℂ) :
    HasProd (fun ρ : {ρ : ℂ | ρ ∈ (MeromorphicOn.divisor g Set.univ).support ∧ 0 < ρ.im} ↦
        (1 + z ^ 2 / (ρ.val.im : ℂ) ^ 2) ^ (MeromorphicOn.divisor g Set.univ ρ.val).toNat)
      (divisorProductOne g z) := by
  have ha : AnalyticOnNhd ℂ g Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hg
  have hsupp_re {ρ : ℂ} (hρ : ρ ∈ (MeromorphicOn.divisor g Set.univ).support) : ρ.re = 0 :=
    ha.support_divisor_subset (fun z _ hz ↦ Set.mem_ofPred.2 (hzeros z hz)) hρ
  have hneg := ha.divisor_neg_eq_of_even heven
  have hsq {ρ : ℂ} (hρ : ρ.re = 0) : ρ ^ 2 = -(ρ.im : ℂ) ^ 2 := by
    have him : ρ = (ρ.im : ℂ) * I := by simpa [hρ] using (re_add_im ρ).symm
    conv_lhs => rw [him, mul_pow, I_sq, mul_neg_one]
  refine (hasProd_divisorProductOne_of_neg_eq (fun ρ ↦ congrArg Int.toNat (hneg ρ)) hsum
    (a := fun ρ : {ρ : ℂ | ρ ∈ (MeromorphicOn.divisor g Set.univ).support ∧ 0 < ρ.im} ↦ ρ.val)
    (fun ρ σ h ↦ ?_) (fun ρ hρ hρ0 ↦ ?_) z).congr_fun fun ρ ↦ ?_
  · refine Subtype.ext ((sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_right fun hσ ↦ ?_)
    have him := congrArg im hσ
    rw [neg_im] at him
    linarith [ρ.property.2, σ.property.2]
  · have hρ : ρ ∈ (MeromorphicOn.divisor g Set.univ).support := hρ.ne'
    have him : ρ.im ≠ 0 := fun h ↦ hρ0 (Complex.ext (hsupp_re hρ) h)
    rcases him.lt_or_gt with h | h
    · exact ⟨⟨-ρ, by simpa only [Function.mem_support, hneg] using hρ, by simpa using h⟩,
        neg_sq ρ⟩
    · exact ⟨⟨ρ, hρ, h⟩, rfl⟩
  · rw [hsq (hsupp_re ρ.property.1), div_neg, sub_neg_eq_add]

/-- Every entire even function `g` with zeros on the imaginary axis and inverse-square summable
divisor has `divisorProductOne g` represented by a nonnegative sequence `γ : ℕ → ℝ` with
`Summable (fun n ↦ (γ n)⁻¹ ^ 2)`. -/
theorem exists_paired_seq_divisorProductOne {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (heven : g.Even) (hzeros : ∀ z : ℂ, g z = 0 → z.re = 0)
    (hsum : Summable (fun ρ : (MeromorphicOn.divisor g Set.univ).support ↦
      ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2)) :
    ∃ γ : ℕ → ℝ, (∀ n, 0 ≤ γ n) ∧ Summable (fun n ↦ (γ n)⁻¹ ^ 2) ∧
      ∀ z : ℂ, divisorProductOne g z =
        ∏' n : ℕ, (1 + z ^ 2 / (γ n : ℂ) ^ 2) := by
  have hprod_pos := hasProd_divisorProductOne_im_pos hg heven hzeros hsum
  have hsupp_re : (MeromorphicOn.divisor g Set.univ).support ⊆ {z : ℂ | z.re = 0} :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg).support_divisor_subset
      fun z _ hz ↦ Set.mem_ofPred.2 (hzeros z hz)
  generalize MeromorphicOn.divisor g Set.univ = d at hprod_pos hsupp_re hsum
  let Spos : Set ℂ := {ρ : ℂ | ρ ∈ d.support ∧ 0 < ρ.im}
  have hSpos_sub : Spos ⊆ d.support := fun _ h ↦ h.1
  have hSpos_sum : Summable (fun ρ : Spos ↦ ((d ρ.val).toNat : ℝ) * (ρ.val.im)⁻¹ ^ 2) := by
    refine (hsum.comp_injective (Set.inclusion_injective hSpos_sub)).congr fun ρ ↦ ?_
    have hnorm : ‖(ρ.val)⁻¹‖ = (ρ.val.im)⁻¹ := by
      rw [norm_inv, ← Complex.abs_im_eq_norm.mpr (Set.mem_ofPred.1 (hsupp_re ρ.property.1)),
        abs_of_pos ρ.property.2]
    dsimp only [Function.comp_apply, Set.inclusion]
    rw [hnorm]
  obtain ⟨γ, hγ_nonneg, hγ_sum, hγ_prod⟩ :=
    exists_nat_seq_tprod_one_add_div_sq (fun ρ : Spos ↦ ρ.property.2) hSpos_sum
  exact ⟨γ, hγ_nonneg, hγ_sum, fun z ↦ (hprod_pos z).tprod_eq.symm.trans (hγ_prod z)⟩

end Differentiable
