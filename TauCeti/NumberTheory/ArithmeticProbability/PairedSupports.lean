/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.PrimeModel
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Data.Fintype.Card.Embedding

/-!
# Paired supports and collision control in the centered prime model

For a finite set `P` of primes write `u_p = 1 / p`, `v_p = u_p (1 - u_p)` and
`ν_p(e) = u_p (1 - u_p) ^ e + (1 - u_p) (-u_p) ^ e` for the `e`-th central moment of a Bernoulli
variable of mean `u_p`. By `TauCeti.Probability.sum_piFinset_prod_mul_prod_image_eq_sum_piAntidiag`,
the unit-weight model `k`-th moment of the centered prime sum `∑ p ∈ P, (1_{p ∣ n} - u_p)` is

  `M_k = ∑ α ∈ P.piAntidiag k, multinomial P α ∏ p ∈ P, ν_p(α p)`,

the sum over the multiplicity vectors `α` of total `k` supported on `P`. Since `ν_p(0) = 1`,
`ν_p(1) = 0` and `ν_p(2) = v_p`, only multiplicity vectors whose nonzero entries are at least `2`
contribute, and their support has at most `k / 2` elements. This file splits `M_k` accordingly.

* The *paired* vectors, with every entry `0` or `2`, give exactly
  `(2r)! / 2 ^ r · H_r` in `M_{2r}`, where `H_r = ∑_{S ⊆ P, #S = r} ∏ p ∈ S, v_p` is the
  elementary symmetric sum of the variances. Since
  `r! H_r ≤ V ^ r ≤ r! H_r + (r.choose 2) Q V ^ (r - 2)` for `V = ∑ p ∈ P, v_p` and
  `Q = ∑ p ∈ P, v_p ^ 2`
  (`Finset.factorial_mul_sum_powersetCard_prod_le_sum_pow`,
  `Finset.sum_pow_le_factorial_mul_sum_powersetCard_prod_add`), this is the Gaussian moment
  `(2r)! / (2 ^ r r!) · V ^ r` up to a collision error controlled by `Q`.
* For a fixed support `S` of size `s`, the vectors with every entry on `S` at least `2` number
  at most `(k - s - 1).choose (s - 1)`, each with coefficient at most `k! / 2 ^ s` and product at
  most `∏ p ∈ S, v_p`.
* Summing this over the supports of size at most `(k - 1) / 2` bounds the part of `M_k` from
  the vectors with small support by
  `R_k = k! ∑_{s = 1}^{(k - 1) / 2} (k - s - 1).choose (s - 1) V ^ s / (2 ^ s s!)`. For odd `k`
  this is all of `M_k`; for even `k = 2r` the remaining vectors have support of size `r`, and are
  the paired ones.

All terms are nonnegative, and no lower bound on `V` is needed. As in
`TauCeti.Probability.sum_piFinset_prod_mul_prod_image_eq_sum_piAntidiag`, the statements do not
assume `P` to consist of primes.

## References

* A. Granville and K. Soundararajan, *Sieving and the Erdős–Kac theorem*, in Equidistribution in
  Number Theory, An Introduction, Springer (2007), 15–27, proof of Proposition 2.
-/

public section

open Finset

namespace TauCeti

namespace Probability

/-- Every partial sum of the unit-weight multinomial model moment
`∑ α, multinomial P α ∏ p ∈ P, ν_p(α p)` is nonnegative, where
`ν_p(e) = (1 / p) (1 - 1 / p) ^ e + (1 - 1 / p) (-1 / p) ^ e`. -/
theorem sum_multinomial_mul_prod_nonneg (P : Finset ℕ) (A : Finset (ℕ → ℕ)) :
    0 ≤ ∑ α ∈ A, (Nat.multinomial P α : ℝ) * ∏ p ∈ P,
      ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) :=
  sum_nonneg fun α _ ↦ mul_nonneg (Nat.cast_nonneg _) <| prod_nonneg fun p _ ↦
    inv_mul_one_sub_inv_pow_add_one_sub_inv_mul_neg_inv_pow_nonneg p (α p)

/-- A multiplicity vector vanishing on `P \ S`, where `S ⊆ P`, has the same model term over `P`
and over `S`: zero multiplicities contribute the factor `ν_p(0) = 1` and the factorial `0! = 1`. -/
private theorem multinomial_mul_prod_eq_of_subset {P S : Finset ℕ} (hSP : S ⊆ P) {α : ℕ → ℕ}
    (hα : ∀ p ∈ P, p ∉ S → α p = 0) :
    (Nat.multinomial P α : ℝ) * ∏ p ∈ P,
        ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) =
      (Nat.multinomial S α : ℝ) * ∏ p ∈ S,
        ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) := by
  classical
  rw [← Nat.multinomial_congr_of_sdiff hSP
      (fun p hp ↦ hα p (mem_sdiff.1 hp).1 (mem_sdiff.1 hp).2) fun _ _ ↦ rfl,
    ← prod_subset hSP fun p hp hpS ↦ by rw [hα p hp hpS]; ring]

/-- The multiplicity vector which is `2` on an `r`-subset `S` of `P` and `0` elsewhere has total
`2 r`. -/
private theorem sum_ite_mem_two_eq {P S : Finset ℕ} {r : ℕ} (hSP : S ⊆ P) (hcard : #S = r) :
    ∑ p ∈ P, (if p ∈ S then 2 else 0) = 2 * r := by
  simp [inter_eq_right.2 hSP, hcard, mul_comm]

/-- The paired multiplicity vector which is `2` on an `r`-subset `S` of `P` and `0` elsewhere has
multinomial coefficient `(2r)! / 2 ^ r` and model product `∏ p ∈ S, v_p`, since `ν_p(2) = v_p` and
`ν_p(0) = 1`. -/
private theorem multinomial_mul_prod_ite_mem_eq {P S : Finset ℕ} {r : ℕ} (hSP : S ⊆ P)
    (hcard : #S = r) :
    (Nat.multinomial P (fun p ↦ if p ∈ S then 2 else 0) : ℝ) * ∏ p ∈ P,
        ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ (if p ∈ S then 2 else 0) +
          (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ (if p ∈ S then 2 else 0)) =
      (2 * r).factorial / 2 ^ r * ∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) := by
  classical
  -- The multiplicity factorials multiply to `2 ^ r`.
  have hfac : ∏ p ∈ P, (if p ∈ S then 2 else 0).factorial = 2 ^ r := by
    rw [prod_congr rfl fun p _ ↦ show (if p ∈ S then 2 else 0).factorial =
        if p ∈ S then 2 else 1 by split_ifs <;> rfl,
      prod_ite_mem, inter_eq_right.2 hSP, prod_const, hcard]
  have hmult : (Nat.multinomial P fun p ↦ if p ∈ S then 2 else 0 : ℝ) =
      (2 * r).factorial / 2 ^ r := by
    rw [eq_div_iff (by positivity)]
    have h := Nat.multinomial_spec P fun p ↦ if p ∈ S then 2 else 0
    rw [hfac, sum_ite_mem_two_eq hSP hcard] at h
    exact_mod_cast (mul_comm _ _).trans h
  rw [hmult, prod_congr rfl fun (p : ℕ) _ ↦ show
      ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ (if p ∈ S then 2 else 0) +
        (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ (if p ∈ S then 2 else 0)) =
        if p ∈ S then (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) else 1 by split_ifs <;> ring,
    prod_ite_mem, inter_eq_right.2 hSP]

/-- **The paired prime contribution.** In the unit-weight model moment of order `2 r`, the
multiplicity vectors with every entry `0` or `2` contribute `(2r)! / 2 ^ r` times the elementary
symmetric sum `∑_{S ⊆ P, #S = r} ∏ p ∈ S, v_p` of the variances `v_p = (1 / p) (1 - 1 / p)`. Here
`ν_p(e) = (1 / p) (1 - 1 / p) ^ e + (1 - 1 / p) (-1 / p) ^ e`, so that `ν_p(0) = 1` and
`ν_p(2) = v_p`. -/
theorem sum_filter_piAntidiag_multinomial_mul_prod_eq_factorial_div_mul_sum_powersetCard
    (P : Finset ℕ) (r : ℕ) :
    ∑ α ∈ P.piAntidiag (2 * r) with ∀ p ∈ P, α p = 0 ∨ α p = 2,
        (Nat.multinomial P α : ℝ) * ∏ p ∈ P,
          ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) =
      (2 * r).factorial / 2 ^ r * ∑ S ∈ P.powersetCard r, ∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) := by
  classical
  -- A paired vector is `2` on the set `S` of its nonzero entries, an `r`-subset of `P`.
  rw [mul_sum]
  symm
  refine sum_nbij' (fun S p ↦ if p ∈ S then 2 else 0) (fun α ↦ {p ∈ P | α p = 2}) (fun S hS ↦ ?_)
    (fun α hα ↦ ?_) (fun S hS ↦ ?_) (fun α hα ↦ ?_) (fun S hS ↦ ?_)
  · obtain ⟨hSP, hcard⟩ := mem_powersetCard.1 hS
    simp only [mem_filter, mem_piAntidiag]
    refine ⟨⟨sum_ite_mem_two_eq hSP hcard, fun p hp ↦ ?_⟩, fun p _ ↦ ?_⟩
    · by_cases hpS : p ∈ S
      · exact hSP hpS
      · simp [hpS] at hp
    · by_cases hpS : p ∈ S <;> simp [hpS]
  · simp only [mem_filter, mem_piAntidiag] at hα
    refine mem_powersetCard.2 ⟨filter_subset _ _, ?_⟩
    have h : ∑ p ∈ P, α p = ∑ p ∈ P with α p = 2, 2 := by
      rw [sum_filter]
      exact sum_congr rfl fun p hp ↦ by rcases hα.2 p hp with h | h <;> simp [h]
    rw [hα.1.1, sum_const, smul_eq_mul] at h
    omega
  · have hSP := (mem_powersetCard.1 hS).1
    ext p
    by_cases hpS : p ∈ S
    · simp [hpS, hSP hpS]
    · simp [hpS]
  · simp only [mem_filter, mem_piAntidiag] at hα
    funext p
    by_cases hp : p ∈ P
    · rcases hα.2 p hp with h | h <;> simp [hp, h]
    · have : α p = 0 := by_contra fun h ↦ hp (hα.1.2 p h)
      simp [hp, this]
  · obtain ⟨hSP, hcard⟩ := mem_powersetCard.1 hS
    exact (multinomial_mul_prod_ite_mem_eq hSP hcard).symm

/-- **The fixed prime support bound.** Over a finite set `S` of `s` elements, the part of the
unit-weight model moment of order `k` from the multiplicity vectors with every entry at least `2`
is at most `k! (k - s - 1).choose (s - 1) ∏ p ∈ S, v_p / 2 ^ s`, where `v_p = (1 / p) (1 - 1 / p)`
and `ν_p(e) = (1 / p) (1 - 1 / p) ^ e + (1 - 1 / p) (-1 / p) ^ e`: there are at most
`(k - s - 1).choose (s - 1)` such vectors, each multinomial coefficient is at most `k! / 2 ^ s`,
and `0 ≤ ν_p(e) ≤ v_p` for `e ≠ 0`. -/
theorem sum_filter_piAntidiag_two_le_multinomial_mul_prod_le (S : Finset ℕ) (k : ℕ) :
    ∑ α ∈ S.piAntidiag k with ∀ p ∈ S, 2 ≤ α p,
        (Nat.multinomial S α : ℝ) * ∏ p ∈ S,
          ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) ≤
      k.factorial * (k - #S - 1).choose (#S - 1) *
        (∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) / 2 ^ #S := by
  have hv : 0 ≤ ∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) :=
    prod_nonneg fun p _ ↦ mul_nonneg (by positivity) (sub_nonneg.2 (Nat.cast_inv_le_one p))
  have hterm (α : ℕ → ℕ) (hα : α ∈ {α ∈ S.piAntidiag k | ∀ p ∈ S, 2 ≤ α p}) :
      (Nat.multinomial S α : ℝ) * ∏ p ∈ S,
          ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) ≤
        k.factorial / 2 ^ #S * ∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) := by
    obtain ⟨⟨hsum, -⟩, h2⟩ := (mem_filter.1 hα).imp_left mem_piAntidiag.1
    -- Every multiplicity factorial is at least `2! = 2`.
    have hfac : 2 ^ #S ≤ ∏ p ∈ S, (α p).factorial := by
      rw [← prod_const]
      exact prod_le_prod fun p hp ↦ Nat.factorial_two ▸ Nat.factorial_le (h2 p hp)
    have hm : (Nat.multinomial S α : ℝ) ≤ k.factorial / 2 ^ #S := by
      rw [le_div_iff₀ (by positivity)]
      have h : Nat.multinomial S α * 2 ^ #S ≤ k.factorial :=
        calc Nat.multinomial S α * 2 ^ #S ≤ Nat.multinomial S α * ∏ p ∈ S, (α p).factorial :=
              Nat.mul_le_mul_left _ hfac
          _ = k.factorial := by rw [mul_comm, Nat.multinomial_spec, hsum]
      exact_mod_cast h
    refine mul_le_mul hm (prod_le_prod₀ (fun p _ ↦
      inv_mul_one_sub_inv_pow_add_one_sub_inv_mul_neg_inv_pow_nonneg p (α p)) fun p hp ↦
      inv_mul_one_sub_inv_pow_add_one_sub_inv_mul_neg_inv_pow_le p (by have := h2 p hp; omega))
      (prod_nonneg fun p _ ↦ inv_mul_one_sub_inv_pow_add_one_sub_inv_mul_neg_inv_pow_nonneg p (α p))
      (by positivity)
  calc _ ≤ ∑ α ∈ S.piAntidiag k with ∀ p ∈ S, 2 ≤ α p,
          (k.factorial / 2 ^ #S * ∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) := sum_le_sum hterm
    _ = #{α ∈ S.piAntidiag k | ∀ p ∈ S, 2 ≤ α p} *
          (k.factorial / 2 ^ #S * ∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (k - #S - 1).choose (#S - 1) *
          (k.factorial / 2 ^ #S * ∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_piAntidiag_two_le_le_choose S k)
        (by positivity)
    _ = _ := by ring

/-- The multiplicity vectors `α` over `P` of total `k`, without an entry `1` and with support a
given `s`-subset `S` of `P`, contribute at most the fixed support bound over `S`. -/
private theorem sum_multinomial_mul_prod_le_of_support_eq {P S : Finset ℕ} {s k : ℕ}
    (hS : S ∈ P.powersetCard s) (F : Finset (ℕ → ℕ))
    (hF : ∀ α ∈ F, α ∈ P.piAntidiag k ∧ (∀ p ∈ P, α p ≠ 1) ∧ {p ∈ P | α p ≠ 0} = S) :
    ∑ α ∈ F, (Nat.multinomial P α : ℝ) * ∏ p ∈ P,
          ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) ≤
      k.factorial * (k - s - 1).choose (s - 1) *
        (∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) / 2 ^ s := by
  obtain ⟨hSP, rfl⟩ := mem_powersetCard.1 hS
  have hmem (α : ℕ → ℕ) (hα : α ∈ F) (p : ℕ) : p ∈ S ↔ p ∈ P ∧ α p ≠ 0 := by
    rw [← (hF α hα).2.2, mem_filter]
  have hzero (α : ℕ → ℕ) (hα : α ∈ F) (p : ℕ) (hp : p ∈ P) (hpS : p ∉ S) : α p = 0 :=
    not_not.1 fun h ↦ hpS ((hmem α hα p).2 ⟨hp, h⟩)
  -- On these vectors, the model term over `P` is the one over `S`, and the vectors lie in the
  -- fixed support sum over `S`.
  rw [sum_congr rfl fun α hα ↦ multinomial_mul_prod_eq_of_subset hSP (hzero α hα)]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun α hα ↦ ?_) fun α _ _ ↦ ?_)
    (sum_filter_piAntidiag_two_le_multinomial_mul_prod_le S k)
  · obtain ⟨hαk, h1, -⟩ := hF α hα
    obtain ⟨hsum, hsupp⟩ := mem_piAntidiag.1 hαk
    refine mem_filter.2 ⟨mem_piAntidiag.2 ⟨?_, fun p hp ↦ (hmem α hα p).2 ⟨hsupp p hp, hp⟩⟩,
      fun p hp ↦ ?_⟩
    · rw [← hsum]
      exact sum_subset hSP (hzero α hα)
    · obtain ⟨hpP, hp0⟩ := (hmem α hα p).1 hp
      have := h1 p hpP
      omega
  · exact mul_nonneg (Nat.cast_nonneg _) <| prod_nonneg fun p _ ↦
      inv_mul_one_sub_inv_pow_add_one_sub_inv_mul_neg_inv_pow_nonneg p (α p)

/-- For a nonzero term of the unit-weight model moment of positive order `k`, the
multiplicities are unpaired (some entry is neither `0` nor `2`) exactly when the support
has at most `(k - 1) / 2` elements. -/
theorem unpaired_iff_card_filter_ne_zero_le_of_multinomial_mul_prod_ne_zero
    {P : Finset ℕ} {k : ℕ} (hk : k ≠ 0) {α : ℕ → ℕ} (hα : α ∈ P.piAntidiag k)
    (hne : (Nat.multinomial P α : ℝ) * ∏ p ∈ P,
      ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) ≠ 0) :
    (¬ ∀ p ∈ P, α p = 0 ∨ α p = 2) ↔ #{p ∈ P | α p ≠ 0} ≤ (k - 1) / 2 := by
  let S := {p ∈ P | α p ≠ 0}
  have htwo (p : ℕ) (hp : p ∈ S) : 2 ≤ α p := by
    obtain ⟨hpP, hp0⟩ := mem_filter.1 hp
    have h1 : α p ≠ 1 := by
      intro h
      exact hne (mul_eq_zero_of_right _ (prod_eq_zero hpP (by rw [h]; ring)))
    omega
  have hsum : ∑ p ∈ S, α p = k := (sum_filter_ne_zero P).trans (mem_piAntidiag.1 hα).1
  have hle := sum_le_sum htwo
  have heq := sum_eq_sum_iff_of_le htwo
  rw [hsum, sum_const, smul_eq_mul] at hle heq
  have hpair : (∀ p ∈ P, α p = 0 ∨ α p = 2) ↔ #S * 2 = k := by
    rw [heq]
    simp only [S, mem_filter]
    grind
  rw [hpair]
  dsimp only [S] at hle ⊢
  omega

/-- **The smaller prime support bound.** For `k ≠ 0`, the part of the unit-weight model moment of
order `k` from the multiplicity vectors `α` supported on at most `(k - 1) / 2` primes of `P` is at
most `R_k = k! ∑_{s = 1}^{(k - 1) / 2} (k - s - 1).choose (s - 1) V ^ s / (2 ^ s s!)`, where
`V = ∑ p ∈ P, v_p` is the model variance, `v_p = (1 / p) (1 - 1 / p)` and
`ν_p(e) = (1 / p) (1 - 1 / p) ^ e + (1 - 1 / p) (-1 / p) ^ e`. For odd `k` this bounds the whole
model moment, since the support of a vector without an entry `1` has at most `k / 2` elements. The
part is nonnegative by `TauCeti.Probability.sum_multinomial_mul_prod_nonneg`. -/
theorem sum_filter_piAntidiag_card_filter_ne_zero_le_multinomial_mul_prod_le (P : Finset ℕ)
    {k : ℕ} (hk : k ≠ 0) :
    ∑ α ∈ P.piAntidiag k with #{p ∈ P | α p ≠ 0} ≤ (k - 1) / 2,
        (Nat.multinomial P α : ℝ) * ∏ p ∈ P,
          ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) ≤
      k.factorial * ∑ s ∈ Icc 1 ((k - 1) / 2), ((k - s - 1).choose (s - 1) : ℝ) *
        (∑ p ∈ P, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) ^ s / (2 ^ s * s.factorial) := by
  classical
  -- A multiplicity `1` contributes the factor `ν_p(1) = 0`.
  rw [← sum_filter_of_ne (p := fun α ↦ ∀ p ∈ P, α p ≠ 1) fun α _ hα p hp h1 ↦
    hα (mul_eq_zero_of_right _ (prod_eq_zero hp (by rw [h1]; ring)))]
  -- Group the remaining vectors by the size `s` of their support, which is positive since their
  -- total `k` is; then group them by their support.
  have hcard (α : ℕ → ℕ) (hα : α ∈ {α ∈ {α ∈ P.piAntidiag k | #{p ∈ P | α p ≠ 0} ≤ (k - 1) / 2} |
      ∀ p ∈ P, α p ≠ 1}) : #{p ∈ P | α p ≠ 0} ∈ Icc 1 ((k - 1) / 2) := by
    simp only [mem_filter, mem_piAntidiag] at hα
    obtain ⟨p, hp, hp0⟩ := exists_ne_zero_of_sum_ne_zero (hα.1.1.1.trans_ne hk)
    exact mem_Icc.2 ⟨card_pos.2 ⟨p, mem_filter.2 ⟨hp, hp0⟩⟩, hα.1.2⟩
  rw [← sum_fiberwise_of_maps_to hcard, mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  have hsupp (α : ℕ → ℕ) (hα : α ∈ {α ∈ {α ∈ {α ∈ P.piAntidiag k |
      #{p ∈ P | α p ≠ 0} ≤ (k - 1) / 2} | ∀ p ∈ P, α p ≠ 1} | #{p ∈ P | α p ≠ 0} = s}) :
      {p ∈ P | α p ≠ 0} ∈ P.powersetCard s :=
    mem_powersetCard.2 ⟨filter_subset _ _, (mem_filter.1 hα).2⟩
  rw [← sum_fiberwise_of_maps_to hsupp]
  have hv (p : ℕ) : 0 ≤ (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (Nat.cast_inv_le_one p))
  -- The elementary symmetric sum of the variances is at most `V ^ s / s!`.
  have hH : ∑ S ∈ P.powersetCard s, ∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ≤
      (∑ p ∈ P, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) ^ s / s.factorial := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact factorial_mul_sum_powersetCard_prod_le_sum_pow P (fun p _ ↦ hv p) s
  calc _ ≤ ∑ S ∈ P.powersetCard s, k.factorial * (k - s - 1).choose (s - 1) *
          (∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) / 2 ^ s :=
        sum_le_sum fun S hS ↦ sum_multinomial_mul_prod_le_of_support_eq hS _ fun α hα ↦ by
          simp only [mem_filter] at hα
          exact ⟨hα.1.1.1.1, hα.1.1.2, hα.2⟩
    _ = k.factorial * (k - s - 1).choose (s - 1) / 2 ^ s *
          ∑ S ∈ P.powersetCard s, ∏ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ k.factorial * (k - s - 1).choose (s - 1) / 2 ^ s *
          ((∑ p ∈ P, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) ^ s / s.factorial) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by ring

end Probability

end TauCeti
