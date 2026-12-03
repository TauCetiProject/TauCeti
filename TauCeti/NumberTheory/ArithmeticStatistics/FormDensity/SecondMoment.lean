/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.FormDensity.FirstMoment
public import TauCeti.NumberTheory.ArithmeticStatistics.FormDensity.TwoPoint

import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.Data.ZMod.Ideal
import TauCeti.Data.ZMod.LocalRing
import TauCeti.LinearAlgebra.Unimodular.MinorsIdeal

/-!
# The second moment and the variance of local densities modulo `pʳ`

Let `p` be a prime and `σ(a; pʳ)` the local density modulo `pʳ` of the form `f_a` of degree
`d ≥ 1` in `n + 1 ≥ 3` variables with primitive coefficient vector `a`. This file shows that `σ`
concentrates about one, uniformly in `r`:

`(1 / #R_N) ∑_{a ∈ R_N} (σ(a; pʳ) - 1)² ≤ 4 p^{1-n}`,

where `R_N` is the set of primitive coefficient vectors modulo `pʳ` and `N = binom(n + d, d)` is
the number of monomials.

The second moment `∑_a σ(a; pʳ)²` is at most `#Rᴺ / #R^(2n+1)` times the sum over pairs of
primitive points `b₁, b₂` of `#J(b₁, b₂)⁻¹`, where `J(b₁, b₂)` is the ideal of `2 × 2` minors of
`(b₁, b₂)` (`FormDensity.sum_localDensity_sq_le`). Modulo `pʳ` this ideal is `(pᵛ)` for some
`v ≤ r` (`ZMod.exists_dvd_and_eq_span`), so `pʳ / #J = pᵛ ≤ 1 + ∑_{1 ≤ j ≤ r, J ≤ (pʲ)} pʲ`.
For a primitive `b₁` the points `b₂` with `J(b₁, b₂) ≤ (pʲ)` are those congruent modulo `pʲ` to a
multiple of `b₁`, and there are `pʲ · p^((r - j)(n + 1))` of them
(`Module.IsUnimodular.natCard_minorsIdeal_span_pair_le`). Summing the resulting geometric series
in `p^{1-n} ≤ 1/2` bounds the second moment by `p^{rN} ((1 - p^{-(n+1)})² + 2 p^{1-n})`. Together
with the exact first moment `FormDensity.sum_localDensity_div_card_primitiveVectors_zmod_prime_pow`
this gives the variance bound.

## Main results

* `FormDensity.sum_inv_natCard_minorsIdeal_span_pair_le`: for `n ≥ 2`, the sum over pairs of
  primitive points of `#J(b₁, b₂)⁻¹` is at most
  `p^{r(2n+1)} ((1 - p^{-(n+1)})² + 2 p^{1-n})`; as `#J(b₁, b₂)⁻¹ = gcd(G(b₁, b₂), pʳ) / pʳ` for
  integral lifts with minors `G(b₁, b₂)`, this is the sum of the capped greatest common divisors
  of the minors.
* `FormDensity.sum_localDensity_sq_le_zmod_prime_pow`: the second moment
  `∑_a σ(a; pʳ)² ≤ p^{rN} ((1 - p^{-(n+1)})² + 2 p^{1-n})`.
* `FormDensity.sum_localDensity_sub_one_sq_div_card_primitiveVectors_le`: the variance bound
  `(1 / #R_N) ∑_a (σ(a; pʳ) - 1)² ≤ 4 p^{1-n}`.

## References

* T. Browning, P. Le Boudec, W. Sawin, *The Hasse principle for random Fano hypersurfaces*,
  arXiv:2006.02356v1, Lemma 5.5 and its proof, (5.12)–(5.15).
-/

public section

open Finset

namespace TauCeti.FormDensity

variable {n d : ℕ} {p r : ℕ} [Fact p.Prime]

/-- The bound `(1 - p^{-(n+1)})² + 2 p^{1-n}` is at least one, so that it also bounds the
moments modulo `p⁰ = 1`, where every local density is one. -/
private theorem one_le_one_sub_inv_pow_sq_add :
    1 ≤ (1 - ((p : ℝ) ^ (n + 1))⁻¹) ^ 2 + 2 / (p : ℝ) ^ (n - 1) := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le
  have hx₀ : 0 ≤ ((p : ℝ) ^ (n + 1))⁻¹ := by positivity
  have hxw : ((p : ℝ) ^ (n + 1))⁻¹ ≤ ((p : ℝ) ^ (n - 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hp (by omega))
  rw [div_eq_mul_inv]
  nlinarith

open scoped Classical in
/-- For an ideal `J = (pᵛ)` of `ZMod (p ^ r)`, the ratio `pʳ / #J = pᵛ` is at most
`1 + ∑_{1 ≤ j ≤ r, J ≤ (pʲ)} pʲ`. -/
private theorem pow_mul_inv_natCard_le (J : Ideal (ZMod (p ^ r))) :
    (p : ℝ) ^ r * (Nat.card J : ℝ)⁻¹ ≤
      1 + ∑ j ∈ Ico 1 (r + 1),
        if J ≤ Ideal.span {(p : ZMod (p ^ r)) ^ j} then (p : ℝ) ^ j else 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨m, hm, rfl⟩ := ZMod.exists_dvd_and_eq_span J
  obtain ⟨v, hv, rfl⟩ := (Nat.dvd_prime_pow hp).mp hm
  rw [Nat.cast_pow]
  have hcard : Nat.card (Ideal.span {(p : ZMod (p ^ r)) ^ v}) = p ^ (r - v) := by
    rw [← Nat.cast_pow, ZMod.natCard_span_natCast hm (pow_ne_zero r hp.ne_zero),
      Nat.pow_div hv hp.pos]
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlhs : (p : ℝ) ^ r * ((p ^ (r - v) : ℕ) : ℝ)⁻¹ = (p : ℝ) ^ v := by
    rw [Nat.cast_pow, ← Nat.sub_add_cancel hv, pow_add, Nat.add_sub_cancel]
    field_simp
  have hnonneg : ∀ j ∈ Ico 1 (r + 1), (0 : ℝ) ≤
      if Ideal.span {(p : ZMod (p ^ r)) ^ v} ≤ Ideal.span {(p : ZMod (p ^ r)) ^ j}
        then (p : ℝ) ^ j else 0 := fun j _ ↦ by
    split_ifs <;> positivity
  rw [hcard, hlhs]
  rcases Nat.eq_zero_or_pos v with rfl | hv₀
  · simpa using sum_nonneg hnonneg
  · -- The term `j = v` of the sum is `pᵛ`.
    have h := single_le_sum hnonneg (mem_Ico.mpr ⟨hv₀, Nat.lt_succ_of_le hv⟩)
    simp only [le_refl, ↓reduceIte] at h
    linarith

open scoped Classical in
/-- For a primitive `b₁` modulo `pʳ` and `j ≤ r`, at most `pʲ · p^((r - j)(n + 1))` primitive
points `b₂` have `J(b₁, b₂) ≤ (pʲ)`: these are congruent modulo `pʲ` to a multiple of `b₁`. -/
private theorem card_filter_minorsIdeal_le_span_pow_le {b₁ : Fin (n + 1) → ZMod (p ^ r)}
    (hb₁ : Module.IsUnimodular (ZMod (p ^ r)) b₁) {j : ℕ} (hj : j ≤ r) :
    (#{b₂ ∈ primitiveVectors (Fin (n + 1)) (ZMod (p ^ r)) |
        (Submodule.span (ZMod (p ^ r)) {b₁, b₂}).minorsIdeal 2 ≤
          Ideal.span {(p : ZMod (p ^ r)) ^ j}} : ℝ) ≤
      (p : ℝ) ^ j * (p : ℝ) ^ ((r - j) * (n + 1)) := by
  have hp := (Fact.out : p.Prime)
  have hdvd : p ^ j ∣ p ^ r := pow_dvd_pow p hj
  have hI : Ideal.span {(p : ZMod (p ^ r)) ^ j} = Ideal.span {((p ^ j : ℕ) : ZMod (p ^ r))} := by
    rw [Nat.cast_pow]
  have hquot : Nat.card (ZMod (p ^ r) ⧸ Ideal.span {(p : ZMod (p ^ r)) ^ j}) = p ^ j := by
    rw [hI, ZMod.natCard_quotient_span_natCast hdvd]
  have hspan : Nat.card (Ideal.span {(p : ZMod (p ^ r)) ^ j}) = p ^ (r - j) := by
    rw [hI, ZMod.natCard_span_natCast hdvd (pow_ne_zero r hp.ne_zero), Nat.pow_div hj hp.pos]
  have h := hb₁.natCard_minorsIdeal_span_pair_le (Ideal.span {(p : ZMod (p ^ r)) ^ j})
  rw [hquot, hspan, Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin, ← pow_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hle := card_le_card (filter_subset_filter (fun b₂ ↦
    (Submodule.span (ZMod (p ^ r)) {b₁, b₂}).minorsIdeal 2 ≤ Ideal.span {(p : ZMod (p ^ r)) ^ j})
    (subset_univ (primitiveVectors (Fin (n + 1)) (ZMod (p ^ r)))))
  rw [h] at hle
  exact_mod_cast hle

/-- For `j ≤ r` and `n ≥ 2`, `pʲ · pʲ · p^((r - j)(n + 1)) = p^(r(n + 1)) · (p^(n - 1))⁻ʲ`. -/
private theorem pow_mul_pow_mul_pow_eq (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ r) :
    (p : ℝ) ^ j * ((p : ℝ) ^ j * (p : ℝ) ^ ((r - j) * (n + 1))) =
      (p : ℝ) ^ (r * (n + 1)) * (((p : ℝ) ^ (n - 1))⁻¹) ^ j := by
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hexp : j + (j + (r - j) * (n + 1)) + (n - 1) * j = r * (n + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, show 2 + m - 1 = m + 1 by omega]
    ring
  rw [inv_pow, ← pow_mul, ← hexp, pow_add _ (j + _), ← pow_add, ← pow_add]
  field_simp

/-- For a primitive `b₁` modulo `pʳ` and `n ≥ 2`, the sum over the primitive points `b₂` of
`#J(b₁, b₂)⁻¹` is at most `p^{-r} (#R_{n+1} + 2 p^{r(n+1)} p^{1-n})`, where `R_{n+1}` is the set of
primitive points. -/
private theorem sum_inv_natCard_minorsIdeal_span_pair_le_of_isUnimodular (hn : 2 ≤ n)
    {b₁ : Fin (n + 1) → ZMod (p ^ r)} (hb₁ : Module.IsUnimodular (ZMod (p ^ r)) b₁) :
    ∑ b₂ ∈ primitiveVectors (Fin (n + 1)) (ZMod (p ^ r)),
        (Nat.card ((Submodule.span (ZMod (p ^ r)) {b₁, b₂}).minorsIdeal 2) : ℝ)⁻¹ ≤
      ((p : ℝ) ^ r)⁻¹ * (#(primitiveVectors (Fin (n + 1)) (ZMod (p ^ r))) +
        (p : ℝ) ^ (r * (n + 1)) * (2 * ((p : ℝ) ^ (n - 1))⁻¹)) := by
  classical
  have hp := (Fact.out : p.Prime)
  set R := primitiveVectors (Fin (n + 1)) (ZMod (p ^ r))
  set w : ℝ := ((p : ℝ) ^ (n - 1))⁻¹
  -- `w = p^{1-n} ≤ 1/2`, so the geometric series `∑_{j ≥ 1} wʲ` is at most `2 w`.
  have hw₀ : 0 ≤ w := by positivity
  have hw : w ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (le_trans (by exact_mod_cast hp.two_le)
      (le_self_pow₀ (by exact_mod_cast hp.one_le) (by omega)))
  have hgeom : ∑ j ∈ Ico 1 (r + 1), w ^ j ≤ 2 * w := by
    refine (geom_sum_Ico_le_of_lt_one hw₀ (by linarith)).trans ?_
    rw [pow_one, div_le_iff₀ (by linarith)]
    nlinarith
  calc ∑ b₂ ∈ R, (Nat.card ((Submodule.span (ZMod (p ^ r)) {b₁, b₂}).minorsIdeal 2) : ℝ)⁻¹
      = ((p : ℝ) ^ r)⁻¹ * ∑ b₂ ∈ R, (p : ℝ) ^ r *
          (Nat.card ((Submodule.span (ZMod (p ^ r)) {b₁, b₂}).minorsIdeal 2) : ℝ)⁻¹ := by
        rw [← mul_sum, inv_mul_cancel_left₀ (pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero))]
    _ ≤ ((p : ℝ) ^ r)⁻¹ * ∑ b₂ ∈ R, (1 + ∑ j ∈ Ico 1 (r + 1),
          if (Submodule.span (ZMod (p ^ r)) {b₁, b₂}).minorsIdeal 2 ≤
            Ideal.span {(p : ZMod (p ^ r)) ^ j} then (p : ℝ) ^ j else 0) := by
        gcongr with b₂
        exact pow_mul_inv_natCard_le _
    _ = ((p : ℝ) ^ r)⁻¹ * (#R + ∑ j ∈ Ico 1 (r + 1),
          (p : ℝ) ^ j * #{b₂ ∈ R | (Submodule.span (ZMod (p ^ r)) {b₁, b₂}).minorsIdeal 2 ≤
            Ideal.span {(p : ZMod (p ^ r)) ^ j}}) := by
        rw [sum_add_distrib, sum_const, nsmul_one, sum_comm]
        congr 2
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ((p : ℝ) ^ r)⁻¹ * (#R + ∑ j ∈ Ico 1 (r + 1),
          (p : ℝ) ^ j * ((p : ℝ) ^ j * (p : ℝ) ^ ((r - j) * (n + 1)))) := by
        gcongr with j hj
        exact card_filter_minorsIdeal_le_span_pow_le hb₁ (by grind)
    _ = ((p : ℝ) ^ r)⁻¹ * (#R + (p : ℝ) ^ (r * (n + 1)) * ∑ j ∈ Ico 1 (r + 1), w ^ j) := by
        rw [mul_sum]
        congr 2
        exact sum_congr rfl fun j hj ↦ pow_mul_pow_mul_pow_eq hn (by grind)
    _ ≤ ((p : ℝ) ^ r)⁻¹ * (#R + (p : ℝ) ^ (r * (n + 1)) * (2 * w)) := by gcongr

/-- **The sum of the minors over pairs of primitive points.** For a prime `p`, `r ≥ 0` and
`n ≥ 2`, the sum over pairs `b₁, b₂` of primitive points modulo `pʳ` in `n + 1` coordinates of
`#J(b₁, b₂)⁻¹`, where `J(b₁, b₂)` is the ideal of `2 × 2` minors of `(b₁, b₂)`, is at most
`p^{r(2n+1)} ((1 - p^{-(n+1)})² + 2 p^{1-n})`. For integral lifts with minors `G(b₁, b₂)` one has
`pʳ #J(b₁, b₂)⁻¹ = gcd(G(b₁, b₂), pʳ)`, so the sum of these capped greatest common divisors is
`p^{2r(n+1)} (1 + O(p^{1-n}))`, uniformly in `r`. -/
theorem sum_inv_natCard_minorsIdeal_span_pair_le (p r : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    ∑ b₁ ∈ primitiveVectors (Fin (n + 1)) (ZMod (p ^ r)),
      ∑ b₂ ∈ primitiveVectors (Fin (n + 1)) (ZMod (p ^ r)),
        (Nat.card ((Submodule.span (ZMod (p ^ r)) {b₁, b₂}).minorsIdeal 2) : ℝ)⁻¹ ≤
      (p : ℝ) ^ (r * (2 * n + 1)) *
        ((1 - ((p : ℝ) ^ (n + 1))⁻¹) ^ 2 + 2 / (p : ℝ) ^ (n - 1)) := by
  have hp := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- Modulo `p⁰ = 1` there is one primitive point and every ideal has one element.
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    have hJ (J : Ideal (ZMod (p ^ 0))) : Nat.card J = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩
    simp only [hJ, Nat.cast_one, inv_one, sum_const, card_primitiveVectors_of_subsingleton]
    simpa using one_le_one_sub_inv_pow_sq_add (p := p) (n := n)
  have : NeZero r := ⟨hr.ne'⟩
  set R := primitiveVectors (Fin (n + 1)) (ZMod (p ^ r))
  set P : ℝ := (p : ℝ) ^ (r * (n + 1))
  set x : ℝ := ((p : ℝ) ^ (n + 1))⁻¹
  set w : ℝ := ((p : ℝ) ^ (n - 1))⁻¹
  have hR : (#R : ℝ) = P * (1 - x) := by
    rw [cast_card_primitiveVectors, Nat.card_zmod, ZMod.card_residueField_prime_pow,
      Fintype.card_fin, Nat.cast_pow, ← pow_mul]
  have hx₀ : 0 ≤ x := by positivity
  have hw₀ : 0 ≤ w := by positivity
  -- Sum the bound for each `b₁`, insert `#R = P (1 - x)` and use `P² p^{-r} = p^{r(2n+1)}`.
  have hPP : P * P * ((p : ℝ) ^ r)⁻¹ = (p : ℝ) ^ (r * (2 * n + 1)) := by
    have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [← pow_add, show r * (n + 1) + r * (n + 1) = r * (2 * n + 1) + r by ring, pow_add]
    field_simp
  calc _ ≤ ∑ _b₁ ∈ R, ((p : ℝ) ^ r)⁻¹ * (#R + P * (2 * w)) := sum_le_sum fun b₁ hb₁ ↦
        sum_inv_natCard_minorsIdeal_span_pair_le_of_isUnimodular hn (mem_primitiveVectors.mp hb₁)
    _ = P * P * ((p : ℝ) ^ r)⁻¹ * ((1 - x) ^ 2 + 2 * w * (1 - x)) := by
        rw [sum_const, nsmul_eq_mul, hR]
        ring
    _ ≤ (p : ℝ) ^ (r * (2 * n + 1)) * ((1 - x) ^ 2 + 2 * w) := by
        rw [hPP]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by rw [div_eq_mul_inv, mul_comm 2]

/-- **The second moment of local densities modulo `pʳ`.** For a prime `p`, `d ≠ 0` and `n ≥ 2`,
the sum over the primitive coefficient vectors `a` modulo `pʳ` of the forms of degree `d` in
`n + 1` variables of the squared local density `σ(a; pʳ) ^ 2` is at most
`p^{rN} ((1 - p^{-(n+1)})² + 2 p^{1-n})`, where `N = binom(n + d, d)` is the number of monomials.
As there are `p^{rN} (1 - p^{-N})` such vectors, the mean of `σ²` is `1 + O(p^{1-n})`, uniformly
in `r`. -/
theorem sum_localDensity_sq_le_zmod_prime_pow (p r : ℕ) [Fact p.Prime] (hd : d ≠ 0)
    (hn : 2 ≤ n) :
    ∑ a ∈ primitiveVectors (Monomials (Fin (n + 1)) d) (ZMod (p ^ r)), localDensity a ^ 2 ≤
      (p : ℝ) ^ (r * (n + d).choose d) *
        ((1 - ((p : ℝ) ^ (n + 1))⁻¹) ^ 2 + 2 / (p : ℝ) ^ (n - 1)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- Modulo `p⁰ = 1` the only primitive coefficient vector has local density one.
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    simp only [localDensity_of_subsingleton, one_pow, sum_const,
      card_primitiveVectors_of_subsingleton]
    simpa using one_le_one_sub_inv_pow_sq_add (p := p) (n := n)
  have : NeZero r := ⟨hr.ne'⟩
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (sum_localDensity_sq_le (R := ZMod (p ^ r)) hd).trans ?_
  rw [Nat.card_zmod]
  calc _ ≤ ((p ^ r : ℕ) : ℝ) ^ #(Monomials (Fin (n + 1)) d) / ((p ^ r : ℕ) : ℝ) ^ (2 * n + 1) *
        ((p : ℝ) ^ (r * (2 * n + 1)) *
          ((1 - ((p : ℝ) ^ (n + 1))⁻¹) ^ 2 + 2 / (p : ℝ) ^ (n - 1))) := by
        gcongr
        exact sum_inv_natCard_minorsIdeal_span_pair_le p r hn
    _ = _ := by
        rw [card_monomials_fin, Nat.cast_pow, ← pow_mul, ← pow_mul]
        field_simp

/-- The elementary inequality behind the variance bound: for `0 ≤ t ≤ 1/2`, `n ≥ 2` and
`N ≥ n + 1`, with `x = t^(n+1)`, `y = t^(N-1)`, `z = t^N` and `w = t^(n-1)`,
`(1 - x)² + 2w - 2(1 - x)(1 - y) + (1 - z) ≤ 4w(1 - z)`. -/
private theorem one_sub_pow_sq_add_sub_le {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 2) {N : ℕ}
    (hn : 2 ≤ n) (hN : n + 1 ≤ N) :
    (1 - t ^ (n + 1)) ^ 2 + t ^ (n - 1) * 2 - 2 * ((1 - t ^ (n + 1)) * (1 - t ^ (N - 1))) +
        (1 - t ^ N) ≤ 4 * t ^ (n - 1) * (1 - t ^ N) := by
  have ht₁ : t ≤ 1 := ht.trans (by norm_num)
  -- `x ≤ 1/8`, `z ≤ 1/8`, `x ≤ w/4` and `y ≤ w/2`.
  have hcube {k : ℕ} (hk : 3 ≤ k) : t ^ k ≤ 1 / 8 := (pow_le_pow_of_le_one ht₀ ht₁ hk).trans
    ((pow_le_pow_left₀ ht₀ ht 3).trans (by norm_num))
  have hw₀ : 0 ≤ t ^ (n - 1) := by positivity
  have hy₀ : 0 ≤ t ^ (N - 1) := by positivity
  have hz₀ : 0 ≤ t ^ N := by positivity
  have hxw : t ^ (n + 1) ≤ t ^ (n - 1) / 4 := by
    rw [show n + 1 = n - 1 + 2 by omega, pow_add]
    nlinarith [pow_le_pow_left₀ ht₀ ht 2]
  have hyw : t ^ (N - 1) ≤ t ^ (n - 1) / 2 := by
    have hy : t ^ (N - 1) ≤ t ^ (n - 1) * t := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one ht₀ ht₁ (by omega)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (hcube (show 3 ≤ n + 1 by omega)) (pow_nonneg ht₀ (n + 1)),
    mul_le_mul_of_nonneg_left (hcube (show 3 ≤ N by omega)) hw₀,
    mul_nonneg (pow_nonneg ht₀ (n + 1)) hy₀]

/-- **Local densities concentrate about one.** For a prime `p`, `d ≠ 0` and `n ≥ 2`, the mean of
`(σ(a; pʳ) - 1) ^ 2` over the primitive coefficient vectors `a` modulo `pʳ` of the forms of degree
`d` in `n + 1` variables is at most `4 p^{1-n}`, uniformly in `r`. -/
theorem sum_localDensity_sub_one_sq_div_card_primitiveVectors_le (p r : ℕ) [Fact p.Prime]
    (hd : d ≠ 0) (hn : 2 ≤ n) :
    (∑ a ∈ primitiveVectors (Monomials (Fin (n + 1)) d) (ZMod (p ^ r)), (localDensity a - 1) ^ 2) /
        #(primitiveVectors (Monomials (Fin (n + 1)) d) (ZMod (p ^ r))) ≤
      4 / (p : ℝ) ^ (n - 1) := by
  have hp := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- Modulo `p⁰ = 1` every local density is one.
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    simp only [localDensity_of_subsingleton, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero, zero_div]
    positivity
  have : NeZero r := ⟨hr.ne'⟩
  -- The first and second moments and the number of primitive coefficient vectors, with the
  -- powers of `p⁻¹` written as powers of `t = p⁻¹`.
  have h₁ := sum_localDensity_div_card_primitiveVectors_zmod_prime_pow (n := n) (d := d) p r
    hr.ne'
  have h₂ := sum_localDensity_sq_le_zmod_prime_pow (n := n) (d := d) p r hd hn
  have hA := cast_card_primitiveVectors (R := ZMod (p ^ r)) (Monomials (Fin (n + 1)) d)
  rw [Nat.card_zmod, ZMod.card_residueField_prime_pow, Fintype.card_coe, card_monomials_fin,
    Nat.cast_pow, ← pow_mul] at hA
  rw [div_eq_mul_inv 2, mul_comm 2] at h₂
  rw [div_eq_mul_inv 4]
  simp only [← inv_pow] at h₁ h₂ hA ⊢
  set A := primitiveVectors (Monomials (Fin (n + 1)) d) (ZMod (p ^ r))
  set N := (n + d).choose d
  set t : ℝ := (p : ℝ)⁻¹
  set Q : ℝ := (p : ℝ) ^ (r * N)
  have hN : n + 1 ≤ N := by
    rw [show N = (n + d).choose n from (Nat.choose_symm_add).symm, ← Nat.choose_succ_self_right]
    exact Nat.choose_le_choose n (by omega)
  have ht₀ : 0 ≤ t := by positivity
  have ht : t ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (by exact_mod_cast hp.two_le)
  have hQ : 0 < Q := pow_pos (Nat.cast_pos.mpr hp.pos) _
  have htN : t ^ N < 1 :=
    (pow_le_of_le_one ht₀ (ht.trans (by norm_num)) (by omega)).trans_lt (by linarith)
  have hA₀ : (0 : ℝ) < #A := by
    rw [hA]
    exact mul_pos hQ (by linarith)
  have hsum : ∑ a ∈ A, localDensity a = Q * ((1 - t ^ (n + 1)) * (1 - t ^ (N - 1))) := by
    rw [div_eq_iff hA₀.ne', hA] at h₁
    rw [h₁]
    field_simp [show 1 - t ^ N ≠ 0 by linarith]
  have hexpand : ∑ a ∈ A, (localDensity a - 1) ^ 2 =
      ∑ a ∈ A, localDensity a ^ 2 - 2 * ∑ a ∈ A, localDensity a + #A := by
    simp only [sub_sq, one_pow, mul_one, sum_add_distrib, sum_sub_distrib, sum_const,
      nsmul_eq_mul, mul_sum]
  rw [div_le_iff₀ hA₀, hexpand, hsum, hA]
  nlinarith [mul_le_mul_of_nonneg_left (one_sub_pow_sq_add_sub_le ht₀ ht hn hN) hQ.le]

end TauCeti.FormDensity
