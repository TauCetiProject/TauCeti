/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import TauCeti.Analysis.Polynomial.L1Norm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Normed.Ring.Multiset

/-!
# Coefficient bounds in terms of root bounds

Mathlib's `Polynomial.coeff_le_of_roots_le` bounds every coefficient of a monic split polynomial
over a normed field by `B ^ (p.natDegree - i)` times a binomial coefficient, where `B` bounds all
its roots. This file adds coefficient bounds over a seminormed commutative integral domain that
keep a distinguished root `w` separate from a bound `B` on the remaining roots `p.roots.erase w`:

  `‖p.coeff 0‖ ≤ ‖w‖ * B ^ (p.natDegree - 1)`

and, assuming `‖1‖ = 1`, for every `k ≤ p.natDegree`,

  `‖p.coeff (p.natDegree - k)‖ ≤ C(n - 1, k - 1) * ‖w‖ * B ^ (k - 1) + C(n - 1, k) * B ^ k`.

It also bounds an explicit finite product `∏ₖ (X - zₖ)` over a seminormed commutative ring. When
`‖1‖ = 1` and `‖zₖ‖ ≤ Mₖ`, every coefficient (and the coefficient l¹-norm) is at most
`∏ₖ (1 + Mₖ)`, where the bounds `Mₖ` may differ from root to root. Without assuming `‖1‖ = 1`,
if the roots are moved to `wₖ` with `‖zₖ‖ ≤ M` and `‖wₖ - zₖ‖ ≤ δ`, the difference of products
has coefficient l¹-norm (and hence every coefficient) at most `h δ (1 + M + δ) ^ (h - 1)`, where
`h` is the number of factors; in particular it is less than `1 / 4` once
`4 h (2 + M) ^ (h - 1) δ < 1`. These are the estimates used to recover a polynomial with integer
coefficients, such as a Hilbert class polynomial, from sufficiently precise approximations to
its roots.

The recovery step itself is the last part of the file. An integer polynomial is determined by
intervals (in any preordered type with integer casts) around its coefficients that each contain a
single integer, and over any seminormed ring with `‖1‖ = 1` and `NormSMulClass ℤ R` (such as `ℝ`,
`ℂ`, or `ℤ`), two integer polynomials whose coefficients lie within a combined distance `< 1` of
those of a common polynomial are equal. Consequently, if an integer polynomial `Q` maps to
`∏ₖ (X - zₖ)` and the roots are known to precision `δ` as above, then `Q` is the only integer
polynomial whose coefficients lie within `3 / 4` of those of the approximate product.

## Main results

* `Polynomial.norm_coeff_zero_le_norm_mul_pow_of_roots_erase_le`: the constant coefficient of a
  monic split polynomial is at most `‖w‖ * B ^ (p.natDegree - 1)` at each root `w` when all
  remaining roots have norm at most `B`.
* `Polynomial.norm_coeff_le_of_roots_erase_le`: every coefficient `p.coeff (n - k)` (`k ≤ n`) of
  a monic split polynomial with a root `w` and all remaining roots of norm at most `B`.
* `Polynomial.l1Norm_mul_prod_X_sub_C_le`, `Polynomial.l1Norm_prod_X_sub_C_le`,
  `Polynomial.norm_coeff_prod_X_sub_C_le`: multiplying by `∏ₖ (X - zₖ)` with `‖zₖ‖ ≤ Mₖ` scales
  the l¹-norm by at most `∏ₖ (1 + Mₖ)`, bounding the l¹-norm and coefficients of the product.
* `Polynomial.l1Norm_prod_X_sub_C_sub_prod_X_sub_C_le`,
  `Polynomial.norm_coeff_prod_X_sub_C_sub_prod_X_sub_C_le`: perturbing every root by at most `δ`
  changes the l¹-norm and each coefficient by at most `h δ (1 + M + δ) ^ (h - 1)`.
* `Polynomial.l1Norm_prod_X_sub_C_sub_prod_X_sub_C_lt_one_div_four`,
  `Polynomial.norm_coeff_prod_X_sub_C_sub_prod_X_sub_C_lt_one_div_four`: the perturbation is
  below `1 / 4` once `4 h (2 + M) ^ (h - 1) δ < 1`.
* `Polynomial.eq_of_coeff_mem_Icc`: an integer polynomial is the one whose coefficients are the
  unique integers in intervals containing its coefficients.
* `Polynomial.eq_of_norm_coeff_sub_add_norm_coeff_sub_lt_one`: two integer polynomials whose
  coefficients are within a combined distance `< 1` of those of a common polynomial are equal.
* `Polynomial.eq_of_map_eq_prod_X_sub_C_of_norm_coeff_sub_le`: an integer polynomial
  `∏ₖ (X - zₖ)` is recovered from approximations `wₖ` to its roots at the precision above, as the
  only integer polynomial within `3 / 4` of `∏ₖ (X - wₖ)` coefficientwise.

## References

* A. V. Sutherland, *Computing Hilbert class polynomials with the Chinese Remainder Theorem*,
  Math. Comp. 80 (2011), Appendix 1, Lemma 8.
-/

public section

open Polynomial

namespace Polynomial

section Roots

variable {R : Type*} [SeminormedCommRing R] [IsDomain R] [DecidableEq R]

/-- **The constant coefficient against a distinguished root.** A monic polynomial `p` that splits
over a seminormed commutative integral domain, with a root `w` whose remaining roots all have norm
at most `B`, has constant coefficient of norm at most `‖w‖ * B ^ (p.natDegree - 1)`. -/
theorem norm_coeff_zero_le_norm_mul_pow_of_roots_erase_le {p : R[X]} {B : ℝ} (hp : p.Monic)
    (hs : Splits p) {w : R} (hw : p.IsRoot w) (hB : ∀ z ∈ p.roots.erase w, ‖z‖ ≤ B) :
    ‖p.coeff 0‖ ≤ ‖w‖ * B ^ (p.natDegree - 1) := by
  have hw' : w ∈ p.roots := (mem_roots hp.ne_zero).mpr hw
  have hcard : (p.roots.erase w).card = p.natDegree - 1 := by
    rw [Multiset.card_erase_of_mem hw', hs.natDegree_eq_card_roots, Nat.pred_eq_sub_one]
  have h0 : ‖p.coeff 0‖ = ‖w * (p.roots.erase w).prod‖ := by
    rw [hs.coeff_zero_eq_prod_roots_of_monic hp, ← Multiset.cons_erase hw', Multiset.prod_cons]
    rcases Nat.even_or_odd p.natDegree with h | h <;> simp [h.neg_one_pow]
  rw [h0, ← hcard]
  rcases eq_or_ne (p.roots.erase w) 0 with hs0 | hs0
  · simp [hs0]
  · calc ‖w * (p.roots.erase w).prod‖
        ≤ ‖w‖ * ‖(p.roots.erase w).prod‖ := norm_mul_le _ _
      _ ≤ ‖w‖ * ((p.roots.erase w).map norm).prod :=
        mul_le_mul_of_nonneg_left ((p.roots.erase w).norm_prod_le' hs0) (norm_nonneg w)
      _ ≤ ‖w‖ * B ^ (p.roots.erase w).card := by
        gcongr
        simpa using Multiset.prod_map_le_prod_map₀ norm (fun _ ↦ B)
          (fun _ _ ↦ norm_nonneg _) hB

/-- **The coefficients against a distinguished root.** A monic polynomial `p` that splits over a
seminormed commutative integral domain with `‖1‖ = 1`, with a root `w` whose remaining roots have
norm at most `B`, has its coefficient of `X ^ (n - k)` (for `k ≤ n = p.natDegree`) bounded in norm
by `C(n - 1, k - 1) * ‖w‖ * B ^ (k - 1) + C(n - 1, k) * B ^ k`. -/
theorem norm_coeff_le_of_roots_erase_le [NormOneClass R] {p : R[X]} {B : ℝ} (hp : p.Monic)
    (hs : Splits p) {w : R} (hw : p.IsRoot w) (hB : ∀ z ∈ p.roots.erase w, ‖z‖ ≤ B)
    {k : ℕ} (hkn : k ≤ p.natDegree) :
    ‖p.coeff (p.natDegree - k)‖ ≤
      (p.natDegree - 1).choose (k - 1) * ‖w‖ * B ^ (k - 1) +
        (p.natDegree - 1).choose k * B ^ k := by
  have hw' : w ∈ p.roots := (mem_roots hp.ne_zero).mpr hw
  have hdeg : 1 ≤ p.natDegree := by
    rw [hs.natDegree_eq_card_roots]
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨w, hw'⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · simp only [Nat.sub_zero, hp.coeff_natDegree, norm_one, zero_tsub, Nat.choose_zero_right,
      Nat.cast_one, one_mul, pow_zero, mul_one]
    linarith [norm_nonneg w]
  rcases hkn.eq_or_lt with rfl | hkn'
  · rw [Nat.sub_self, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega)]
    simpa using norm_coeff_zero_le_norm_mul_pow_of_roots_erase_le hp hs hw hB
  set s := p.roots.erase w
  set q := (s.map (X - C ·)).prod
  have hscard : s.card = p.natDegree - 1 := by
    rw [Multiset.card_erase_of_mem hw', hs.natDegree_eq_card_roots, Nat.pred_eq_sub_one]
  have hfac : (X - C w) * q = p := by
    conv_rhs => rw [hs.eq_prod_roots_of_monic hp, ← Multiset.cons_erase hw']
    simp [s, q]
  have hesymm (j : ℕ) : ‖s.esymm j‖ ≤ s.card.choose j * B ^ j := by
    refine (s.norm_esymm_le_esymm_map_norm norm_one.le j).trans ?_
    rw [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ (B ^ j) fun r hr ↦ ?_).trans_eq (by simp [nsmul_eq_mul])
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hr
    rw [Function.comp_apply, ← (Multiset.mem_powersetCard.mp ht).2]
    simpa using Multiset.prod_map_le_prod_map₀ norm (fun _ ↦ B) (fun _ _ ↦ norm_nonneg _)
      fun a ha ↦ hB a (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 ha)
  have hqcoeff (j : ℕ) (hj : j ≤ s.card) :
      ‖q.coeff (s.card - j)‖ ≤ (p.natDegree - 1).choose j * B ^ j := by
    rw [Multiset.prod_X_sub_C_coeff s (Nat.sub_le _ _), Nat.sub_sub_self hj, ← hscard]
    rcases Nat.even_or_odd j with h | h <;> simpa [h.neg_one_pow] using hesymm j
  have hsplit : p.coeff (p.natDegree - k) =
      q.coeff (s.card - k) - w * q.coeff (s.card - (k - 1)) := by
    have h := coeff_X_sub_C_mul (p := q) (r := w) (a := s.card - k)
    have h1 : s.card - k + 1 = p.natDegree - k := by omega
    have h2 : p.natDegree - k = s.card - (k - 1) := by omega
    rw [hfac, h1] at h
    exact h.trans (by rw [h2])
  have h1 := hqcoeff k (by omega)
  have h2 := hqcoeff (k - 1) (by omega)
  rw [hsplit]
  calc ‖q.coeff (s.card - k) - w * q.coeff (s.card - (k - 1))‖
      ≤ ‖q.coeff (s.card - k)‖ + ‖w‖ * ‖q.coeff (s.card - (k - 1))‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
    _ ≤ (p.natDegree - 1).choose k * B ^ k +
          ‖w‖ * ((p.natDegree - 1).choose (k - 1) * B ^ (k - 1)) := by gcongr
    _ = (p.natDegree - 1).choose (k - 1) * ‖w‖ * B ^ (k - 1) +
          (p.natDegree - 1).choose k * B ^ k := by ring

end Roots

section RootProduct

open scoped Finset

variable {R : Type*} [SeminormedCommRing R] {ι : Type*}

/-- **Multiplying by a root product.** If `‖z i‖ ≤ M i` for every `i ∈ s`, multiplying a
polynomial `Q` by `∏ i ∈ s, (X - C (z i))` scales its coefficient l¹-norm by at most
`∏ i ∈ s, (1 + M i)`. -/
theorem l1Norm_mul_prod_X_sub_C_le (Q : R[X]) (s : Finset ι) (z : ι → R) {M : ι → ℝ}
    (hz : ∀ i ∈ s, ‖z i‖ ≤ M i) :
    (Q * ∏ i ∈ s, (X - C (z i))).l1Norm ≤ Q.l1Norm * ∏ i ∈ s, (1 + M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_left_comm]
    have hza := hz a (Finset.mem_insert_self a s)
    have hstep (P : R[X]) : ((X - C (z a)) * P).l1Norm ≤ (1 + ‖z a‖) * P.l1Norm := by
      rw [sub_mul, add_mul, one_mul]
      refine (l1Norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [mul_comm, ← pow_one X, l1Norm_mul_X_pow]
      · simpa only [l1Norm_C] using l1Norm_mul_le (C (z a)) P
    have hih := ih fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
    have : 0 ≤ (Q * ∏ i ∈ s, (X - C (z i))).l1Norm := l1Norm_nonneg _
    have : 0 ≤ 1 + M a := by linarith [norm_nonneg (z a)]
    calc ((X - C (z a)) * (Q * ∏ i ∈ s, (X - C (z i)))).l1Norm
        ≤ (1 + ‖z a‖) * (Q * ∏ i ∈ s, (X - C (z i))).l1Norm := hstep _
      _ ≤ (1 + M a) * (Q.l1Norm * ∏ i ∈ s, (1 + M i)) := by gcongr
      _ = Q.l1Norm * ((1 + M a) * ∏ i ∈ s, (1 + M i)) := by ring

/-- **Coefficient length of a root product.** If `‖z i‖ ≤ M i` for every `i ∈ s`, the
coefficient l¹-norm of `∏ i ∈ s, (X - C (z i))` is at most `∏ i ∈ s, (1 + M i)`. -/
theorem l1Norm_prod_X_sub_C_le [NormOneClass R] (s : Finset ι) (z : ι → R) {M : ι → ℝ}
    (hz : ∀ i ∈ s, ‖z i‖ ≤ M i) :
    (∏ i ∈ s, (X - C (z i))).l1Norm ≤ ∏ i ∈ s, (1 + M i) := by
  simpa using l1Norm_mul_prod_X_sub_C_le (1 : R[X]) s z hz

/-- **Coefficients of a root product.** If `‖z i‖ ≤ M i` for every `i ∈ s`, every coefficient
of `∏ i ∈ s, (X - C (z i))` has norm at most `∏ i ∈ s, (1 + M i)`. -/
theorem norm_coeff_prod_X_sub_C_le [NormOneClass R] (s : Finset ι) (z : ι → R) {M : ι → ℝ}
    (hz : ∀ i ∈ s, ‖z i‖ ≤ M i) (n : ℕ) :
    ‖(∏ i ∈ s, (X - C (z i))).coeff n‖ ≤ ∏ i ∈ s, (1 + M i) :=
  (norm_coeff_le_l1Norm _ n).trans (l1Norm_prod_X_sub_C_le s z hz)

/-- **Perturbing the roots of a product.** Let `s` have `h` elements, `‖z i‖ ≤ M` and
`‖w i - z i‖ ≤ δ` for every `i ∈ s`. Then the coefficient l¹-norm of
`∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))` is at most `h δ (1 + M + δ) ^ (h - 1)`. -/
theorem l1Norm_prod_X_sub_C_sub_prod_X_sub_C_le (s : Finset ι) (z w : ι → R) {M δ : ℝ}
    (hz : ∀ i ∈ s, ‖z i‖ ≤ M) (hw : ∀ i ∈ s, ‖w i - z i‖ ≤ δ) :
    (∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))).l1Norm ≤
      #s * δ * (1 + M + δ) ^ (#s - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hza := hz a (Finset.mem_insert_self a s)
    have hwa := hw a (Finset.mem_insert_self a s)
    have hδ : 0 ≤ δ := (norm_nonneg _).trans hwa
    have hM : 0 ≤ 1 + M := by linarith [(norm_nonneg _).trans hza]
    have ih := ih (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
    have hprod : (C (z a - w a) * ∏ i ∈ s, (X - C (z i))).l1Norm ≤ ‖z a - w a‖ * (1 + M) ^ #s := by
      simpa only [l1Norm_C, Finset.prod_const] using l1Norm_mul_prod_X_sub_C_le (C (z a - w a)) s z
        (M := fun _ ↦ M) fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
    have hleft : ((X - C (w a)) * (∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i)))).l1Norm ≤
        (1 + ‖w a‖) * (∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))).l1Norm := by
      simpa [mul_comm] using l1Norm_mul_prod_X_sub_C_le
        (∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))) {a} w (M := fun i ↦ ‖w i‖) (by simp)
    have hsplit : ∏ i ∈ insert a s, (X - C (w i)) - ∏ i ∈ insert a s, (X - C (z i)) =
        (X - C (w a)) * (∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))) +
          C (z a - w a) * ∏ i ∈ s, (X - C (z i)) := by
      rw [Finset.prod_insert ha, Finset.prod_insert ha, C_sub]
      ring
    have hwa' : 1 + ‖w a‖ ≤ 1 + M + δ := by
      have := (norm_add_le (w a - z a) (z a)).trans (add_le_add hwa hza)
      rw [sub_add_cancel] at this
      linarith
    have hpow : (1 + M + δ) * (#s * δ * (1 + M + δ) ^ (#s - 1)) =
        #s * δ * (1 + M + δ) ^ #s := by
      rcases Nat.eq_zero_or_pos #s with h | h
      · simp [h]
      · rw [← Nat.sub_add_cancel h, pow_succ, Nat.add_sub_cancel]
        ring
    rw [hsplit, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel, Nat.cast_add_one]
    calc _ ≤ (1 + ‖w a‖) * (#s * δ * (1 + M + δ) ^ (#s - 1)) + ‖z a - w a‖ * (1 + M) ^ #s :=
          (l1Norm_add_le _ _).trans (add_le_add (hleft.trans (by gcongr)) hprod)
      _ ≤ (1 + M + δ) * (#s * δ * (1 + M + δ) ^ (#s - 1)) + δ * (1 + M + δ) ^ #s := by
          have hza' : ‖z a - w a‖ ≤ δ := by rwa [norm_sub_rev]
          have h1M : (1 + M) ^ #s ≤ (1 + M + δ) ^ #s := pow_le_pow_left₀ hM (by linarith) _
          gcongr
      _ = (#s + 1) * δ * (1 + M + δ) ^ #s := by
          rw [hpow]
          ring

/-- **Perturbing the roots of a product, coefficientwise.** Let `s` have `h` elements,
`‖z i‖ ≤ M` and `‖w i - z i‖ ≤ δ` for every `i ∈ s`. Then every coefficient of
`∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))` has norm at most
`h δ (1 + M + δ) ^ (h - 1)`. -/
theorem norm_coeff_prod_X_sub_C_sub_prod_X_sub_C_le (s : Finset ι) (z w : ι → R) {M δ : ℝ}
    (hz : ∀ i ∈ s, ‖z i‖ ≤ M) (hw : ∀ i ∈ s, ‖w i - z i‖ ≤ δ) (n : ℕ) :
    ‖(∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))).coeff n‖ ≤
      #s * δ * (1 + M + δ) ^ (#s - 1) :=
  (norm_coeff_le_l1Norm _ n).trans (l1Norm_prod_X_sub_C_sub_prod_X_sub_C_le s z w hz hw)

/-- **A safe precision for the roots of a product.** Let `s` have `h` elements, `‖z i‖ ≤ M` and
`‖w i - z i‖ ≤ δ` for every `i ∈ s`. If `4 h (2 + M) ^ (h - 1) δ < 1`, then the coefficient
l¹-norm of `∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))` is less than `1 / 4`. -/
theorem l1Norm_prod_X_sub_C_sub_prod_X_sub_C_lt_one_div_four (s : Finset ι) (z w : ι → R)
    {M δ : ℝ} (hz : ∀ i ∈ s, ‖z i‖ ≤ M) (hw : ∀ i ∈ s, ‖w i - z i‖ ≤ δ)
    (hδ : 4 * #s * (2 + M) ^ (#s - 1) * δ < 1) :
    (∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))).l1Norm < 1 / 4 := by
  refine (l1Norm_prod_X_sub_C_sub_prod_X_sub_C_le s z w hz hw).trans_lt ?_
  obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
  · norm_num
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hw a ha)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hz a ha)
  have hs : (1 : ℝ) ≤ #s := by exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩
  -- the hypothesis forces `δ ≤ 1`, so `1 + M + δ ≤ 2 + M`
  have hδ1 : δ ≤ 1 := by
    have : 1 ≤ 4 * #s * (2 + M) ^ (#s - 1) := by
      have := one_le_pow₀ (n := #s - 1) (by linarith : (1 : ℝ) ≤ 2 + M)
      nlinarith
    nlinarith
  have : (1 + M + δ) ^ (#s - 1) ≤ (2 + M) ^ (#s - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) #s) hδ0]

/-- **A safe precision for the roots of a product, coefficientwise.** Let `s` have `h` elements,
`‖z i‖ ≤ M` and `‖w i - z i‖ ≤ δ` for every `i ∈ s`. If `4 h (2 + M) ^ (h - 1) δ < 1`, every
coefficient of `∏ i ∈ s, (X - C (w i))` differs from the corresponding coefficient of
`∏ i ∈ s, (X - C (z i))` by less than `1 / 4`. -/
theorem norm_coeff_prod_X_sub_C_sub_prod_X_sub_C_lt_one_div_four (s : Finset ι) (z w : ι → R)
    {M δ : ℝ} (hz : ∀ i ∈ s, ‖z i‖ ≤ M) (hw : ∀ i ∈ s, ‖w i - z i‖ ≤ δ)
    (hδ : 4 * #s * (2 + M) ^ (#s - 1) * δ < 1) (n : ℕ) :
    ‖(∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))).coeff n‖ < 1 / 4 :=
  (norm_coeff_le_l1Norm _ n).trans_lt
    (l1Norm_prod_X_sub_C_sub_prod_X_sub_C_lt_one_div_four s z w hz hw hδ)

end RootProduct

section Recovery

/-! ### Recovering integer polynomials -/

open scoped Finset

/-- **Recovery from coefficient intervals.** Let `P` and `Q` be integer polynomials and, for each
`k ≤ max P.natDegree Q.natDegree`, let `[l k, u k]` be an interval (in a preordered type with
integer casts) that contains `Q.coeff k` and contains no integer other than `P.coeff k`. Then
`P = Q`.

The hypothesis is on the exact coefficient `Q.coeff k`, not on an approximation to it; the width
of the intervals plays no role beyond the uniqueness of the integer they contain. -/
theorem eq_of_coeff_mem_Icc {α : Type*} [IntCast α] [Preorder α] {P Q : ℤ[X]} {l u : ℕ → α}
    (hQ : ∀ k ≤ max P.natDegree Q.natDegree, (Q.coeff k : α) ∈ Set.Icc (l k) (u k))
    (hP : ∀ k ≤ max P.natDegree Q.natDegree, ∀ m : ℤ, (m : α) ∈ Set.Icc (l k) (u k) →
      m = P.coeff k) :
    P = Q :=
  (ext_iff_natDegree_le (le_max_left _ _) (le_max_right _ _)).2 fun k hk ↦
    (hP k hk _ (hQ k hk)).symm

/-- **Integer polynomials near a common polynomial.** Let `P` and `Q` be integer polynomials and
`A` a polynomial over a seminormed ring `R` with `‖1‖ = 1` and `NormSMulClass ℤ R` (such as `ℝ`,
`ℂ`, or `ℤ`). If for each `k ≤ max P.natDegree Q.natDegree` the distances from `P.coeff k` and
from `Q.coeff k` to `A.coeff k` add up to less than `1`, then `P = Q`. -/
theorem eq_of_norm_coeff_sub_add_norm_coeff_sub_lt_one {R : Type*} [SeminormedRing R]
    [NormOneClass R] [NormSMulClass ℤ R] {P Q : ℤ[X]} (A : R[X])
    (h : ∀ k ≤ max P.natDegree Q.natDegree,
      ‖(P.coeff k : R) - A.coeff k‖ + ‖(Q.coeff k : R) - A.coeff k‖ < 1) :
    P = Q := by
  refine (ext_iff_natDegree_le (le_max_left _ _) (le_max_right _ _)).2 fun k hk ↦ ?_
  have hlt : ‖((P.coeff k - Q.coeff k : ℤ) : R)‖ < 1 := by
    rw [Int.cast_sub]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A.coeff k) _).trans_lt
      (by simpa [norm_sub_rev] using h k hk)
  rw [norm_intCast_eq_abs_mul_norm_one, norm_one, mul_one] at hlt
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hlt))

/-- **Recovering an integer root product from approximate roots.** Let `Q` be an integer
polynomial mapping to `∏ i ∈ s, (X - C (z i))` over a seminormed commutative ring `R` with
`‖1‖ = 1` and `NormSMulClass ℤ R`, where `s` has `h` elements and `‖z i‖ ≤ M`, and let
`‖w i - z i‖ ≤ δ` with `4 h (2 + M) ^ (h - 1) δ < 1`. Then `Q` is the only integer polynomial `P`
each of whose coefficients of index at most `max P.natDegree Q.natDegree` lies within `3 / 4` of
the corresponding coefficient of `∏ i ∈ s, (X - C (w i))`.

In particular, rounding each coefficient of `∏ i ∈ s, (X - C (w i))` to a nearest integer produces
such a `P`. -/
theorem eq_of_map_eq_prod_X_sub_C_of_norm_coeff_sub_le {R : Type*} [SeminormedCommRing R]
    [NormOneClass R] [NormSMulClass ℤ R] {ι : Type*} {P Q : ℤ[X]}
    (s : Finset ι) (z w : ι → R) {M δ : ℝ}
    (hQ : Q.map (Int.castRingHom R) = ∏ i ∈ s, (X - C (z i)))
    (hz : ∀ i ∈ s, ‖z i‖ ≤ M) (hw : ∀ i ∈ s, ‖w i - z i‖ ≤ δ)
    (hδ : 4 * #s * (2 + M) ^ (#s - 1) * δ < 1)
    (hP : ∀ k ≤ max P.natDegree Q.natDegree,
      ‖(P.coeff k : R) - (∏ i ∈ s, (X - C (w i))).coeff k‖ ≤ 3 / 4) :
    P = Q := by
  refine eq_of_norm_coeff_sub_add_norm_coeff_sub_lt_one (∏ i ∈ s, (X - C (w i))) fun k hk ↦ ?_
  have hQk : ‖(Q.coeff k : R) - (∏ i ∈ s, (X - C (w i))).coeff k‖ < 1 / 4 := by
    have := norm_coeff_prod_X_sub_C_sub_prod_X_sub_C_lt_one_div_four s z w hz hw hδ k
    rwa [coeff_sub, ← hQ, coeff_map, eq_intCast, norm_sub_rev] at this
  linarith [hP k hk]

end Recovery

end Polynomial
