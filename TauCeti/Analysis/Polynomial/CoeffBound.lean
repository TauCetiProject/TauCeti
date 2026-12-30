/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial
public import TauCeti.Analysis.Polynomial.L1Norm
import TauCeti.LinearAlgebra.Lagrange

/-!
# Coefficient bounds in terms of roots or of values at nodes

Mathlib's `Polynomial.coeff_le_of_roots_le` bounds every coefficient of a monic polynomial by
`B ^ (p.natDegree - i)` times a binomial coefficient, where `B` bounds all its roots. This file
adds the estimate for the constant coefficient that keeps the factor of a distinguished root `w`
separate:

  `‖p.coeff 0‖ ≤ ‖w‖ * B ^ (p.natDegree - 1)`

for a monic `p` with a root `w` and all roots in the closed disc of radius `B`.

It also bounds an explicit finite product `∏ₖ (X - zₖ)` over a seminormed commutative ring with
`‖1‖ = 1`. If `‖zₖ‖ ≤ Mₖ`, every coefficient has norm at most `∏ₖ (1 + Mₖ)`; the bounds `Mₖ`
may differ from root to root. If the roots are moved to `wₖ` with `‖zₖ‖ ≤ M` and
`‖wₖ - zₖ‖ ≤ δ`, every coefficient moves by at most `h δ (1 + M + δ) ^ (h - 1)`, where `h` is
the number of factors; in particular it moves by less than `1 / 4` once
`4 h (2 + M) ^ (h - 1) δ < 1`. These are the estimates used to recover a polynomial with integer
coefficients, such as a Hilbert class polynomial, from sufficiently precise approximations to
its roots.

A polynomial of degree less than the number of distinct nodes `vᵢ` is also controlled by its values
at the scaled nodes `h vᵢ`: these bound its `k`-th coefficient times `‖h‖ ^ k`, with a constant
that does not depend on `h`.

The recovery step itself is the last part of the file. An integer polynomial is determined by
real intervals around its coefficients that each contain a single integer, and two integer
polynomials whose coefficients lie within a combined distance `< 1` of those of a common
polynomial over `ℝ` or `ℂ` are equal. Consequently, if an integer polynomial `Q` is
`∏ₖ (X - zₖ)` and the roots are known to precision `δ` as above, then `Q` is the only integer
polynomial whose coefficients lie within `3 / 4` of those of the approximate product.

## Main results

* `Polynomial.norm_coeff_zero_le_norm_mul_pow_of_roots_le`: the constant coefficient of a monic
  polynomial with bounded roots is at most `‖w‖ * B ^ (p.natDegree - 1)` at each root `w`.
* `Polynomial.norm_coeff_le_of_roots_erase_le`: the coefficients of a monic polynomial with a
  distinguished root of norm at most `B` and all other roots of norm at most `1`.
* `Polynomial.l1Norm_prod_X_sub_C_le`, `Polynomial.norm_coeff_prod_X_sub_C_le`: the coefficients
  of `∏ₖ (X - zₖ)` with `‖zₖ‖ ≤ Mₖ` are bounded by `∏ₖ (1 + Mₖ)`.
* `Polynomial.l1Norm_prod_X_sub_C_sub_prod_X_sub_C_le`,
  `Polynomial.norm_coeff_prod_X_sub_C_sub_prod_X_sub_C_le`: perturbing every root by at most `δ`
  changes each coefficient by at most `h δ (1 + M + δ) ^ (h - 1)`.
* `Polynomial.norm_coeff_prod_X_sub_C_sub_prod_X_sub_C_lt_one_div_four`: the perturbation is
  below `1 / 4` once `4 h (2 + M) ^ (h - 1) δ < 1`.
* `Polynomial.norm_coeff_mul_pow_le_of_norm_eval_mul_le`: the `k`-th coefficient times `‖h‖ ^ k`
  is at most `∑ᵢ ‖[X^k] ℓᵢ‖` times a bound for the values at the points `h vᵢ`, where `ℓᵢ` are the
  Lagrange basis polynomials of the nodes `v`.
* `Polynomial.eq_of_coeff_mem_Icc`: an integer polynomial is the one whose coefficients are the
  unique integers in real intervals containing its coefficients.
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

variable {K : Type*} [NormedField K]

/-- **Coefficients from values at scaled nodes.** Let `v i`, `i ∈ s`, be distinct nodes and let `p`
have degree less than their number. If `‖p (h * v i)‖ ≤ ε` at every node, then
`‖p.coeff k‖ * ‖h‖ ^ k ≤ (∑ᵢ ‖[X^k] ℓᵢ‖) * ε`, where `ℓᵢ` are the Lagrange basis polynomials of the
nodes `v`. The factor in front of `ε` does not depend on `h`. -/
theorem norm_coeff_mul_pow_le_of_norm_eval_mul_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v : ι → K} (hv : Set.InjOn v s) {p : K[X]} (hp : p.degree < s.card) {h : K} {ε : ℝ}
    (hε : ∀ i ∈ s, ‖p.eval (h * v i)‖ ≤ ε) (k : ℕ) :
    ‖p.coeff k‖ * ‖h‖ ^ k ≤ (∑ i ∈ s, ‖(Lagrange.basis s v i).coeff k‖) * ε := by
  have hdeg : (p.comp (C h * X)).degree < s.card := by
    rcases eq_or_ne h 0 with rfl | hh
    · rcases s.eq_empty_or_nonempty with rfl | hs
      · simp_all
      · simpa using degree_C_le.trans_lt (by exact_mod_cast hs.card_pos)
    · rwa [degree_comp (by rw [degree_C_mul_X hh]; exact one_pos), degree_C_mul_X hh, mul_one]
  rw [← norm_pow, ← norm_mul, ← comp_C_mul_X_coeff, ← Lagrange.sum_coeff_basis_mul_eval hv hdeg,
    Finset.sum_mul]
  refine norm_sum_le_of_le s fun i hi ↦ (norm_mul_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (by simpa using hε i hi) (norm_nonneg _)

/-- **The constant coefficient against a distinguished root.** A monic polynomial `p` that splits
over a normed field, all of whose roots are bounded by `B`, has constant coefficient at most
`‖w‖ * B ^ (p.natDegree - 1)` at each root `w`: it is `±w` times the product of the remaining
roots, each of modulus at most `B`. -/
theorem norm_coeff_zero_le_norm_mul_pow_of_roots_le {p : K[X]} {B : ℝ} (hp : p.Monic)
    (hs : Splits p) (hB : ∀ z ∈ p.roots, ‖z‖ ≤ B) {w : K} (hw : p.IsRoot w) :
    ‖p.coeff 0‖ ≤ ‖w‖ * B ^ (p.natDegree - 1) := by
  set q := p /ₘ (X - C w)
  have hfac : (X - C w) * q = p := mul_divByMonic_eq_iff_isRoot.mpr hw
  have hqmono : q.Monic := by
    have h := congrArg leadingCoeff hfac
    rw [leadingCoeff_mul, (monic_X_sub_C w).leadingCoeff, one_mul, hp.leadingCoeff] at h
    exact h
  have hq0 : q ≠ 0 := hqmono.ne_zero
  have hqdeg : q.natDegree = p.natDegree - 1 := by
    have h := congrArg natDegree hfac
    rw [natDegree_mul (monic_X_sub_C w).ne_zero hq0, natDegree_X_sub_C] at h
    omega
  -- every root of the quotient is a root of `p`
  have hqr : ∀ z ∈ q.roots, ‖z‖ ≤ B := by
    intro z hz
    refine hB z ((mem_roots hp.ne_zero).mpr ?_)
    rw [Polynomial.IsRoot.def, ← hfac, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_eq_zero_of_right _ ((mem_roots hq0).mp hz)
  have hcoeff : ‖q.coeff 0‖ ≤ B ^ q.natDegree := by
    have hqp : q ∣ p := ⟨X - C w, by rw [← hfac, mul_comm]⟩
    have h := coeff_le_of_roots_le (p := q) (f := RingHom.id K) (B := B) 0 hqmono
      (by simpa using hs.of_dvd hp.ne_zero hqp) (by simpa using hqr)
    simpa only [map_id, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] using h
  -- the constant term of `p` is `-w` times that of the quotient
  have hconst : p.coeff 0 = -w * q.coeff 0 := by
    rw [coeff_zero_eq_eval_zero, ← hfac, eval_mul, eval_sub, eval_X, eval_C, zero_sub,
      coeff_zero_eq_eval_zero]
  rw [hconst, norm_mul, norm_neg, ← hqdeg]
  exact mul_le_mul_of_nonneg_left hcoeff (norm_nonneg w)

/-- **The coefficients against a distinguished root.** A monic polynomial `p` that splits over a
normed field, with a root `w` of norm at most `B` whose remaining roots have norm at most `1`,
has its coefficient of `X ^ (n - k)`, for `k < n = p.natDegree`, bounded in norm by
`C(n-1, k-1) * B + C(n-1, k)`: it is `q_(n-k-1) - w * q_(n-k)` for the cofactor `q` of `X - w`,
whose coefficients are bounded by Mathlib's `coeff_le_of_roots_le`. -/
theorem norm_coeff_le_of_roots_erase_le [DecidableEq K] {p : K[X]} {B : ℝ} (hp : p.Monic)
    (hs : Splits p) {w : K} (hw : p.IsRoot w) (hwB : ‖w‖ ≤ B)
    (hB : ∀ z ∈ p.roots.erase w, ‖z‖ ≤ 1) {k : ℕ} (hkn : k < p.natDegree) :
    ‖p.coeff (p.natDegree - k)‖ ≤
      (p.natDegree - 1).choose (k - 1) * B + (p.natDegree - 1).choose k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · have hB0 : 0 ≤ B := (norm_nonneg w).trans hwB
    simp only [Nat.sub_zero, hp.coeff_natDegree, norm_one, zero_tsub, Nat.choose_zero_right,
      Nat.cast_one, one_mul]
    linarith
  set q := p /ₘ (X - C w)
  have hfac : (X - C w) * q = p := mul_divByMonic_eq_iff_isRoot.mpr hw
  have hqmono : q.Monic := (monic_X_sub_C w).of_mul_monic_left (by rw [hfac]; exact hp)
  have hqdeg : q.natDegree = p.natDegree - 1 := by
    simpa [q] using natDegree_divByMonic p (monic_X_sub_C w)
  have hqroots : q.roots = p.roots.erase w := by
    rw [← hfac, roots_mul (hfac ▸ hp.ne_zero), roots_X_sub_C]
    simp
  have hqcoeff : ∀ j, ‖q.coeff j‖ ≤ (p.natDegree - 1).choose j := fun j => by
    have hqp : q ∣ p := ⟨X - C w, by rw [← hfac, mul_comm]⟩
    have h := coeff_le_of_roots_le (p := q) (f := RingHom.id K) (B := 1) j hqmono
      (by simpa using hs.of_dvd hp.ne_zero hqp) (by simpa [hqroots] using hB)
    simpa [hqdeg] using h
  have hsplit : p.coeff (p.natDegree - k) =
      q.coeff (p.natDegree - k - 1) - w * q.coeff (p.natDegree - k) := by
    have h := coeff_X_sub_C_mul (p := q) (r := w) (a := p.natDegree - k - 1)
    rwa [hfac, show p.natDegree - k - 1 + 1 = p.natDegree - k by omega] at h
  have hsym1 : (p.natDegree - 1).choose (p.natDegree - k - 1) = (p.natDegree - 1).choose k := by
    rw [show p.natDegree - k - 1 = p.natDegree - 1 - k by omega,
      Nat.choose_symm (Nat.le_sub_one_of_lt hkn)]
  have hsym2 : (p.natDegree - 1).choose (p.natDegree - k) =
      (p.natDegree - 1).choose (k - 1) := by
    rw [show p.natDegree - k = p.natDegree - 1 - (k - 1) by omega,
      Nat.choose_symm (Nat.sub_le_sub_right hkn.le 1)]
  rw [hsplit]
  calc ‖q.coeff (p.natDegree - k - 1) - w * q.coeff (p.natDegree - k)‖
      ≤ ‖q.coeff (p.natDegree - k - 1)‖ + ‖w‖ * ‖q.coeff (p.natDegree - k)‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ (p.natDegree - 1).choose k + B * (p.natDegree - 1).choose (k - 1) := by
        refine add_le_add (by rw [← hsym1]; exact hqcoeff _) (mul_le_mul hwB
          (by rw [← hsym2]; exact hqcoeff _) (norm_nonneg _) (hwB.trans' (norm_nonneg w)))
    _ = (p.natDegree - 1).choose (k - 1) * B + (p.natDegree - 1).choose k := by ring

section RootProduct

open scoped Finset

variable {R : Type*} [SeminormedCommRing R] [NormOneClass R] {ι : Type*}

/-- **Coefficient length of a root product.** If `‖z i‖ ≤ M i` for every `i ∈ s`, the
coefficient l¹-norm of `∏ i ∈ s, (X - C (z i))` is at most `∏ i ∈ s, (1 + M i)`. -/
theorem l1Norm_prod_X_sub_C_le (s : Finset ι) (z : ι → R) {M : ι → ℝ}
    (hz : ∀ i ∈ s, ‖z i‖ ≤ M i) :
    (∏ i ∈ s, (X - C (z i))).l1Norm ≤ ∏ i ∈ s, (1 + M i) :=
  (l1Norm_prod_le s _).trans <| Finset.prod_le_prod₀ (fun _ _ ↦ l1Norm_nonneg _) fun i hi ↦ by
    simpa only [l1Norm_X_sub_C, add_le_add_iff_left] using hz i hi

/-- **Coefficients of a root product.** If `‖z i‖ ≤ M i` for every `i ∈ s`, every coefficient
of `∏ i ∈ s, (X - C (z i))` has norm at most `∏ i ∈ s, (1 + M i)`. -/
theorem norm_coeff_prod_X_sub_C_le (s : Finset ι) (z : ι → R) {M : ι → ℝ}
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
    have hprod := l1Norm_prod_X_sub_C_le s z (M := fun _ ↦ M)
      fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_const] at hprod
    -- the new factor contributes `(X - w a) (∏ (X - w) - ∏ (X - z)) + (z a - w a) ∏ (X - z)`
    have hsplit : ∏ i ∈ insert a s, (X - C (w i)) - ∏ i ∈ insert a s, (X - C (z i)) =
        (X - C (w a)) * (∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))) +
          C (z a - w a) * ∏ i ∈ s, (X - C (z i)) := by
      rw [Finset.prod_insert ha, Finset.prod_insert ha, C_sub]
      ring
    have hwa' : 1 + ‖w a‖ ≤ 1 + M + δ := by
      have := (norm_add_le (w a - z a) (z a)).trans (add_le_add hwa hza)
      rw [sub_add_cancel] at this
      linarith
    -- `(1 + M + δ) * (#s * δ * (1 + M + δ) ^ (#s - 1)) = #s * δ * (1 + M + δ) ^ #s`
    have hpow : (1 + M + δ) * (#s * δ * (1 + M + δ) ^ (#s - 1)) =
        #s * δ * (1 + M + δ) ^ #s := by
      rcases Nat.eq_zero_or_pos #s with h | h
      · simp [h]
      · rw [← Nat.sub_add_cancel h, pow_succ, Nat.add_sub_cancel]
        ring
    rw [hsplit, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel, Nat.cast_add_one]
    calc _ ≤ (1 + ‖w a‖) * (#s * δ * (1 + M + δ) ^ (#s - 1)) + ‖z a - w a‖ * (1 + M) ^ #s := by
          refine (l1Norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [← l1Norm_X_sub_C]
            exact (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1Norm_nonneg _))
          · rw [← l1Norm_C]
            exact (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hprod (l1Norm_nonneg _))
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
`‖w i - z i‖ ≤ δ` for every `i ∈ s`. If `4 h (2 + M) ^ (h - 1) δ < 1`, every coefficient of
`∏ i ∈ s, (X - C (w i))` differs from the corresponding coefficient of
`∏ i ∈ s, (X - C (z i))` by less than `1 / 4`. -/
theorem norm_coeff_prod_X_sub_C_sub_prod_X_sub_C_lt_one_div_four (s : Finset ι) (z w : ι → R)
    {M δ : ℝ} (hz : ∀ i ∈ s, ‖z i‖ ≤ M) (hw : ∀ i ∈ s, ‖w i - z i‖ ≤ δ)
    (hδ : 4 * #s * (2 + M) ^ (#s - 1) * δ < 1) (n : ℕ) :
    ‖(∏ i ∈ s, (X - C (w i)) - ∏ i ∈ s, (X - C (z i))).coeff n‖ < 1 / 4 := by
  refine (norm_coeff_prod_X_sub_C_sub_prod_X_sub_C_le s z w hz hw n).trans_lt ?_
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

end RootProduct

section Recovery

/-! ### Recovering integer polynomials -/

open scoped Finset

/-- **Recovery from coefficient intervals.** Let `P` and `Q` be integer polynomials and, for each
`k ≤ max P.natDegree Q.natDegree`, let `[l k, u k]` be a real interval that contains `Q.coeff k`
and contains no integer other than `P.coeff k`. Then `P = Q`.

The hypothesis is on the exact coefficient `Q.coeff k`, not on an approximation to it; the width
of the intervals plays no role beyond the uniqueness of the integer they contain. -/
theorem eq_of_coeff_mem_Icc {P Q : ℤ[X]} {l u : ℕ → ℝ}
    (hQ : ∀ k ≤ max P.natDegree Q.natDegree, (Q.coeff k : ℝ) ∈ Set.Icc (l k) (u k))
    (hP : ∀ k ≤ max P.natDegree Q.natDegree, ∀ m : ℤ, (m : ℝ) ∈ Set.Icc (l k) (u k) →
      m = P.coeff k) :
    P = Q :=
  (ext_iff_natDegree_le (le_max_left _ _) (le_max_right _ _)).2 fun k hk ↦
    (hP k hk _ (hQ k hk)).symm

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Integer polynomials near a common polynomial.** Let `P` and `Q` be integer polynomials and
`A` a polynomial over `ℝ` or `ℂ`. If for each `k ≤ max P.natDegree Q.natDegree` the distances
from `P.coeff k` and from `Q.coeff k` to `A.coeff k` add up to less than `1`, then `P = Q`. -/
theorem eq_of_norm_coeff_sub_add_norm_coeff_sub_lt_one {P Q : ℤ[X]} (A : 𝕜[X])
    (h : ∀ k ≤ max P.natDegree Q.natDegree,
      ‖(P.coeff k : 𝕜) - A.coeff k‖ + ‖(Q.coeff k : 𝕜) - A.coeff k‖ < 1) :
    P = Q := by
  refine (ext_iff_natDegree_le (le_max_left _ _) (le_max_right _ _)).2 fun k hk ↦ ?_
  have hlt : ‖((P.coeff k - Q.coeff k : ℤ) : 𝕜)‖ < 1 := by
    rw [Int.cast_sub]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A.coeff k) _).trans_lt
      (by simpa [norm_sub_rev] using h k hk)
  rw [← RCLike.ofReal_intCast, RCLike.norm_ofReal] at hlt
  have := abs_lt.mp (show |P.coeff k - Q.coeff k| < 1 by exact_mod_cast hlt)
  omega

/-- **Recovering an integer root product from approximate roots.** Let `Q` be an integer
polynomial equal to `∏ i ∈ s, (X - C (z i))` over `ℝ` or `ℂ`, where `s` has `h` elements and
`‖z i‖ ≤ M`, and let `‖w i - z i‖ ≤ δ` with `4 h (2 + M) ^ (h - 1) δ < 1`. Then `Q` is the only
integer polynomial `P` each of whose coefficients of index at most `max P.natDegree Q.natDegree`
lies within `3 / 4` of the corresponding coefficient of `∏ i ∈ s, (X - C (w i))`.

The coefficients of `Q` lie within `1 / 4` of those of the approximate product, so rounding each
coefficient of that product to a nearest integer produces such a `P`. -/
theorem eq_of_map_eq_prod_X_sub_C_of_norm_coeff_sub_le {ι : Type*} {P Q : ℤ[X]}
    (s : Finset ι) (z w : ι → 𝕜) {M δ : ℝ}
    (hQ : Q.map (Int.castRingHom 𝕜) = ∏ i ∈ s, (X - C (z i)))
    (hz : ∀ i ∈ s, ‖z i‖ ≤ M) (hw : ∀ i ∈ s, ‖w i - z i‖ ≤ δ)
    (hδ : 4 * #s * (2 + M) ^ (#s - 1) * δ < 1)
    (hP : ∀ k ≤ max P.natDegree Q.natDegree,
      ‖(P.coeff k : 𝕜) - (∏ i ∈ s, (X - C (w i))).coeff k‖ ≤ 3 / 4) :
    P = Q := by
  refine eq_of_norm_coeff_sub_add_norm_coeff_sub_lt_one (∏ i ∈ s, (X - C (w i))) fun k hk ↦ ?_
  have hQk : ‖(Q.coeff k : 𝕜) - (∏ i ∈ s, (X - C (w i))).coeff k‖ < 1 / 4 := by
    have := norm_coeff_prod_X_sub_C_sub_prod_X_sub_C_lt_one_div_four s z w hz hw hδ k
    rwa [coeff_sub, ← hQ, coeff_map, eq_intCast, norm_sub_rev] at this
  linarith [hP k hk]

end Recovery

end Polynomial
