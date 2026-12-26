/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Topology.Algebra.InfiniteSum.Order

/-!
# Stechkin's inequality

For a nonnegative family `c` whose `p`-th powers are summable and `0 < p ≤ q`, the `ℓ^q` norm of
`c` off a set `Λ` of `n` largest terms is at most `‖c‖_(ℓ^p) (n + 1)^(-(1/p - 1/q))`:

`(∑_(i ∉ Λ) c_i^q)^(1/q) ≤ (∑_i c_i^p)^(1/p) (n + 1)^(-(1/p - 1/q))`.

This is the basic estimate of best `n`-term approximation: a family in `ℓ^p` is approximated in
`ℓ^q` by keeping its `n` largest terms at the algebraic rate `n^(-(1/p - 1/q))`. It turns the
`ℓ^p` summability of the Taylor coefficients of a parametric solution into a rate for its sparse
Taylor approximation, and its finite case `p = 1` bounds the tail of a vector off its `s` largest
entries in compressed sensing.

The proof compares each term off `Λ` with the `n` terms of `Λ`, which are at least as large: the
`n + 1` terms together give `(n + 1) c_j^p ≤ ∑_i c_i^p`
(`Summable.card_add_one_nsmul_le_tsum`). Then
`c_j^q = (c_j^p)^((q - p)/p) c_j^p` is summed over `j ∉ Λ`.

The same exponent governs the opposite direction: on a set of `n` indices, a family whose `k`-th
largest term is at most `B k^(-1/q)` (a weak `ℓ^q` bound) has `∑ u_i^p` at most a constant times
`B^p n^(1 - p/q)`, for `0 ≤ p < q`; for `0 < p < q` this says that its `ℓ^p` quasi-norm is at most
a constant times `B n^(1/p - 1/q)`.

## Main results

* `TauCeti.tsum_rpow_compl_le`: Stechkin's inequality.
* `TauCeti.sum_rpow_le_of_forall_mul_card_rpow_le`: the `ℓ^p` bound on a finite set from a weak
  `ℓ^q` bound.

## References

* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), Lemma 3.6, (3.11), p. 43.
* S. B. Stechkin, *On absolute convergence of orthogonal series*, Doklady Akad. Nauk SSSR 102
  (1955), 37–40.
-/

public section

namespace TauCeti

variable {ι : Type*}

/-- **Stechkin's inequality.** For `0 < p ≤ q` and a nonnegative family `c` with summable `p`-th
powers, the `ℓ^q` norm of `c` off a set `Λ` of `n` largest terms is at most
`‖c‖_(ℓ^p) (n + 1)^(-(1/p - 1/q))`. -/
theorem tsum_rpow_compl_le (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : Summable fun i => c i ^ p) (Λ : Finset ι)
    (hΛ : ∀ i ∈ Λ, ∀ j ∉ Λ, c j ≤ c i) :
    (∑' i : {i // i ∉ Λ}, c i ^ q) ^ (1 / q) ≤
      (∑' i, c i ^ p) ^ (1 / p) * ((Λ.card : ℝ) + 1) ^ (-(1 / p - 1 / q)) := by
  set S := ∑' i, c i ^ p
  set n : ℝ := (Λ.card : ℝ) + 1
  set e := (q - p) / p
  have hq : 0 < q := hp.trans_le hpq
  have hS : 0 ≤ S := tsum_nonneg fun i => Real.rpow_nonneg (hc i) p
  have hn : 0 < n := by positivity
  have hpe : p * e + p = q := by
    simp only [e]
    field_simp
    ring
  -- Each term off `Λ` satisfies `c_j^q ≤ (S/n)^e c_j^p`.
  have hterm : ∀ j ∉ Λ, c j ^ q ≤ (S / n) ^ e * c j ^ p := by
    intro j hj
    have hjS : c j ^ p ≤ S / n := by
      rw [le_div_iff₀' hn]
      simpa [n, nsmul_eq_mul] using hsum.card_add_one_nsmul_le_tsum hj
        (fun i hi => Real.rpow_le_rpow (hc j) (hΛ i hi j hj) hp.le)
        fun i _ _ => Real.rpow_nonneg (hc i) p
    have hcq : c j ^ q = (c j ^ p) ^ e * c j ^ p := by
      rw [← Real.rpow_mul (hc j), ← Real.rpow_add' (hc j) (hpe ▸ hq.ne'), hpe]
    rw [hcq]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Real.rpow_nonneg (hc j) p) hjS (div_nonneg (sub_nonneg.2 hpq) hp.le))
      (Real.rpow_nonneg (hc j) p)
  have hsub : Summable fun i : {i // i ∉ Λ} => c i ^ p := hsum.subtype _
  have hT : ∑' i : {i // i ∉ Λ}, c i ^ q ≤ (S / n) ^ e * S :=
    calc ∑' i : {i // i ∉ Λ}, c i ^ q ≤ ∑' i : {i // i ∉ Λ}, (S / n) ^ e * c i ^ p :=
          Summable.tsum_le_tsum (fun i => hterm i i.property)
            ((hsub.mul_left _).of_nonneg_of_le (fun i => Real.rpow_nonneg (hc i) q)
              fun i => hterm i i.property)
            (hsub.mul_left _)
      _ = (S / n) ^ e * ∑' i : {i // i ∉ Λ}, c i ^ p := tsum_mul_left
      _ ≤ (S / n) ^ e * S := by
          gcongr
          exact hsum.tsum_subtype_le _ {i | i ∉ Λ} fun i => Real.rpow_nonneg (hc i) p
  calc (∑' i : {i // i ∉ Λ}, c i ^ q) ^ (1 / q)
      ≤ ((S / n) ^ e * S) ^ (1 / q) :=
        Real.rpow_le_rpow (tsum_nonneg fun i => Real.rpow_nonneg (hc i) q) hT (by positivity)
    _ = S ^ (1 / p) * n ^ (-(1 / p - 1 / q)) := by
        have hexp : e * (1 / q) = 1 / p - 1 / q := by
          simp only [e]
          field_simp
        -- The exponents of `S` add up to `e/q + 1/q = 1/p`.
        have hSexp : S ^ (1 / p - 1 / q) * S ^ (1 / q) = S ^ (1 / p) := by
          rw [← Real.rpow_add' hS (by simp [hp.ne']), sub_add_cancel]
        rw [Real.mul_rpow (by positivity) hS, ← Real.rpow_mul (by positivity), hexp,
          Real.div_rpow hS hn.le, ← hSexp, Real.rpow_neg hn.le]
        ring

open MeasureTheory in
/-- Let `u` be a nonnegative family on a finite set `Λ` that satisfies the weak `ℓ^q` bound
`t (#S)^(1/q) ≤ B` whenever `u` is at least `t` on `S ⊆ Λ`. Then, for `0 ≤ p < q`, the sum of the
`p`-th powers of `u` over `Λ` is at most `B^p (#Λ)^(1 - p/q) / (1 - p/q)`. -/
theorem sum_rpow_le_of_forall_mul_card_rpow_le {u : ι → ℝ} {Λ : Finset ι} {B p q : ℝ}
    (hu : ∀ i ∈ Λ, 0 ≤ u i) (hp : 0 ≤ p) (hpq : p < q)
    (h : ∀ S ⊆ Λ, ∀ t : ℝ, (∀ i ∈ S, t ≤ u i) → t * (S.card : ℝ) ^ (1 / q) ≤ B) :
    ∑ i ∈ Λ, u i ^ p ≤ B ^ p * ((Λ.card : ℝ) ^ (1 - p / q) / (1 - p / q)) := by
  classical
  have hq : 0 < q := hp.trans_lt hpq
  have hB : 0 ≤ B := by simpa using h ∅ (Finset.empty_subset Λ) 0 (by simp)
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hθ : 0 < 1 - p / q := sub_pos.2 ((div_lt_one hq).2 hpq)
  have key := lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow
    (Measure.count.restrict (Λ : Set ι)) (u := fun i ↦ ENNReal.ofReal (u i))
    hp hpq (W := ENNReal.ofReal (B ^ q)) (by
      intro t ht
      let S := Λ.filter fun i ↦ t < u i
      have hS : {i | ENNReal.ofReal t < ENNReal.ofReal (u i)} ∩ (Λ : Set ι) = ↑S := by
        ext i
        simp [S, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le, and_comm]
      rw [Measure.restrict_apply' Λ.measurableSet, hS, Measure.count_apply_finset,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_neg ht.le, ← div_eq_inv_mul, le_div_iff₀' (by positivity),
        ← Real.rpow_inv_rpow (Nat.cast_nonneg (α := ℝ) S.card) hq.ne',
        ← Real.mul_rpow ht.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (by simpa only [one_div] using h S (Finset.filter_subset _ _) t <|
              fun i hi ↦ (Finset.mem_filter.1 hi).2.le) hq.le)
  rw [lintegral_finset, Measure.restrict_apply_univ, Measure.count_apply_finset] at key
  simp only [Measure.count_singleton, mul_one] at key
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ Real.rpow_nonneg (hu i hi) p]
  refine le_trans (Finset.sum_le_sum fun i hi ↦
    (ENNReal.ofReal_rpow_of_nonneg (hu i hi) hp).ge) (key.trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hp hq.le),
    ← Real.rpow_mul hB, mul_div_cancel₀ _ hq.ne', ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show 1 - p / q = (q - p) / q by field_simp, div_div_eq_mul_div]
  ring

end TauCeti
