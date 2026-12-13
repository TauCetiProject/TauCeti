/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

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

## Main results

* `TauCeti.tsum_rpow_compl_le`: Stechkin's inequality.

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

end TauCeti
