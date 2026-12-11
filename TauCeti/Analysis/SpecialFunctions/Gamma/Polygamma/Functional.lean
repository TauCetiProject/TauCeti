/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Polygamma
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Functional equations and special values of the polygamma functions

For the polygamma functions `ψ⁽ⁿ⁾ = Complex.polygamma n` this file proves

* the recurrence `ψ⁽ⁿ⁾(z + 1) = ψ⁽ⁿ⁾(z) + (−1)ⁿ n! z^(−n−1)` (DLMF 5.15.5);
* the reflection formula `ψ⁽ⁿ⁾(1 − z) + (−1)ⁿ⁺¹ ψ⁽ⁿ⁾(z) = (−1)ⁿ π dⁿ/dzⁿ cot(πz)` (DLMF 5.15.6,
  whose sign `(−1)ⁿ⁻¹` is written with the exponent `n + 1`);
* the multiplication formula `ψ⁽ⁿ⁾(mz) = m^(−n−1) ∑_{k<m} ψ⁽ⁿ⁾(z + k/m)` for `n, m ≥ 1`
  (DLMF 5.15.7);
* the values `ψ⁽ⁿ⁾(1) = (−1)ⁿ⁺¹ n! ζ(n + 1)` and `ψ⁽ⁿ⁾(1/2) = (−1)ⁿ⁺¹ n! (2ⁿ⁺¹ − 1) ζ(n + 1)`
  for `n ≥ 1` (DLMF 5.15.2–5.15.3).

At `n = 0` the first two are Mathlib's `Complex.digamma_apply_add_one` and
`Complex.digamma_one_sub`. The reflection formula is obtained by differentiating
`Complex.digamma_one_sub` `n` times; the recurrence, the multiplication formula and the values
come from the series `Complex.hasSum_polygamma`: shifting it by one term, splitting it by the
residue of the summation index modulo `m`, and comparing it with the series of `ζ(n + 1)`.
The value at `1/2` then follows from the multiplication formula at `m = 2`.

The statements follow lean-DLMF (https://github.com/bjbraams/lean-DLMF), `DLMF/Gamma/Polygamma.lean`
(`polygamma_add_one`, `polygamma_reflection`, `polygamma_multiplication`, `polygamma_one`,
`polygamma_one_div_two`); the proofs are based on Tau Ceti's series of `ψ⁽ⁿ⁾`.

## Main results

* `Complex.polygamma_add_one`, `Complex.polygamma_add_nat`: the recurrence, and its iterate
  `ψ⁽ⁿ⁾(z + m) = ψ⁽ⁿ⁾(z) + (−1)ⁿ n! ∑_{k<m} (z + k)^(−n−1)`.
* `Complex.polygamma_one_sub`: the reflection formula.
* `Complex.polygamma_mul_nat`: the multiplication formula.
* `Complex.polygamma_one_and_half`: the values at `1` and `1/2`.

## References

* *NIST Digital Library of Mathematical Functions*, §5.15, equations 5.15.2–5.15.3 and
  5.15.5–5.15.7.
-/

public section

open Finset Filter Topology
open scoped Nat Real

namespace Complex

/-- **Recurrence of the polygamma functions**: off the poles,
`ψ⁽ⁿ⁾(z + 1) = ψ⁽ⁿ⁾(z) + (−1)ⁿ n! z^(−n−1)` (DLMF 5.15.5). -/
theorem polygamma_add_one (n : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    polygamma n (z + 1) = polygamma n z + (-1) ^ n * n.factorial * (z ^ (n + 1))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using digamma_apply_add_one z hz
  have hz1 : ∀ m : ℕ, z + 1 ≠ -m := fun m h => hz (m + 1) (by push_cast; linear_combination h)
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_polygamma hn hz)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at h
  rw [(hasSum_polygamma hn hz1).unique (by convert h using 3 with k; ring), div_eq_mul_inv]
  ring

/-- The recurrence of `ψ⁽ⁿ⁾` iterated: for `z ∉ {0, −1, −2, …}`,
`ψ⁽ⁿ⁾(z + m) = ψ⁽ⁿ⁾(z) + (−1)ⁿ n! ∑_{k<m} (z + k)^(−n−1)`. The case `n = 0` is
`Complex.digamma_apply_add_nat`. -/
theorem polygamma_add_nat (n : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) (m : ℕ) :
    polygamma n (z + m) =
      polygamma n z + ∑ k ∈ range m, (-1) ^ n * n ! / (z + k) ^ (n + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, polygamma_add_one n (TauCeti.add_natCast_ne_neg_natCast hz m),
      ih, sum_range_succ, add_assoc, div_eq_mul_inv]

/-- **Reflection formula of the polygamma functions**: off the integers,
`ψ⁽ⁿ⁾(1 − z) + (−1)ⁿ⁺¹ ψ⁽ⁿ⁾(z) = (−1)ⁿ π dⁿ/dzⁿ cot(πz)` (DLMF 5.15.6, with DLMF's `(−1)ⁿ⁻¹`
written `(−1)ⁿ⁺¹`). -/
theorem polygamma_one_sub (n : ℕ) {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    polygamma n (1 - z) + (-1) ^ (n + 1) * polygamma n z =
      (-1) ^ n * π * iteratedDeriv n (fun w => cot (π * w)) z := by
  have hz' : ∀ m : ℕ, z ≠ -m := fun m h => hz (-m) (by simpa using h)
  have hsin : sin (π * z) ≠ 0 := sin_ne_zero_iff.2 fun k hk =>
    hz k (mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) (by rw [hk]; ring))
  have hev : ∀ᶠ w in 𝓝 z, ∀ m : ℤ, w ≠ (m : ℂ) :=
    ((Continuous.continuousAt (f := fun w : ℂ => sin (π * w)) (by fun_prop)).eventually_ne
      hsin).mono fun w hw m hm => hw (by rw [hm, sin_eq_zero_iff]; exact ⟨m, mul_comm _ _⟩)
  have hcot : ContDiffAt ℂ n (fun w => cot (π * w)) z := by
    simp only [cot_eq_cos_div_sin]
    exact ContDiffAt.div (by fun_prop) (by fun_prop) hsin
  have heq : (fun w => digamma (1 - w)) =ᶠ[𝓝 z] fun w => digamma w + π * cot (π * w) :=
    hev.mono fun w hw => digamma_one_sub hw
  have h := heq.iteratedDeriv_eq n
  rw [iteratedDeriv_comp_const_sub, iteratedDeriv_fun_add (analyticAt_digamma hz').contDiffAt
    (contDiffAt_const.mul hcot), iteratedDeriv_const_mul _ hcot, ← polygamma_def] at h
  simp only [smul_eq_mul] at h
  have hs : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul]; simp
  linear_combination (-1 : ℂ) ^ n * h - polygamma n (1 - z) * hs

/-- **Multiplication formula of the polygamma functions**: for `n ≥ 1` and `mz` off the poles,
`ψ⁽ⁿ⁾(mz) = m^(−n−1) ∑_{k<m} ψ⁽ⁿ⁾(z + k/m)` (DLMF 5.15.7). -/
theorem polygamma_mul_nat {n m : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ∀ j : ℕ, (m : ℂ) * z ≠ -j) :
    polygamma n (m * z) =
      ((m : ℂ) ^ (n + 1))⁻¹ * ∑ k ∈ range m, polygamma n (z + k / m) := by
  -- `m ≠ 0`, since `m z` is not `0`
  have hm0 : (m : ℂ) ≠ 0 := fun h => hz 0 (by rw [h, zero_mul, Nat.cast_zero, neg_zero])
  have : NeZero m := ⟨Nat.cast_ne_zero.1 hm0⟩
  have hk : ∀ k : ℕ, ∀ l : ℕ, z + k / m ≠ -l := fun k l h => hz (l * m + k) (by
    rw [show (m : ℂ) * z = m * (z + k / m) - k by field_simp; ring, h]
    push_cast
    ring)
  have hterm : ∀ (l : ℕ) (k : Fin m), (-1) ^ (n + 1) * (n.factorial : ℂ) /
      (((l * m + k : ℕ) : ℂ) + m * z) ^ (n + 1) = ((m : ℂ) ^ (n + 1))⁻¹ *
        ((-1) ^ (n + 1) * (n.factorial : ℂ) / ((l : ℂ) + (z + (k : ℕ) / m)) ^ (n + 1)) := by
    intro l k
    rw [show ((l * m + k : ℕ) : ℂ) + m * z = m * (l + (z + (k : ℕ) / m)) by
      push_cast; field_simp; ring, mul_pow]
    field_simp
  have hparts := hasSum_sum (s := univ) fun (k : Fin m) _ =>
    (hasSum_polygamma hn (hk k)).mul_left ((m : ℂ) ^ (n + 1))⁻¹
  have hsum := HasSum.sum_fin_add_add_nat (hasSum_polygamma hn (z := m * z) hz) m
  rw [hsum.unique (by simpa only [hterm] using hparts), ← mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => polygamma n (z + k / m))]

/-- **Values of the polygamma functions at `1` and `1/2`**: for `n ≥ 1`,
`ψ⁽ⁿ⁾(1) = (−1)ⁿ⁺¹ n! ζ(n + 1)` and `ψ⁽ⁿ⁾(1/2) = (−1)ⁿ⁺¹ n! (2ⁿ⁺¹ − 1) ζ(n + 1)`
(DLMF 5.15.2–5.15.3). -/
theorem polygamma_one_and_half {n : ℕ} (hn : 1 ≤ n) :
    polygamma n 1 = (-1) ^ (n + 1) * n.factorial * riemannZeta (n + 1) ∧
      polygamma n (1 / 2) =
        (-1) ^ (n + 1) * n.factorial * (2 ^ (n + 1) - 1) * riemannZeta (n + 1) := by
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  -- The series at `1` is `(−1)ⁿ⁺¹ n!` times the series of `ζ(n + 1)`.
  have hζ : HasSum (fun k : ℕ => 1 / (k : ℂ) ^ (n + 1))
      (polygamma n 1 / ((-1) ^ (n + 1) * n.factorial)) := by
    rw [← hasSum_nat_add_iff' 1]
    convert (hasSum_polygamma hn (z := 1) (ne_neg_natCast_of_re_pos (by norm_num))).div_const
      ((-1) ^ (n + 1) * n.factorial) using 1
    · ext k
      push_cast
      field_simp
    · simp
  have h1 : polygamma n 1 = (-1) ^ (n + 1) * n.factorial * riemannZeta (n + 1) := by
    have := zeta_nat_eq_tsum_of_gt_one (k := n + 1) (by omega)
    push_cast at this
    rw [this, hζ.tsum_eq]
    field_simp
  refine ⟨h1, ?_⟩
  -- Specialize the multiplication formula to `m = 2`, `z = 1/2`.
  have h := polygamma_mul_nat (m := 2) hn (z := 1 / 2) (by
    norm_num
    exact ne_neg_natCast_of_re_pos (by norm_num))
  norm_num [Finset.sum_range_succ] at h
  rw [h1] at h
  field_simp at h
  linear_combination -h

end Complex
