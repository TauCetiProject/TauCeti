/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import TauCeti.Algebra.Polynomial.Quasipolynomial.Basic
import TauCeti.Data.ZMod.Pow
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Quasipolynomials and roots of unity

Let `K` be a field in which `N` is invertible and `X ^ N - 1` splits. This file shows that the
quasipolynomials of quasiperiod `N` over `K` are the functions `n ↦ ∑ γ, p γ (n) * γ ^ n`, where `γ`
runs over the `N`-th roots of unity in `K` and the `p γ` are polynomials. The constituents have
degree at most `d` for some choice of them if and only if the `p γ` have degree at most `d` for some
choice of them.

Either family gives the other by a discrete Fourier transform: the constituent at the residue class
of `n` can be taken to be `∑ γ, γ ^ n • p γ`, and `p γ` to be the mean over the residue classes `a`
of `γ ^ (-a)` times the constituent at `a`. For instance, over `ℚ` the constituents of
`n ↦ ⌊n / 2⌋` are `X / 2` and `(X - 1) / 2`, and `⌊n / 2⌋ = (n / 2 - 1 / 4) + (1 / 4) * (-1) ^ n`.

Both hypotheses are needed. Over `ℚ` the function with values `1, 0, 0, 1, 0, 0, …` has quasiperiod
`3`, but the only cube root of unity in `ℚ` is `1`. Over a field with two elements the function with
values `1, 0, 0, 0, 1, 0, 0, 0, …` has quasiperiod `4`, and `X ^ 4 - 1 = (X - 1) ^ 4` splits, but
`1` is the only fourth root of unity, and polynomial functions on `ℤ` have period `2`.

## Main results

* `TauCeti.exists_constituent_mem_iff_exists_eq_sum_eval_mul_zpow`: the equivalence for functions on
  `ℤ`, with the constituents and the `p γ` in a given subspace of `K[X]`.
* `TauCeti.exists_quasipolynomial_iff_exists_eq_sum_eval_mul_zpow`: the equivalence for functions on
  `ℤ`, with a bound on the degrees.
* `TauCeti.exists_quasipolynomial_natCast_iff_exists_eq_sum_eval_mul_pow`: the same for sequences
  on `ℕ`.
* `TauCeti.mem_quasipolynomials_iff_exists_eq_sum_eval_mul_zpow`: the quasipolynomials of
  quasiperiod `N`, without a bound on the degrees.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Proposition 4.4.1,
  p. 546 of the author's version, which treats complex-valued sequences on `ℕ`.
* C. Defant / Axiom Math, *Enumerative Combinatorics in Lean 4*,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/RationalSeries/Quasipolynomial.lean`. The sequence form is adapted from
  the equivalence (i) ⇔ (iii) in `tfae_isQuasipolynomial_mk_mul_eq_sum_nthRoots` there, over `ℂ` and
  without a bound on the degrees; the constituents of an exponential sum are the ones in its proof.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {K : Type*} [Field K] {N : ℕ}

/-- **Constituents and roots of unity**: let `N` be nonzero in the field `K`, let `X ^ N - 1` split
over `K`, and let `M` be a subspace of `K[X]`, for instance the polynomials of degree less than `k`.
A function on `ℤ` is a quasipolynomial of quasiperiod `N` with constituents in `M` if and only if it
is `n ↦ ∑ γ, p γ (n) * γ ^ n`, the sum over the `N`-th roots of unity `γ`, for polynomials `p γ` in
`M`. -/
theorem exists_constituent_mem_iff_exists_eq_sum_eval_mul_zpow (hN : (N : K) ≠ 0)
    (hK : (X ^ N - 1 : K[X]).Splits) (g : ℤ → K) (M : Submodule K K[X]) :
    (∃ c : ZMod N → K[X], (∀ a, c a ∈ M) ∧ ∀ n : ℤ, g n = (c n).eval (n : K)) ↔
      ∃ p : K → K[X], (∀ γ ∈ nthRootsFinset N (1 : K), p γ ∈ M) ∧
        ∀ n : ℤ, g n = ∑ γ ∈ nthRootsFinset N (1 : K), (p γ).eval (n : K) * γ ^ n := by
  have : NeZero (N : K) := ⟨hN⟩
  have : NeZero N := .of_neZero_natCast K
  -- a power of an `N`-th root of unity only depends on the exponent modulo `N`
  have hpow {γ : K} (hγ : γ ∈ nthRootsFinset N (1 : K)) (n : ℤ) :
      γ ^ n = γ ^ (n : ZMod N).val :=
    (pow_val_intCast ((mem_nthRootsFinset (NeZero.pos N) 1).1 hγ) n).symm
  constructor
  · rintro ⟨c, hc, hg⟩
    obtain ⟨ζ, hζ⟩ := IsPrimitiveRoot.exists_iff_splits_X_pow_sub_one.2 hK
    let b (γ : K) (a : ZMod N) : K := (N : K)⁻¹ * γ⁻¹ ^ a.val
    refine ⟨fun γ ↦ ∑ a, b γ a • c a, fun γ _ ↦ sum_mem fun a _ ↦ M.smul_mem _ (hc a),
      fun n ↦ ?_⟩
    -- orthogonality of the characters `n ↦ γ ^ n` of `ZMod N`
    have horth (a : ZMod N) : ∑ γ ∈ nthRootsFinset N (1 : K), b γ a * γ ^ n =
        if (n : ZMod N) = a then 1 else 0 := by
      have h := hζ.sum_nthRootsFinset_inv_pow_mul_pow_eq (ZMod.val_lt a) (ZMod.val_lt (n : ZMod N))
      simp only [(ZMod.val_injective N).eq_iff] at h
      calc _ = (N : K)⁻¹ * ∑ γ ∈ nthRootsFinset N (1 : K), γ⁻¹ ^ a.val * γ ^ (n : ZMod N).val := by
            rw [mul_sum]
            exact sum_congr rfl fun γ hγ ↦ by rw [hpow hγ, mul_assoc]
        _ = _ := by rw [h, mul_ite, inv_mul_cancel₀ hN, mul_zero]
    calc g n = ∑ a, (c a).eval (n : K) * ∑ γ ∈ nthRootsFinset N (1 : K), b γ a * γ ^ n := by
          simp [horth, hg]
      _ = ∑ γ ∈ nthRootsFinset N (1 : K), (∑ a, b γ a • c a).eval (n : K) * γ ^ n := by
          simp only [eval_finsetSum, eval_smul, smul_eq_mul, mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun γ _ ↦ sum_congr rfl fun a _ ↦ by ring
  · rintro ⟨p, hp, hg⟩
    refine ⟨fun a ↦ ∑ γ ∈ nthRootsFinset N (1 : K), γ ^ a.val • p γ,
      fun a ↦ sum_mem fun γ hγ ↦ M.smul_mem _ (hp γ hγ), fun n ↦ ?_⟩
    rw [hg, eval_finsetSum]
    exact sum_congr rfl fun γ hγ ↦ by rw [hpow hγ, eval_smul, smul_eq_mul, mul_comm]

/-- **Quasipolynomials on `ℤ` by roots of unity**: over a field in which `N` is nonzero and
`X ^ N - 1` splits, a function on `ℤ` is a quasipolynomial of quasiperiod `N` with constituents of
degree at most `d` if and only if it is `n ↦ ∑ γ, p γ (n) * γ ^ n`, the sum over the `N`-th roots of
unity `γ`, for polynomials `p γ` of degree at most `d`. -/
theorem exists_quasipolynomial_iff_exists_eq_sum_eval_mul_zpow (hN : (N : K) ≠ 0)
    (hK : (X ^ N - 1 : K[X]).Splits) (g : ℤ → K) (d : ℕ) :
    (∃ c : ZMod N → K[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℤ, g n = (c n).eval (n : K)) ↔
      ∃ p : K → K[X], (∀ γ ∈ nthRootsFinset N (1 : K), (p γ).natDegree ≤ d) ∧
        ∀ n : ℤ, g n = ∑ γ ∈ nthRootsFinset N (1 : K), (p γ).eval (n : K) * γ ^ n := by
  simpa only [mem_degreeLE, ← natDegree_le_iff_degree_le] using
    exists_constituent_mem_iff_exists_eq_sum_eval_mul_zpow hN hK g (degreeLE K d)

/-- **Quasipolynomials on `ℕ` by roots of unity**: over a field in which `N` is nonzero and
`X ^ N - 1` splits, a sequence agrees at every `n ≥ 0` with a quasipolynomial of quasiperiod `N`
with constituents of degree at most `d` if and only if it is `n ↦ ∑ γ, p γ (n) * γ ^ n`, the sum
over the `N`-th roots of unity `γ`, for polynomials `p γ` of degree at most `d`. -/
theorem exists_quasipolynomial_natCast_iff_exists_eq_sum_eval_mul_pow (hN : (N : K) ≠ 0)
    (hK : (X ^ N - 1 : K[X]).Splits) (f : ℕ → K) (d : ℕ) :
    (∃ c : ZMod N → K[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℕ, f n = (c n).eval (n : K)) ↔
      ∃ p : K → K[X], (∀ γ ∈ nthRootsFinset N (1 : K), (p γ).natDegree ≤ d) ∧
        ∀ n : ℕ, f n = ∑ γ ∈ nthRootsFinset N (1 : K), (p γ).eval (n : K) * γ ^ n := by
  constructor
  · rintro ⟨c, hc, hf⟩
    obtain ⟨p, hp, h⟩ := (exists_quasipolynomial_iff_exists_eq_sum_eval_mul_zpow hN hK
      (fun n ↦ (c n).eval (n : K)) d).1 ⟨c, hc, fun _ ↦ rfl⟩
    exact ⟨p, hp, fun n ↦ by simpa [hf] using h n⟩
  · rintro ⟨p, hp, hf⟩
    obtain ⟨c, hc, h⟩ := (exists_quasipolynomial_iff_exists_eq_sum_eval_mul_zpow hN hK
      (fun n ↦ ∑ γ ∈ nthRootsFinset N (1 : K), (p γ).eval (n : K) * γ ^ n) d).2
        ⟨p, hp, fun _ ↦ rfl⟩
    exact ⟨c, hc, fun n ↦ by simpa [hf] using h n⟩

/-- Over a field in which `N` is nonzero and `X ^ N - 1` splits, the quasipolynomials of quasiperiod
`N` are the functions `n ↦ ∑ γ, p γ (n) * γ ^ n` with polynomials `p γ`, the sum over the `N`-th
roots of unity `γ`. -/
theorem mem_quasipolynomials_iff_exists_eq_sum_eval_mul_zpow (hN : (N : K) ≠ 0)
    (hK : (X ^ N - 1 : K[X]).Splits) {g : ℤ → K} :
    g ∈ quasipolynomials K N ↔ ∃ p : K → K[X],
      ∀ n : ℤ, g n = ∑ γ ∈ nthRootsFinset N (1 : K), (p γ).eval (n : K) * γ ^ n := by
  simpa [mem_quasipolynomials_iff] using
    exists_constituent_mem_iff_exists_eq_sum_eval_mul_zpow hN hK g ⊤

end TauCeti
