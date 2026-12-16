/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Combinatorics.Enumerative.Eulerian
import TauCeti.Algebra.Group.ForwardDiff

/-!
# Stirling numbers of the second kind from Eulerian numbers

Let `A(n, k)` be the number of permutations of `n` elements with `k` descents
(`TauCeti.eulerianNumber`) and `S(n, m)` the Stirling number of the second kind
(`Nat.stirlingSecond`). Then `m! S(n, m) = ∑ₖ A(n, k) (k choose n - m)` for `m ≤ n`.

The proof takes the `m`-th forward difference at `0` of Worpitzky's identity
`xⁿ = ∑ₖ A(n, k) (x + k choose n)` (`TauCeti.pow_eq_sum_eulerianNumber_mul_choose`). On the left
it is `m! S(n, m)` (`TauCeti.fwdDiff_iter_pow_apply_zero`); on the right, differences lower the
lower index of a binomial coefficient.

## Main result

* `TauCeti.factorial_mul_stirlingSecond_eq_sum_eulerianNumber`:
  `m! S(n, m) = ∑ₖ A(n, k) (k choose n - m)` for `m ≤ n`.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, second edition,
  Addison-Wesley, 1994, (6.39), p. 269.
* B. Braams, `lean-COMB`, file `COMB/Stirling/Eulerian.lean`,
  <https://github.com/bjbraams/lean-COMB>, which proves the identity for its own definition of the
  Eulerian numbers, by comparing coordinates of polynomials.
-/

public section

open Finset fwdDiff

namespace TauCeti

/-- **Stirling numbers from Eulerian numbers** (Graham–Knuth–Patashnik, (6.39)): for `m ≤ n`,
`m! S(n, m) = ∑ₖ A(n, k) (k choose n - m)`. -/
theorem factorial_mul_stirlingSecond_eq_sum_eulerianNumber {n m : ℕ} (hmn : m ≤ n) :
    m.factorial * Nat.stirlingSecond n m =
      ∑ k ∈ range (n + 1), eulerianNumber n k * k.choose (n - m) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_sub_cancel_left]
  -- The `m`-th difference at `0` of the power function, on `ℕ` and on `ℤ`.
  have hpow : Δ_[1]^[m] (fun x : ℕ ↦ (x : ℤ) ^ (m + j)) 0 =
      m.factorial * Nat.stirlingSecond (m + j) m := by
    rw [← fwdDiff_iter_pow_apply_zero, fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    simp
  have hchoose (k : ℕ) : Δ_[1]^[m] (fun x : ℕ ↦ ((x + k).choose (m + j) : ℤ)) 0 = k.choose j := by
    rw [fwdDiff_iter_comp_add 1 (fun x : ℕ ↦ (x.choose (m + j) : ℤ)), fwdDiff_iter_choose,
      zero_add]
  have hworpitzky : (fun x : ℕ ↦ (x : ℤ) ^ (m + j)) = ∑ k ∈ range (m + j + 1),
      (eulerianNumber (m + j) k : ℤ) • fun x : ℕ ↦ ((x + k).choose (m + j) : ℤ) := by
    ext x
    simpa using congrArg (Nat.cast : ℕ → ℤ) (pow_eq_sum_eulerianNumber_mul_choose (m + j) x)
  rw [hworpitzky, fwdDiff_iter_finsetSum, Finset.sum_apply] at hpow
  simp only [fwdDiff_iter_const_smul, Pi.smul_apply, hchoose, smul_eq_mul] at hpow
  exact_mod_cast hpow.symm

end TauCeti
