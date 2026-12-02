/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Algebra.Ring.Commutator.Binomial

/-!
# Normal ordering in the Weyl algebra

`TauCeti.Algebra.WeylAlgebra.pow_mul_pow_eq_sum_smul_of_mul_eq_add` expands `d ^ n * x ^ m`
with all powers of `x` on the left when `d * x` and `x * d` differ by a scalar.
The coefficients are products of binomial coefficients and descending factorials.

## References

* Kedlaya, *Fourier transforms and p-adic Weil II*, Lemma 4.1.2.
-/

public section

namespace TauCeti.Algebra.WeylAlgebra

open Finset

/-- Normal ordering for powers with the Weyl relation `d * x = x * d + c • 1`.
The coefficient at `i` is `n.choose i * m.descFactorial i` times the scalar `c ^ i`;
the natural factor is also `n.choose i * m.choose i * i.factorial`.
Taking `c = π⁻¹` gives Kedlaya’s formula, without a condition on the powers of `π`. -/
theorem pow_mul_pow_eq_sum_smul_of_mul_eq_add {K A : Type*}
    [CommSemiring K] [Semiring A] [Algebra K A]
    {d x : A} {c : K} (h : d * x = x * d + c • 1) (n m : ℕ) :
    d ^ n * x ^ m = ∑ i ∈ range (min n m + 1),
      (n.choose i * m.descFactorial i) • (c ^ i • (x ^ (m - i) * d ^ (n - i))) := by
  have hc : Commute (algebraMap K A c) x := Algebra.commutes c x
  have hrel : d * x = x * d + algebraMap K A c := by
    simpa only [Algebra.smul_def, mul_one] using h
  have hpow (k : ℕ) : d * x ^ k = x ^ k * d + k • (c • x ^ (k - 1)) := by
    rw [Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq hrel hc.symm k,
      ← (Algebra.commutes c _), ← Algebra.smul_def]
  let f (i : ℕ) : A := m.descFactorial i • (c ^ i • x ^ (m - i))
  have step (i : ℕ) : d * f i = f i * d + f (i + 1) := by
    simp only [f, mul_smul_comm, hpow, smul_add, smul_mul_assoc]
    congr 1
    -- Advance the descending factorial and the scalar power separately.
    rw [Nat.descFactorial_succ, Nat.mul_comm (m - i), mul_smul]
    rw [← Nat.sub_sub, pow_succ, mul_smul, smul_comm (c ^ i) (m - i)]
  have hf : f 0 = x ^ m := by simp [f]
  rw [← hf, Associative.pow_mul_eq_sum_of_mul_eq_add step,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ n.choose i • (f i * d ^ j))]
  simp only [f, smul_mul_assoc, ← mul_smul]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ (min_le_left n m))) fun i hi hmin ↦ ?_
  simp only [mem_range, Nat.lt_succ_iff] at hi hmin
  have hm : m < i := lt_of_not_ge fun hmi ↦ hmin (le_min hi hmi)
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm, Nat.mul_zero, zero_smul]

end TauCeti.Algebra.WeylAlgebra
