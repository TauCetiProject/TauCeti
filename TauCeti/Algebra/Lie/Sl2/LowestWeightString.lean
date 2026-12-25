/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.WeightString

/-!
# The string of a lowest weight vector of integral weight

Let `h, e, f` be an `sl₂`-triple in a Lie algebra `L`, and let `u` be a vector of a representation
`M` of `L` with `f u = 0`, of integral weight. This file describes the string `u, e u, e² u, …` in
terms of integers and rational numbers instead of elements of the coefficient ring. The vector `u`
may be zero, and `M` need not be finite-dimensional.

## Main results

* `IsSl2Triple.lie_f_pow_succ_toEnd_e_zsmul`: the string coefficients as integers.
* `IsSl2Triple.pow_toEnd_e_apply_eq_zero`: if `u` has weight `-n` and some power of `e` kills `u`,
  then `eⁿ⁺¹ u = 0`.
* `IsSl2Triple.pow_toEnd_neg_f_inv_factorial_smul_pow_toEnd_e`: the action of `(-f)ʲ` on the divided
  string `eᵏ u / k!` in a rational representation.

## References

* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  §7.2.
-/

public section

open LieModule Module.End

namespace IsSl2Triple

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {h e f : L} {n : ℕ} {u : M}

/-- If `u` has integral weight `c` and `f u = 0`, then
`f eᵏ⁺¹ u = (k + 1) (-c - k) eᵏ u`, with an integer coefficient. -/
theorem lie_f_pow_succ_toEnd_e_zsmul (t : IsSl2Triple h e f) {c : ℤ}
    (hh : ⁅h, u⁆ = c • u) (hf : ⁅f, u⁆ = 0) (k : ℕ) :
    ⁅f, (toEnd K L M e ^ (k + 1)) u⁆ = (((k : ℤ) + 1) * (-c - k)) • (toEnd K L M e ^ k) u := by
  rw [t.lie_f_pow_succ_toEnd_e (R := K) (μ := (c : K)) (by rw [hh, Int.cast_smul_eq_zsmul]) hf k,
    ← Int.cast_smul_eq_zsmul K]
  congr 1
  push_cast
  ring

variable (K) in
/-- **The end of a weight string.** Let `M` be a representation without additive torsion. If `u` has
weight `-n`, `f u = 0` and some power of `e` kills `u`, then `eⁿ⁺¹ u = 0`. -/
theorem pow_toEnd_e_apply_eq_zero [HasUniqueDiv M] (t : IsSl2Triple h e f)
    (he : ∃ k, (toEnd K L M e ^ k) u = 0) (hh : ⁅h, u⁆ = -(n • u)) (hf : ⁅f, u⁆ = 0) :
    (toEnd K L M e ^ (n + 1)) u = 0 := by
  have hh' : ⁅h, u⁆ = (-n : ℤ) • u := by rw [hh, neg_smul, natCast_zsmul]
  by_contra hz
  -- Otherwise `eⁿ⁺¹ u` is primitive of negative weight for the triple `-h, f, e` over `ℤ`.
  have hP : t.symm.HasPrimitiveVectorWith ((toEnd K L M e ^ (n + 1)) u) (-(n + 2 : ℤ)) :=
    { ne_zero := hz
      lie_h := by
        rw [neg_lie, t.lie_h_pow_toEnd_e (R := K) (μ := (-n : K))
          (by rw [hh, neg_smul, Nat.cast_smul_eq_nsmul]), ← Int.cast_smul_eq_zsmul K, ← neg_smul]
        congr 1
        push_cast
        ring
      lie_e := by rw [t.lie_f_pow_succ_toEnd_e_zsmul hh' hf]; simp }
  have hpow (k : ℕ) (x : M) : (toEnd ℤ L M e ^ k) x = (toEnd K L M e ^ k) x := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, toEnd_apply_apply,
        toEnd_apply_apply]
  obtain ⟨k, hk⟩ := he
  have hk' : (toEnd ℤ L M e ^ k) ((toEnd K L M e ^ (n + 1)) u) = 0 := by
    rw [hpow, ← mul_apply_eq_comp, ← pow_add, add_comm, pow_add, mul_apply_eq_comp, hk, map_zero]
  obtain ⟨m, hm⟩ := hP.exists_nat_of_pow_toEnd_f_eq_zero hk'
  omega

/-- Let `M` be a rational representation. If `u` has weight `-n` and `f u = 0`, then for `m ≤ n` the
operator `(-f)ʲ` sends `eᵐ⁺ʲ u / (m + j)!` to `(-1)ʲ (n - m) (n - m - 1) ⋯ (n - m - j + 1)` times
`eᵐ u / m!`. -/
theorem pow_toEnd_neg_f_inv_factorial_smul_pow_toEnd_e [Module ℚ M] (t : IsSl2Triple h e f)
    (hh : ⁅h, u⁆ = -(n • u)) (hf : ⁅f, u⁆ = 0) {m : ℕ} (hmn : m ≤ n) (j : ℕ) :
    (toEnd K L M (-f) ^ j) (((m + j).factorial : ℚ)⁻¹ • (toEnd K L M e ^ (m + j)) u) =
      ((-1 : ℚ) ^ j * (n - m).descFactorial j) •
        ((m.factorial : ℚ)⁻¹ • (toEnd K L M e ^ m) u) := by
  have hh' : ⁅h, u⁆ = (-n : ℤ) • u := by rw [hh, neg_smul, natCast_zsmul]
  induction j with
  | zero => simp
  | succ j ih =>
    have hstring := t.lie_f_pow_succ_toEnd_e_zsmul (K := K) hh' hf (m + j)
    have hlow : toEnd K L M (-f)
        (((m + j + 1).factorial : ℚ)⁻¹ • (toEnd K L M e ^ (m + j + 1)) u) =
        ((m + j : ℚ) - n) • (((m + j).factorial : ℚ)⁻¹ • (toEnd K L M e ^ (m + j)) u) := by
      rw [← Int.cast_smul_eq_zsmul ℚ] at hstring
      simp only [map_rat_smul, toEnd_apply_apply, neg_lie, hstring, ← neg_smul, smul_smul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have hcoeff : ((m + j : ℚ) - n) * (n - m).descFactorial j =
        -(n - m).descFactorial (j + 1) := by
      rcases le_or_gt j (n - m) with hj | hj
      · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hj, Nat.cast_sub hmn]
        ring
      · simp [Nat.descFactorial_eq_zero_iff_lt.2 hj]
    rw [← add_assoc, pow_succ, mul_apply_eq_comp, hlow, map_rat_smul, ih, smul_smul]
    congr 1
    rw [mul_left_comm, hcoeff]
    ring

end IsSl2Triple
