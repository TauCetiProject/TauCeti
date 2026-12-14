/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Complex.TwoPiI
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Real Tate lines in the complex numbers

The real Tate line of weight `k` is `(2πi)^k ℝ`, regarded as a real submodule of `ℂ`.
Membership is equivalent to the corresponding signed conjugation equation.

Two consecutive real Tate lines are complementary: `ℂ = ℝ(k) ⊕ ℝ(k + 1)`. The projection onto
`ℝ(k)` along `ℝ(k + 1)` is `P_k(z) = (z + (-1)^k conj z) / 2`, which is also
`Re (z / (2πi)^k) (2πi)^k`. It identifies the quotient `ℂ / ℝ(k + 1)` with `ℝ(k)`; for `k = n - 1`
this is the projection `P_{n-1} : ℂ / ℝ(n) ≃ ℝ(n - 1)` through which Burgos identifies the real
Deligne cohomology of a complex point in weight `n` with `ℝ(n - 1)` (Burgos, Example 10.4).
Complex conjugation preserves every real Tate line and so acts on these quotients, compatibly
with the identification.

## Main results

* `Complex.isCompl_realTateLine_succ`: `ℝ(k)` and `ℝ(k + 1)` are complementary.
* `Complex.projection_realTateLine_succ_apply`: the projection onto `ℝ(k)` along `ℝ(k + 1)` is
  `z ↦ (z + (-1)^k conj z) / 2`, and `Complex.projection_realTateLine_succ_apply_eq_re_mul` writes
  it as `Re (z / (2πi)^k) (2πi)^k`.
* `Complex.coe_quotientEquivOfIsCompl_realTateLine_succ_mk`: the induced identification of
  `ℂ / ℝ(k + 1)` with `ℝ(k)` sends the class of `z` to `(z + (-1)^k conj z) / 2`.
* `Complex.coe_quotientEquivOfIsCompl_realTateLine_succ_realTateLineQuotientConj`: the
  identification commutes with complex conjugation.
* `Complex.mk_intCast_mul_two_pi_I_pow_eq_zero`: the image of `ℤ(k) = (2πi)^k ℤ` in
  `ℂ / ℝ(k)` is zero.

## References

* J. I. Burgos Gil, *The regulators of Beilinson and Borel*, CRM Monograph Series 15, American
  Mathematical Society, 2002, Examples 10.4 and 10.5.
-/

public section

noncomputable section

open ComplexConjugate

namespace Complex

/-- The real Tate line `(2πi)^k ℝ` in the complex numbers. -/
def realTateLine (k : ℕ) : Submodule ℝ ℂ :=
  Submodule.span ℝ {((2 * Real.pi * I : ℂ) ^ k)}

/-- Membership in the real Tate line means being a real multiple of `(2πi)^k`. -/
@[simp]
theorem mem_realTateLine_iff (k : ℕ) (z : ℂ) :
    z ∈ realTateLine k ↔ ∃ r : ℝ, z = (r : ℂ) * (2 * Real.pi * I : ℂ) ^ k := by
  simp only [realTateLine, Submodule.mem_span_singleton, real_smul, eq_comm]

/-- Signed conjugation characterizes the real Tate line. -/
theorem mem_realTateLine_iff_conj_eq (k : ℕ) (z : ℂ) :
    z ∈ realTateLine k ↔ conj z = (-1 : ℂ) ^ k * z := by
  rw [mem_realTateLine_iff]
  constructor
  · rintro ⟨r, rfl⟩
    rw [map_mul, conj_ofReal, conj_two_pi_I_pow]
    exact mul_left_comm _ _ _
  · intro hz
    have ht : (2 * Real.pi * I : ℂ) ^ k ≠ 0 := pow_ne_zero k two_pi_I_ne_zero
    have hreal : conj (z / (2 * Real.pi * I : ℂ) ^ k) =
        z / (2 * Real.pi * I : ℂ) ^ k := by
      rw [map_div₀, hz, conj_two_pi_I_pow]
      exact mul_div_mul_left z _ (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
    refine ⟨(z / (2 * Real.pi * I : ℂ) ^ k).re, ?_⟩
    rw [conj_eq_iff_re.mp hreal, div_mul_cancel₀ _ ht]

/-- Complex conjugation preserves each real Tate line. -/
theorem conj_mem_realTateLine {k : ℕ} {z : ℂ} (hz : z ∈ realTateLine k) :
    conj z ∈ realTateLine k := by
  rw [mem_realTateLine_iff_conj_eq] at hz ⊢
  rw [conj_conj, hz, ← mul_assoc, ← mul_pow]
  simp

/-- The integral Tate line `ℤ(k) = (2πi)^k ℤ` lies in the real Tate line `ℝ(k)`. -/
theorem intCast_mul_two_pi_I_pow_mem_realTateLine (m : ℤ) (k : ℕ) :
    (m : ℂ) * (2 * Real.pi * I) ^ k ∈ realTateLine k :=
  (mem_realTateLine_iff k _).mpr ⟨m, by push_cast; rfl⟩

private theorem neg_one_pow_mul_self (k : ℕ) : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
  rw [← mul_pow]
  simp

private theorem add_conj_div_two_mem (k : ℕ) (z : ℂ) :
    (z + (-1) ^ k * conj z) / 2 ∈ realTateLine k := by
  rw [mem_realTateLine_iff_conj_eq]
  simp only [map_div₀, map_add, map_mul, map_pow, map_neg, map_one, conj_conj, map_ofNat]
  linear_combination (-(conj z / 2)) * neg_one_pow_mul_self k

private theorem sub_conj_div_two_mem (k : ℕ) (z : ℂ) :
    (z - (-1) ^ k * conj z) / 2 ∈ realTateLine (k + 1) := by
  rw [mem_realTateLine_iff_conj_eq]
  simp only [map_div₀, map_sub, map_mul, map_pow, map_neg, map_one, conj_conj, map_ofNat]
  linear_combination (-(conj z / 2)) * neg_one_pow_mul_self k

/-- Two consecutive real Tate lines are complementary: `ℂ = ℝ(k) ⊕ ℝ(k + 1)`. -/
theorem isCompl_realTateLine_succ (k : ℕ) : IsCompl (realTateLine k) (realTateLine (k + 1)) := by
  refine ⟨Submodule.disjoint_def.mpr fun z hk hk₁ ↦ ?_,
    Submodule.codisjoint_iff_exists_add_eq.mpr fun z ↦
      ⟨_, _, add_conj_div_two_mem k z, sub_conj_div_two_mem k z, by ring⟩⟩
  rw [mem_realTateLine_iff_conj_eq] at hk hk₁
  rw [hk, pow_succ] at hk₁
  have h2 : (2 : ℂ) * ((-1) ^ k * z) = 0 := by linear_combination hk₁
  simpa using h2

/-- The projection of `ℂ` onto `ℝ(k)` along `ℝ(k + 1)` is `z ↦ (z + (-1)^k conj z) / 2`. -/
@[simp]
theorem projection_realTateLine_succ_apply (k : ℕ) (z : ℂ) :
    (realTateLine k).projection (realTateLine (k + 1)) (isCompl_realTateLine_succ k) z =
      (z + (-1) ^ k * conj z) / 2 := by
  have hz : z = (z + (-1) ^ k * conj z) / 2 + (z - (-1) ^ k * conj z) / 2 := by ring
  rw [hz, map_add, Submodule.projection_apply_of_mem_left _ (add_conj_div_two_mem k _),
    (Submodule.projection_apply_eq_zero_iff _).mpr (sub_conj_div_two_mem k _), add_zero, ← hz]

/-- The projection of `ℂ` onto `ℝ(k)` along `ℝ(k + 1)` keeps the real part of the coordinate
`z / (2πi)^k`: it is `z ↦ Re (z / (2πi)^k) (2πi)^k`. -/
theorem projection_realTateLine_succ_apply_eq_re_mul (k : ℕ) (z : ℂ) :
    (realTateLine k).projection (realTateLine (k + 1)) (isCompl_realTateLine_succ k) z =
      ((z / (2 * Real.pi * I) ^ k).re : ℂ) * (2 * Real.pi * I) ^ k := by
  have ht : (2 * Real.pi * I : ℂ) ^ k ≠ 0 := pow_ne_zero k two_pi_I_ne_zero
  rw [projection_realTateLine_succ_apply, re_eq_add_conj, map_div₀, conj_two_pi_I_pow]
  field_simp
  linear_combination conj z * neg_one_pow_mul_self k

/-- The identification of `ℂ / ℝ(k + 1)` with `ℝ(k)` sends the class of `z` to
`(z + (-1)^k conj z) / 2`, independently of the representative `z`. -/
theorem coe_quotientEquivOfIsCompl_realTateLine_succ_mk (k : ℕ) (z : ℂ) :
    ((realTateLine (k + 1)).quotientEquivOfIsCompl (realTateLine k)
        (isCompl_realTateLine_succ k).symm (Submodule.Quotient.mk z) : ℂ) =
      (z + (-1) ^ k * conj z) / 2 := by
  simp [projection_realTateLine_succ_apply]

/-- Complex conjugation on the quotient of `ℂ` by the real Tate line `ℝ(k)`. -/
def realTateLineQuotientConj (k : ℕ) : (ℂ ⧸ realTateLine k) →ₗ[ℝ] ℂ ⧸ realTateLine k :=
  (realTateLine k).mapQ (realTateLine k) conjAe.toLinearMap fun _ ↦ conj_mem_realTateLine

@[simp]
theorem realTateLineQuotientConj_mk (k : ℕ) (z : ℂ) :
    realTateLineQuotientConj k (Submodule.Quotient.mk z) = Submodule.Quotient.mk (conj z) :=
  (rfl)

/-- Complex conjugation on `ℂ / ℝ(k)` is an involution. -/
@[simp]
theorem realTateLineQuotientConj_realTateLineQuotientConj (k : ℕ) (x : ℂ ⧸ realTateLine k) :
    realTateLineQuotientConj k (realTateLineQuotientConj k x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | H z => simp

/-- The image of `ℤ(k) = (2πi)^k ℤ` in `ℂ / ℝ(k)` is zero. -/
@[simp]
theorem mk_intCast_mul_two_pi_I_pow_eq_zero (m : ℤ) (k : ℕ) :
    (Submodule.Quotient.mk ((m : ℂ) * (2 * Real.pi * I) ^ k) : ℂ ⧸ realTateLine k) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (intCast_mul_two_pi_I_pow_mem_realTateLine m k)

/-- The identification of `ℂ / ℝ(k + 1)` with `ℝ(k)` commutes with complex conjugation. -/
theorem coe_quotientEquivOfIsCompl_realTateLine_succ_realTateLineQuotientConj (k : ℕ)
    (x : ℂ ⧸ realTateLine (k + 1)) :
    ((realTateLine (k + 1)).quotientEquivOfIsCompl (realTateLine k)
        (isCompl_realTateLine_succ k).symm (realTateLineQuotientConj (k + 1) x) : ℂ) =
      conj ((realTateLine (k + 1)).quotientEquivOfIsCompl (realTateLine k)
        (isCompl_realTateLine_succ k).symm x : ℂ) := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    simp only [realTateLineQuotientConj_mk, coe_quotientEquivOfIsCompl_realTateLine_succ_mk,
      conj_conj, map_div₀, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]

end Complex
