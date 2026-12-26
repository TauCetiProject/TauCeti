/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Polynomials as combinations of shifted powers

Over a field of characteristic zero, the function `x ↦ P(x)` of a polynomial `P` of degree at
most `k` lies in the span of the shifted powers `x ↦ (y - x) ^ k`, `y ∈ K`.

## Main results

* `Polynomial.eval_mem_span_sub_pow`: the span statement.
-/

public section

open Finset Polynomial

namespace Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- A linear functional on functions `K → K` that vanishes on every shifted power
`x ↦ (y - x) ^ k` vanishes on the polynomial function `x ↦ P(x)` for every polynomial `P` of
degree at most `k`. -/
private theorem dual_eval_eq_zero_of_dual_sub_pow_eq_zero {k : ℕ} (Φ : (K → K) →ₗ[K] K)
    (hΦ : ∀ y : K, Φ (fun x ↦ (y - x) ^ k) = 0) {P : K[X]} (hP : P.natDegree ≤ k) :
    Φ (fun x ↦ P.eval x) = 0 := by
  -- The binomial expansion in `y` gives a polynomial in `y` that vanishes identically.
  set a : ℕ → K := fun m ↦ k.choose m * Φ (fun x ↦ (-x) ^ (k - m))
  have heval (y : K) : (∑ m ∈ range (k + 1), C (a m) * X ^ m).eval y = 0 := by
    have hexp : (fun x : K ↦ (y - x) ^ k) =
        ∑ m ∈ range (k + 1), (y ^ m * k.choose m) • fun x : K ↦ (-x) ^ (k - m) := by
      ext x
      simp only [sub_eq_add_neg y x, add_pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun m _ ↦ by ring
    rw [← hΦ y, hexp, map_sum, eval_finsetSum]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [map_smul, smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X, a]
    ring
  have hzero := Polynomial.funext (p := ∑ m ∈ range (k + 1), C (a m) * X ^ m) (q := 0)
    fun y ↦ by rw [heval, eval_zero]
  have ha (m : ℕ) (hm : m ≤ k) : Φ (fun x ↦ (-x) ^ (k - m)) = 0 := by
    have hc := congrArg (fun p : K[X] ↦ p.coeff m) hzero
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, sum_ite_eq, mem_range,
      Nat.lt_succ_iff.2 hm, ite_true, a] at hc
    exact (mul_eq_zero.1 hc).resolve_left (Nat.cast_ne_zero.2 (Nat.choose_pos hm).ne')
  have hmon (r : ℕ) (hr : r ≤ k) : Φ (fun x ↦ x ^ r) = 0 := by
    have h := ha (k - r) (Nat.sub_le k r)
    rw [Nat.sub_sub_self hr] at h
    have hfun : (fun x : K ↦ x ^ r) = (-1 : K) ^ r • fun x : K ↦ (-x) ^ r := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_pow, neg_one_mul, neg_neg]
    rw [hfun, map_smul, h, smul_zero]
  have hPfun : (fun x ↦ P.eval x) = ∑ r ∈ range (k + 1), P.coeff r • fun x : K ↦ x ^ r := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact eval_eq_sum_range' (Nat.lt_succ_of_le hP) x
  rw [hPfun, map_sum]
  exact sum_eq_zero fun r hr ↦ by
    rw [map_smul, hmon r (Nat.lt_succ_iff.1 (mem_range.1 hr)), smul_zero]

/-- Over a field of characteristic zero, the function `x ↦ P(x)` of a polynomial of degree at
most `k` is a finite linear combination of the shifted powers `x ↦ (y - x) ^ k`. -/
theorem eval_mem_span_sub_pow {k : ℕ} {P : K[X]} (hP : P.natDegree ≤ k) :
    (fun x ↦ P.eval x) ∈ Submodule.span K (Set.range fun (y x : K) ↦ (y - x) ^ k) := by
  by_contra h
  obtain ⟨Φ, hΦ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine hΦ (dual_eval_eq_zero_of_dual_sub_pow_eq_zero Φ (fun y ↦ ?_) hP)
  have hy : Φ (fun x ↦ (y - x) ^ k) ∈
      (Submodule.span K (Set.range fun (y x : K) ↦ (y - x) ^ k)).map Φ :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨y, rfl⟩)
  rwa [hmap, Submodule.mem_bot] at hy

end Polynomial
