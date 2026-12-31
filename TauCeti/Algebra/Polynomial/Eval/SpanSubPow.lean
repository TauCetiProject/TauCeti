/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import TauCeti.LinearAlgebra.PolynomialFamily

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

/-- Over a field of characteristic zero, the function `x ↦ P(x)` of a polynomial of degree at
most `k` is a finite linear combination of the shifted powers `x ↦ (y - x) ^ k`. -/
theorem eval_mem_span_sub_pow {k : ℕ} {P : K[X]} (hP : P.natDegree ≤ k) :
    (fun x ↦ P.eval x) ∈ Submodule.span K (Set.range fun (y x : K) ↦ (y - x) ^ k) := by
  let W := Submodule.span K (Set.range fun (y x : K) ↦ (y - x) ^ k)
  let u : ℕ → K → K := fun m ↦ (k.choose m : K) • fun x ↦ (-x) ^ (k - m)
  have hsum (y : K) : ∑ m ∈ range (k + 1), y ^ m • u m ∈ W := by
    refine Submodule.subset_span ⟨y, ?_⟩
    ext x
    simp only [sub_eq_add_neg y x, add_pow, Finset.sum_apply, u, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun m _ ↦ by ring
  have hinj : Function.Injective (fun i : Fin (k + 1) ↦ (i.val : K)) :=
    Nat.cast_injective.comp Fin.val_injective
  have hPfun : (fun x ↦ P.eval x) = ∑ r ∈ range (k + 1), P.coeff r • fun x : K ↦ x ^ r := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact eval_eq_sum_range' (Nat.lt_succ_of_le hP) x
  rw [hPfun]
  refine W.sum_mem fun r hr ↦ W.smul_mem _ ?_
  have h := TauCeti.mem_of_forall_sum_range_pow_smul_mem W hinj (u := u)
    (fun i ↦ hsum i.val) (Nat.lt_succ_of_le (Nat.sub_le k r))
  have hc : (k.choose (k - r) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.sub_le k r)).ne'
  simp only [u, W.smul_mem_iff hc, Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.1 hr))] at h
  simpa only [Pi.smul_def, smul_eq_mul, ← mul_pow, neg_one_mul, neg_neg] using
    W.smul_mem ((-1 : K) ^ r) h

end Polynomial
