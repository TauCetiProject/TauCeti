/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Nat
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Asymptotic power expansions with values in a normed algebra

Let `w` be a scalar function on a filter, and consider expansions `f ∼ ∑ wⁿ aₙ` in the powers of `w`
whose coefficients lie in a normed algebra `A`, not necessarily commutative, over the field of the
values of `w`.

## Main results

* `Asymptotics.HasAsymptoticExpansion.mul_pow`: the expansion of a product `f g` has the Cauchy
  product of the coefficients. For `A` the field itself and coefficients of formal power series this
  is `Asymptotics.hasAsymptoticExpansion_pow_mul`.
* `Asymptotics.hasAsymptoticExpansion_pow_eval_algebraMap`: a polynomial over `A`, evaluated at
  `w → 0`, is expanded with its own coefficients.
-/

public section

open Filter Finset
open scoped Topology

namespace Asymptotics

/-- **Products of expansions in powers.** The product of two functions with values in a normed
algebra, expanded in the powers of a function `w`, has the Cauchy product of the coefficients. -/
theorem HasAsymptoticExpansion.mul_pow {α 𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] {l : Filter α} {w : α → 𝕜} {a b : ℕ → A} {f g : α → A}
    (hf : HasAsymptoticExpansion l (fun n x ↦ w x ^ n) a f)
    (hg : HasAsymptoticExpansion l (fun n x ↦ w x ^ n) b g) :
    HasAsymptoticExpansion l (fun n x ↦ w x ^ n)
      (fun n ↦ ∑ p ∈ antidiagonal n, a p.1 * b p.2) fun x ↦ f x * g x := by
  refine .of_isBigO fun N ↦ ?_
  have hg₀ : g =O[l] fun _ ↦ (1 : 𝕜) := by simpa using hg.isBigO 0
  -- split the remainder into the remainder of `f` and the remainders of `g`
  have key (x : α) : f x * g x - ∑ n ∈ range N, w x ^ n • ∑ p ∈ antidiagonal n, a p.1 * b p.2 =
      (f x - ∑ i ∈ range N, w x ^ i • a i) * g x +
        ∑ i ∈ range N, (w x ^ i • a i) * (g x - ∑ j ∈ range (N - i), w x ^ j • b j) := by
    have hsum : ∑ n ∈ range N, w x ^ n • ∑ p ∈ antidiagonal n, a p.1 * b p.2 =
        ∑ i ∈ range N, ∑ j ∈ range (N - i), (w x ^ i • a i) * (w x ^ j • b j) := by
      rw [← sum_range_diag_flip N fun i j ↦ (w x ^ i • a i) * (w x ^ j • b j)]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * b j), smul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_cancel' (mem_range_succ_iff.1 hi)]
    simp only [hsum, mul_sub, sum_sub_distrib, mul_sum, sub_mul, sum_mul]
    abel
  refine IsBigO.congr_left ?_ fun x ↦ (key x).symm
  refine .add (by simpa using (hf.isBigO N).mul hg₀) (.fun_sum fun i hi ↦ ?_)
  have h₁ : (fun x ↦ w x ^ i • a i) =O[l] fun x ↦ w x ^ i :=
    .of_bound ‖a i‖ (.of_forall fun x ↦ (norm_smul_le _ _).trans_eq (mul_comm _ _))
  refine (h₁.mul (hg.isBigO (N - i))).congr_right fun x ↦ ?_
  rw [← pow_add, Nat.add_sub_cancel' (mem_range.1 hi).le]

/-- A polynomial with coefficients in a normed algebra, evaluated at a scalar function `w` that
tends to `0`, is expanded in the powers of `w` with its own coefficients. -/
theorem hasAsymptoticExpansion_pow_eval_algebraMap {α 𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] {l : Filter α} {w : α → 𝕜} (hw : Tendsto w l (𝓝 0)) (p : Polynomial A) :
    HasAsymptoticExpansion l (fun n x ↦ w x ^ n) p.coeff fun x ↦ p.eval (algebraMap 𝕜 A (w x)) := by
  refine ((HasAsymptoticExpansion.sum (range (p.natDegree + 1)) fun k _ ↦
    (isAsymptoticScale_pow hw).hasAsymptoticExpansion_single k (p.coeff k)).congr_coeff
      fun n ↦ ?_).congr' (.of_forall fun x ↦ ?_)
  · by_cases hn : n ≤ p.natDegree
    · simp [Pi.single_apply, hn]
    · simp [Pi.single_apply, hn, p.coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
  · simp only [Finset.sum_apply, Polynomial.eval_eq_sum_range, ← map_pow, ← Algebra.commutes,
      Algebra.smul_def]

end Asymptotics
