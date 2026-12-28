/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula.BellPolynomial.Basic
public import TauCeti.Combinatorics.Enumerative.Lah
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.OrderedBlockPartitions
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.StirlingFirst
import TauCeti.Combinatorics.Enumerative.Stirling.Bell
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.TreeFunction

/-!
# Special values of the Bell polynomials

The partial Bell polynomials `B_{n,k}(x₁, x₂, …)` specialize to the classical triangles of
enumerative combinatorics: a weight `xₘ` counts the structures of some kind on a block with `m`
elements, and `B_{n,k}` counts the ways to divide an `n`-element set into `k` blocks and put such a
structure on each of them. For example, `xₘ = m` counts the choices of a point in a block, and a
partition into `k` pointed blocks is an idempotent map with `k` fixed points; `xₘ = mᵐ⁻¹` counts the
rooted trees on a block, and a partition into `k` rooted trees is a rooted forest. The results below
are the evaluations; these combinatorial readings are only motivation.

The values are natural numbers, so they hold over every commutative semiring. The last three are
obtained over `ℚ` from the powers `gᵏ` of a power series `g`, by
`n! [tⁿ] gᵏ = k! B_{n,k}(g₁, g₂, …)` with `gₘ = m! [tᵐ] g`
(`PowerSeries.factorial_mul_coeff_pow`). The series are `g = log (1/(1 - t))`, `g = t eᵗ`, and the
tree function `g = T`, the solution of `T = t e^T`.

## Main results

* `MvPolynomial.eval_one_partialBell`: `B_{n,k}(1, 1, 1, …) = S(n, k)`.
* `MvPolynomial.eval_one_completeBell`: `Yₙ(1, 1, 1, …)` is the Bell number `Nat.bell n`.
* `MvPolynomial.eval_factorial_partialBell`: `B_{n,k}(1!, 2!, 3!, …) = L(n, k)`.
* `MvPolynomial.eval_factorial_pred_partialBell`: `B_{n,k}(0!, 1!, 2!, …) = [n k]`.
* `MvPolynomial.eval_natCast_partialBell`: `B_{n,k}(1, 2, 3, …) = (n choose k) kⁿ⁻ᵏ`.
* `MvPolynomial.eval_natCast_pow_pred_partialBell_succ_succ`,
  `MvPolynomial.eval_natCast_pow_pred_partialBell_of_lt`: the values at `xₘ = mᵐ⁻¹`, namely
  `B_{n+1,k+1} = (n choose k) (n + 1)ⁿ⁻ᵏ`, and `B_{n,k} = (n choose k) k nⁿ⁻ᵏ⁻¹` for `k < n`.

## References

* L. Comtet, *Advanced Combinatorics*, revised and enlarged edition, Reidel, 1974, Theorem 3.3B,
  [3g]–[3i'], p. 135.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, (1.56), p. 29.
-/

public section

open Finset
open scoped Nat

namespace MvPolynomial

variable (R : Type*) [CommSemiring R]

/-- `B_{n,k}(1, 1, 1, …) = S(n, k)` (Comtet, Theorem 3.3B, [3g], p. 135), the Stirling number of the
second kind. -/
@[simp]
theorem eval_one_partialBell (n k : ℕ) :
    eval 1 (partialBell R n k) = Nat.stirlingSecond n k := by
  simp [eval_partialBell, card_finpartition_filter_card_parts]

/-- `Yₙ(1, 1, 1, …)` is the Bell number `Nat.bell n`. -/
@[simp]
theorem eval_one_completeBell (n : ℕ) : eval 1 (completeBell R n) = Nat.bell n := by
  simp [completeBell_def, Nat.bell_eq_sum_stirlingSecond]

/-- `B_{n,k}(1!, 2!, 3!, …) = L(n, k)` (Comtet, Theorem 3.3B, [3h], p. 135), the Lah number. -/
@[simp]
theorem eval_factorial_partialBell (n k : ℕ) :
    eval (fun m ↦ (m ! : R)) (partialBell R n k) = Nat.lah n k := by
  have h := sum_finpartition_prod_factorial_card_parts (univ : Finset (Fin n)) k
  rw [card_univ, Fintype.card_fin] at h
  simp only [eval_partialBell, ← h, Nat.cast_sum, Nat.cast_prod]

/-- A natural number `a` is the value of `B_{n,k}` at a sequence `c` of natural numbers, over every
commutative semiring, if `n! [tⁿ] gᵏ = k! a` for the rational power series `g` with `g(0) = 0` and
`m! [tᵐ] g = c m` for `m ≠ 0`. -/
private theorem eval_natCast_partialBell_eq {g : PowerSeries ℚ} (hg : g.constantCoeff = 0)
    {c : ℕ → ℕ} (hc : ∀ m ≠ 0, (m ! : ℚ) * g.coeff m = c m) {n k a : ℕ}
    (ha : (n ! : ℚ) * (g ^ k).coeff n = k ! * a) :
    eval (fun m ↦ (c m : R)) (partialBell R n k) = a := by
  rw [PowerSeries.factorial_mul_coeff_pow hg, eval_partialBell_congr ℚ hc] at ha
  have hℚ := mul_left_cancel₀ (by positivity) ha
  rw [eval_partialBell] at hℚ ⊢
  have hℕ : ∑ P : Finpartition (univ : Finset (Fin n)) with #P.parts = k,
      ∏ B ∈ P.parts, c #B = a := by
    exact_mod_cast hℚ
  exact_mod_cast congrArg (Nat.cast : ℕ → R) hℕ

/-- `B_{n,k}(0!, 1!, 2!, …) = [n k]` (Comtet, Theorem 3.3B, [3i], p. 135), the unsigned Stirling
number of the first kind. -/
@[simp]
theorem eval_factorial_pred_partialBell (n k : ℕ) :
    eval (fun m ↦ ((m - 1)! : R)) (partialBell R n k) = Nat.stirlingFirst n k := by
  have h (n k : ℕ) : (n ! : ℚ) * (PowerSeries.logOf (.mk 1 : PowerSeries ℚ) ^ k).coeff n =
      k ! * Nat.stirlingFirst n k := by
    rw [← TauCeti.factorial_smul_egf_stirlingFirst, PowerSeries.coeff_smul, smul_eq_mul,
      mul_left_comm, TauCeti.factorial_mul_coeff_egf]
  refine eval_natCast_partialBell_eq R (PowerSeries.constantCoeff_logOf (by simp)) ?_ (h n k)
  intro m hm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  simpa [Nat.stirlingFirst_one_right] using h (m + 1) 1

/-- `B_{n,k}(1, 2, 3, …) = (n choose k) kⁿ⁻ᵏ` (Comtet, Theorem 3.3B, [3i'], p. 135). For `n < k`
both sides are `0`. -/
@[simp]
theorem eval_natCast_partialBell (n k : ℕ) :
    eval (fun m : ℕ ↦ (m : R)) (partialBell R n k) = n.choose k * (k : R) ^ (n - k) := by
  have hg (m : ℕ) (hm : m ≠ 0) :
      (m ! : ℚ) * (PowerSeries.X * PowerSeries.exp ℚ).coeff m = m := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_exp, Nat.factorial_succ, Nat.cast_mul,
      Algebra.algebraMap_self_apply, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
  have h : (n ! : ℚ) * ((PowerSeries.X * PowerSeries.exp ℚ) ^ k).coeff n =
      k ! * (n.choose k * k ^ (n - k) : ℕ) := by
    rw [mul_pow, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_X_pow_mul']
    split_ifs with hkn
    · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self_apply,
        ← Nat.choose_mul_factorial_mul_factorial hkn]
      push_cast
      field_simp
    · simp [Nat.choose_eq_zero_of_lt (not_le.1 hkn)]
  simpa using eval_natCast_partialBell_eq R (by simp) hg h

/-- The values at `xₘ = mᵐ⁻¹` (Pitman, (1.56), p. 29): `B_{n+1,k+1} = (n choose k) (n + 1)ⁿ⁻ᵏ`.
For `n < k` both sides are `0`. -/
@[simp]
theorem eval_natCast_pow_pred_partialBell_succ_succ (n k : ℕ) :
    eval (fun m : ℕ ↦ (m : R) ^ (m - 1)) (partialBell R (n + 1) (k + 1)) =
      n.choose k * ((n : R) + 1) ^ (n - k) := by
  have hg (m : ℕ) (hm : m ≠ 0) :
      (m ! : ℚ) * (PowerSeries.treeFunction ℚ).coeff m = (m ^ (m - 1) : ℕ) := by
    rw [PowerSeries.coeff_treeFunction, ite_eq_right hm, Algebra.algebraMap_self_apply,
      mul_div_cancel₀ _ (by positivity), Nat.cast_pow]
  have h : ((n + 1)! : ℚ) * (PowerSeries.treeFunction ℚ ^ (k + 1)).coeff (n + 1) =
      (k + 1)! * (n.choose k * (n + 1) ^ (n - k) : ℕ) := by
    rcases lt_or_ge n k with hkn | hkn
    · simp [PowerSeries.coeff_pow_eq_zero_of_lt PowerSeries.constantCoeff_treeFunction
        (Nat.succ_lt_succ hkn), Nat.choose_eq_zero_of_lt hkn]
    · rw [Nat.factorial_succ, Nat.cast_mul, mul_right_comm,
        PowerSeries.natCast_mul_coeff_treeFunction_pow (Nat.add_le_add_right hkn 1),
        Algebra.algebraMap_self_apply, ← Nat.choose_mul_factorial_mul_factorial hkn,
        Nat.factorial_succ, Nat.add_sub_add_right]
      push_cast
      field_simp
  simpa using eval_natCast_partialBell_eq R PowerSeries.constantCoeff_treeFunction hg h

/-- The values at `xₘ = mᵐ⁻¹` (Pitman, (1.56), p. 29): `B_{n,k} = (n choose k) k nⁿ⁻ᵏ⁻¹` for
`k < n`. For `n = k` the value is `1` (`MvPolynomial.partialBell_self`), and the exponent would be
`-1`. -/
theorem eval_natCast_pow_pred_partialBell_of_lt {n k : ℕ} (hkn : k < n) :
    eval (fun m : ℕ ↦ (m : R) ^ (m - 1)) (partialBell R n k) =
      n.choose k * k * (n : R) ^ (n - k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hkn)
  cases k with
  | zero => simp
  | succ k =>
    have hexp : n - k = n + 1 - (k + 1) - 1 + 1 := by omega
    have hchoose : (n.choose k * (n + 1) : R) = (n + 1).choose (k + 1) * (k + 1) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → R)
        ((mul_comm _ _).trans (Nat.add_one_mul_choose_eq n k))
    rw [eval_natCast_pow_pred_partialBell_succ_succ, hexp, pow_succ', ← mul_assoc, hchoose,
      Nat.cast_add_one, Nat.cast_add_one]

end MvPolynomial
