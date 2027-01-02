/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import TauCeti.Combinatorics.Enumerative.Stirling.Bell
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Set partitions, Stirling numbers and Bell numbers

Mathlib defines the Stirling numbers of the second kind `Nat.stirlingSecond n k` and the Bell
numbers `Nat.bell n` by their recursions. This file identifies their exponential generating
functions over a `ℚ`-algebra `R` (commutative for the Bell numbers, where the substitution
`PowerSeries.subst` needs it), and proves that `Nat.stirlingSecond (#s) k` counts
the partitions of a finite set `s` into `k` blocks and `Nat.bell (#s)` counts all of them.

The two series are identified through their derivatives. Differentiating an exponential
generating function shifts its sequence, so the recursion
`S(n + 1, k + 1) = (k + 1) S(n, k + 1) + S(n, k)` says that `F = (k + 1)! egf S(·, k + 1)` solves
`F' = (k + 1) (F + k! egf S(·, k))`, and so does `(eˣ - 1)^(k + 1)`. The Stirling series over
`ℚ` maps to every `ℚ`-algebra. Likewise the recursion `B(n + 1) = ∑ᵢ (n choose i) B(n - i)` says
that `egf B` solves `F' = eˣ F` (`TauCeti.egf_mul_egf`), and so does `exp (eˣ - 1)`. A solution of
`F' = w F` is determined by its constant coefficient (`PowerSeries.eq_of_mul_derivative_eq_mul`).

For the count, the exponential formula on a finite set `s` with the weight `c = (0, 1, 1, ...)`,
whose exponential generating function is `eˣ - 1`, shows that the numbers of partitions of `s`
into `k` blocks have the series `(eˣ - 1)^k / k!` of the Stirling numbers
(`Finset.sum_finpartition_prod_eq_of_smul_egf_eq_pow`). Since a partition of `s` has at most `#s`
blocks and `B(n) = ∑_{k ≤ n} S(n, k)`, all the partitions of `s` number `B(#s)`.

## Main statements

* `TauCeti.factorial_smul_egf_stirlingSecond`: `k! ∑ₙ S(n, k) Xⁿ / n! = (eˣ - 1)^k`.
* `TauCeti.egf_bell`: `∑ₙ Bₙ Xⁿ / n! = exp (eˣ - 1)`.
* `Finset.card_finpartition_filter_card_parts`: a finite set `s` has `S(#s, k)` partitions into
  exactly `k` blocks.
* `Finset.card_finpartition_filter_card_parts_le`: it has `S(#s, 0) + ⋯ + S(#s, m)` partitions into
  at most `m` blocks.
* `Finset.card_finpartition`: it has `B(#s)` partitions in total.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, §II.3.1, Figure II.3 and (13), pp. 107–109.
* Herbert S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994, §3.6,
  (3.6.1) and (3.6.2), p. 83.
* Richard P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press,
  2012, §1.9, for the count of all set partitions by the Bell numbers.

The count `Finset.card_finpartition` was formalized earlier as `COMB.card_finpartition_eq_bell` by
B. Braams in `lean-COMB` (<https://github.com/bjbraams/lean-COMB>, Apache-2.0, commit `8341dcc`,
file `COMB/Stirling/Counting.lean`) and, for the partitions of a whole finite type, as
`card_finpartition_eq_bell` in AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0, commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
`EnumerativeCombinatorics/Counting/SetPartition.lean`). Both sort the partitions by their number of
blocks, as here.
-/

public section

open scoped Nat

namespace TauCeti

open Finset PowerSeries

variable {R : Type*}

/-- **Exponential generating function of the Stirling numbers of the second kind**
(Flajolet–Sedgewick, (13) and §II.3.1; Wilf, (3.6.1) and (3.6.2)). For every `k`,
`k! ∑ₙ S(n, k) Xⁿ / n! = (eˣ - 1)^k`. -/
theorem factorial_smul_egf_stirlingSecond [Ring R] [Algebra ℚ R] (k : ℕ) :
    (k ! : R) • egf (fun n => (Nat.stirlingSecond n k : R)) = (exp R - 1) ^ k := by
  -- The identity over `ℚ` maps to `R` along `algebraMap ℚ R`.
  suffices h : (k ! : ℚ) • egf (fun n => (Nat.stirlingSecond n k : ℚ)) = (exp ℚ - 1) ^ k by
    have hmap := congrArg (map (algebraMap ℚ R)) h
    rw [smul_eq_C_mul]
    simpa [smul_eq_C_mul, map_exp] using hmap
  let : HasUniqueDiv ℚ := .of_module_rat ℚ
  induction k with
  | zero =>
    ext n
    rcases n with _ | n <;> simp [Nat.stirlingSecond_succ_zero]
  | succ k ih =>
    set E := exp ℚ - 1 with hE
    set F := ((k + 1)! : ℚ) • egf fun n => (Nat.stirlingSecond n (k + 1) : ℚ) with hF
    -- `F` and `E^(k + 1)` both solve `D' = (k + 1) (D + E^k)` and vanish at `0`.
    have hS : d⁄dX (egf fun n => (Nat.stirlingSecond n (k + 1) : ℚ)) =
        (k + 1 : ℚ) • (egf fun n => (Nat.stirlingSecond n (k + 1) : ℚ)) +
          egf fun n => (Nat.stirlingSecond n k : ℚ) := by
      rw [derivative_egf, ← egf_smul, ← egf_add]
      congr 1
      ext n
      simp [Nat.stirlingSecond_succ_succ]
    have hdF : d⁄dX F = (k + 1 : ℚ) • (F + E ^ k) := by
      rw [hF, Derivation.map_smul, hS, ← ih, Nat.factorial_succ]
      push_cast
      module
    have hk (x : ℚ⟦X⟧) : (k + 1 : ℚ) • x = ((k + 1 : ℕ) : ℚ⟦X⟧) * x := by
      rw [smul_eq_C_mul]
      simp
    have hdE : d⁄dX E = E + 1 := by
      simp [hE, derivative_exp]
    have hdG : d⁄dX (E ^ (k + 1)) = (k + 1 : ℚ) • (E ^ (k + 1) + E ^ k) := by
      rw [hk, derivative_pow, hdE, add_tsub_cancel_right]
      ring
    refine sub_eq_zero.1 (eq_of_mul_derivative_eq_mul (u := 1) (w := ((k + 1 : ℕ) : ℚ⟦X⟧))
      (Q := 0) (by simp) ?_ ?_ (by simp))
    · simp [hF, hE, Nat.stirlingSecond_zero_succ, constantCoeff_exp]
    · rw [one_mul, map_sub, hdF, hdG, ← smul_sub, hk]
      ring

/-- **Exponential generating function of the Bell numbers** (Flajolet–Sedgewick, (13) and
§II.3.1; Wilf, (3.6.1) and (3.6.2)): `∑ₙ Bₙ Xⁿ / n! = exp (eˣ - 1)`, where `Bₙ` is Mathlib's
`Nat.bell n`. -/
theorem egf_bell [CommRing R] [Algebra ℚ R] :
    egf (fun n => (Nat.bell n : R)) = (exp R).subst (exp R - 1) := by
  let : HasUniqueDiv R := .of_module_rat R
  have hc : constantCoeff (exp R - 1) = 0 := by simp [constantCoeff_exp]
  -- Both sides `F` solve `F' = eˣ F` with `F(0) = 1`.
  refine eq_of_mul_derivative_eq_mul (u := 1) (w := exp R) (by simp) ?_ ?_ ?_
  · rw [constantCoeff_egf, constantCoeff_subst_of_constantCoeff_zero' hc, constantCoeff_exp]
    simp
  · -- The recursion of `Nat.bell` is the binomial convolution with the constant sequence `1`.
    rw [one_mul, derivative_egf, ← egf_one, egf_mul_egf]
    congr 1
    ext n
    simp [hurwitzMul_eq_sum_antidiagonal, Nat.bell_succ']
  · have hd : d⁄dX (exp R - 1) = exp R := by simp [derivative_exp]
    rw [one_mul, derivative_subst (HasSubst.of_constantCoeff_zero' hc), derivative_exp, hd,
      mul_comm]

end TauCeti

namespace Finset

open TauCeti PowerSeries

/-- **Stirling numbers count set partitions** (Flajolet–Sedgewick, §II.3.1; Wilf, §3.6): for
every finite set `s` and every `k`, the number of partitions of `s` into exactly `k` blocks is
the Stirling number of the second kind `S(#s, k)`. -/
theorem card_finpartition_filter_card_parts {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) :
    #{P : Finpartition s | #P.parts = k} = Nat.stirlingSecond #s k := by
  -- The exponential formula with the weight `(0, 1, 1, ...)` counts the partitions of `s`.
  let c : ℕ → ℚ := fun m => if m = 0 then 0 else 1
  have hegf : egf c = exp ℚ - 1 := by
    ext m
    rcases m with _ | m <;> simp [c, coeff_exp]
  have hprod (P : Finpartition s) : ∏ B ∈ P.parts, c #B = 1 :=
    prod_eq_one fun B hB => by simp [c, (P.nonempty_of_mem_parts hB).ne_empty]
  have h := sum_finpartition_prod_eq_of_smul_egf_eq_pow s (c := c)
    (a := fun n => (Nat.stirlingSecond n k : ℚ)) (by simp [c])
    ((factorial_smul_egf_stirlingSecond k).trans (by rw [hegf]))
  simpa [hprod] using h

/-- The partitions of a finite set `s` into at most `m` blocks number `S(#s, 0) + ⋯ + S(#s, m)`. -/
theorem card_finpartition_filter_card_parts_le {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    #{P : Finpartition s | #P.parts ≤ m} = ∑ k ∈ range (m + 1), Nat.stirlingSecond #s k := by
  rw [card_eq_sum_card_fiberwise (f := fun P : Finpartition s => #P.parts) (t := range (m + 1))
    fun P hP => mem_range.2 (Nat.lt_succ_of_le (by simpa using hP))]
  refine sum_congr rfl fun k hk => ?_
  rw [filter_filter, ← card_finpartition_filter_card_parts]
  exact congrArg card (filter_congr fun P _ =>
    ⟨fun h => h.2, fun h => ⟨h ▸ Nat.le_of_lt_succ (mem_range.1 hk), h⟩⟩)

/-- **Bell numbers count set partitions** (Stanley, §1.9): a finite set `s` has `B(#s)`
partitions. -/
@[simp]
theorem card_finpartition {α : Type*} [DecidableEq α] (s : Finset α) :
    Fintype.card (Finpartition s) = Nat.bell #s := by
  rw [Nat.bell_eq_sum_stirlingSecond, ← card_finpartition_filter_card_parts_le,
    filter_true_of_mem fun P _ => P.card_parts_le_card, card_univ]

end Finset
