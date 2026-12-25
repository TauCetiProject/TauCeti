/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# Recurrences from the exponential formula

Let `f` and `h` be sequences in a commutative `ℚ`-algebra with `f 0 = 0` and
`egf h = exp (egf f)`. By the exponential formula this is the relation between the numbers `f n` of
connected labelled structures and the numbers `h n` of all labelled structures on `n` points. This
file computes each sequence recursively from the other, without expanding the exponential or the
logarithm:

* `h (n + 1) = ∑_{k ≤ n} (n choose k) h k f (n + 1 - k)`;
* `f (n + 1) = h (n + 1) - ∑_{1 ≤ k ≤ n} (n choose k) h k f (n + 1 - k)`.

The first recurrence compares coefficients in the differential equation
`(egf h)′ = (egf f)′ egf h`, whose only solution with constant coefficient `1` is `exp (egf f)`.
So the first recurrence together with `h 0 = 1` also characterizes `h`, which identifies the
exponential generating function of a sequence known only through its recurrence.

## Main declarations

* `TauCeti.derivative_egf_eq_derivative_egf_mul_egf_iff`: the differential equation
  `(egf h)′ = (egf f)′ egf h` is the first recurrence.
* `TauCeti.succ_eq_sum_of_egf_eq_exp`: the first recurrence.
* `TauCeti.succ_eq_sub_sum_of_egf_eq_exp`: the second recurrence.
* `TauCeti.egf_eq_exp_iff_succ_eq_sum`: for `f 0 = 0`, `egf h = exp (egf f)` if and only if
  `h 0 = 1` and the first recurrence holds.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999,
  Proposition 5.1.7, (5.7) and (5.8), and (5.9).
* Herbert S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994,
  Theorem 3.10.1, p. 87.
* C. Defant, AxiomMath/EnumerativeCombinatorics (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/PowerSeries/EGFOperations.lean`, from which the two recurrences and
  their proofs are adapted.
-/

public section

namespace TauCeti

open Finset PowerSeries

variable {R : Type*}

/-- The differential equation `(egf h)′ = (egf f)′ egf h` says that
`h (n + 1) = ∑_{k ≤ n} (n choose k) h k f (n + 1 - k)` for every `n`. No condition on `f 0` or
`h 0` is needed. -/
theorem derivative_egf_eq_derivative_egf_mul_egf_iff [CommSemiring R] [Algebra ℚ R]
    {f h : ℕ → R} :
    d⁄dX (egf h) = d⁄dX (egf f) * egf h ↔
      ∀ n, h (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : R) * h k * f (n + 1 - k) := by
  rw [derivative_egf, derivative_egf, mul_comm, egf_mul_egf, egf_inj, funext_iff]
  refine forall_congr' fun n => ?_
  rw [hurwitzMul_eq_sum_cast]
  refine Eq.congr_right (sum_congr rfl fun k hk => ?_)
  rw [Nat.sub_add_comm (mem_range_succ_iff.1 hk)]

variable [CommRing R] [Algebra ℚ R] {f h : ℕ → R}

/-- If `f 0 = 0` and `egf h = exp (egf f)`, then `h 0 = 1`. -/
theorem apply_zero_eq_one_of_egf_eq_exp (hf : f 0 = 0)
    (hh : egf h = (exp R).subst (egf f)) : h 0 = 1 := by
  rw [← constantCoeff_egf h, hh, constantCoeff_subst_exp (by simpa using hf)]

/-- **The recurrence of the exponential formula** (Stanley, *Enumerative Combinatorics*, vol. 2,
Proposition 5.1.7, (5.7)). If `f 0 = 0` and `egf h = exp (egf f)`, then
`h (n + 1) = ∑_{k ≤ n} (n choose k) h k f (n + 1 - k)` for every `n`. -/
theorem succ_eq_sum_of_egf_eq_exp (hf : f 0 = 0) (hh : egf h = (exp R).subst (egf f)) (n : ℕ) :
    h (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : R) * h k * f (n + 1 - k) := by
  refine derivative_egf_eq_derivative_egf_mul_egf_iff.1 ?_ n
  rw [hh, derivative_subst_exp (HasSubst.of_constantCoeff_zero' (by simpa using hf))]

/-- **The inverse recurrence of the exponential formula** (Stanley, *Enumerative Combinatorics*,
vol. 2, Proposition 5.1.7, (5.8)). If `f 0 = 0` and `egf h = exp (egf f)`, then
`f (n + 1) = h (n + 1) - ∑_{1 ≤ k ≤ n} (n choose k) h k f (n + 1 - k)` for every `n`. -/
theorem succ_eq_sub_sum_of_egf_eq_exp (hf : f 0 = 0) (hh : egf h = (exp R).subst (egf f))
    (n : ℕ) :
    f (n + 1) = h (n + 1) - ∑ k ∈ Ioc 0 n, (n.choose k : R) * h k * f (n + 1 - k) := by
  -- The term `k = 0` of the first recurrence is `h 0 * f (n + 1) = f (n + 1)`.
  rw [succ_eq_sum_of_egf_eq_exp hf hh, Nat.range_succ_eq_Icc_zero,
    ← add_sum_Ioc_eq_sum_Icc n.zero_le]
  simp [apply_zero_eq_one_of_egf_eq_exp hf hh]

/-- **The exponential formula as a recurrence.** If `f 0 = 0`, then `egf h = exp (egf f)` if and
only if `h 0 = 1` and `h (n + 1) = ∑_{k ≤ n} (n choose k) h k f (n + 1 - k)` for every `n`. -/
theorem egf_eq_exp_iff_succ_eq_sum (hf : f 0 = 0) :
    egf h = (exp R).subst (egf f) ↔ h 0 = 1 ∧
      ∀ n, h (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : R) * h k * f (n + 1 - k) :=
  ⟨fun hh => ⟨apply_zero_eq_one_of_egf_eq_exp hf hh, succ_eq_sum_of_egf_eq_exp hf hh⟩,
    fun ⟨h0, hsucc⟩ => eq_subst_exp_of_derivative_eq_mul (by simpa using hf) (by simpa using h0)
      (derivative_egf_eq_derivative_egf_mul_egf_iff.2 hsucc)⟩

end TauCeti
