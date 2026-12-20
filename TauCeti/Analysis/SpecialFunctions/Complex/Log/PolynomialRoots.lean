/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Monic complex polynomials and logarithms of their linear factors

A monic complex polynomial `Q` of degree `n` with roots `α` satisfies
`T ^ n / Q(T) = ∏_α (1 - α / T)⁻¹` at every `T ≠ 0`. Away from the roots of `Q` this is the
exponential of the sum of the principal logarithms `-log (1 - α / T)`. With `T = q ^ s` this is the
exponential form of an Euler factor of degree `n`.

## Main results

* `Polynomial.Monic.pow_natDegree_div_eval_eq_exp`:
  `T ^ n / Q(T) = exp (∑_α -log (1 - α / T))` for `T ≠ 0` not a root of `Q`.
-/

public section

open Complex

namespace Polynomial

/-- For a monic complex polynomial `Q` and `T ≠ 0` with `1 - α / T ≠ 0` for every root `α`, that
is, `T` is not a root, `T ^ deg Q / Q(T) = ∏_α (1 - α / T)⁻¹` is `exp (∑_α -log (1 - α / T))`, the
roots counted with multiplicity. -/
theorem Monic.pow_natDegree_div_eval_eq_exp {Q : ℂ[X]} (hQ : Q.Monic) {T : ℂ} (hT : T ≠ 0)
    (hroots : ∀ α ∈ Q.roots, 1 - α / T ≠ 0) :
    T ^ Q.natDegree / Q.eval T = exp (Q.roots.map fun α ↦ -log (1 - α / T)).sum := by
  -- `Q(T) = ∏_α (T - α)` and `T ^ deg Q = ∏_α T`, so the quotient is `∏_α T / (T - α)`.
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  rw [hsplits.eval_eq_prod_roots_of_monic hQ,
    ← IsAlgClosed.card_roots_eq_natDegree (p := Q), ← Multiset.prod_replicate,
    ← Multiset.map_const', ← Multiset.prod_map_div, exp_multiset_sum, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun α hα ↦ ?_)
  rw [Function.comp_apply, exp_neg, exp_log (hroots α hα), one_sub_div hT, inv_div]

end Polynomial
