/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Realization.Basic
public import TauCeti.QuantumGroups.QuantumInteger.TwoColored
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The rank-two part of a realization

Let `s` and `t` be two indices of a realization of a Coxeter matrix, with Cartan integers
`a_st = α_s^∨(α_t)` and `a_ts = α_t^∨(α_s)`. The products of the reflections `s` and `t` preserve
the span of `α_s` and `α_t`, and the coefficients of the images of the roots are the two-colored
quantum numbers with `[2]_s = a_st` and `[2]_t = a_ts`:

```text
(st)^n (α_s) = [2n + 1]_s α_s - [2n]_t α_t,
t (st)^n (α_s) = [2n + 1]_s α_s - [2n + 2]_t α_t.
```

The formulas for `(ts)^n (α_t)` are obtained by exchanging `s` and `t`, and those for the coroots
by passing to the dual realization, where `a_st` and `a_ts` are exchanged. They hold for all `s`
and `t`, whether or not `M s t` is finite, and are what the braid relations of the Demazure
operators of a realization are computed from. Mathlib's
`Module.reflection_mul_reflection_pow_apply_self` writes the same vector `(st)^n (α_s)` in terms of
Chebyshev polynomials at `a_st a_ts - 2`; here the coefficients are quantum numbers, so that
conditions on `[n]_s` and `[n]_t` can be read off.

## Main results

* `CoxeterMatrix.Realization.reflection_mul_reflection_pow_root`: the image of `α_s` under
  `(st)^n`.
* `CoxeterMatrix.Realization.reflection_reflection_mul_reflection_pow_root`: the image of `α_s`
  under `t(st)^n`.
* `CoxeterMatrix.Realization.reflection_mul_reflection_pow_succ_root`: the image of `α_s` under
  `(ts)^(n + 1)`.
* `CoxeterMatrix.Realization.reflection_dual_mul_reflection_dual_pow_coroot`: the image of
  `α_s^∨` under `(st)^n`.

## References

* B. Elias, *The two-color Soergel calculus*, Compositio Mathematica 152 (2016), Section 3 and
  Appendix A. The quantum numbers there have `[2]_s = -a_st`; see
  `TauCeti.twoColoredQInt_neg_neg` for the change of sign.
* B. Elias and G. Williamson, *Soergel calculus*, Representation Theory 20 (2016), Section 3.1.
-/

public section

open TauCeti

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k : Type*} [CommRing k] {X : Type*} [AddCommGroup X]
  [Module k X] (P : Realization M k X) (s t : B)

/-- The reflection `s` on a combination of `α_s` and `α_t`. -/
private theorem reflection_smul_root_sub_smul_root (a b : k) :
    P.reflection s (a • P.root s - b • P.root t) =
      (P.cartanMatrix s t * b - a) • P.root s - b • P.root t := by
  rw [map_sub, map_smul, map_smul, reflection_root_self, reflection_root]
  module

/-- The reflection `t` on a combination of `α_s` and `α_t`. -/
private theorem reflection_smul_root_sub_smul_root' (a b : k) :
    P.reflection t (a • P.root s - b • P.root t) =
      a • P.root s - (P.cartanMatrix t s * a - b) • P.root t := by
  rw [map_sub, map_smul, map_smul, reflection_root_self, reflection_root]
  module

/-- **The orbit of a root under a product of two reflections**:
`(st)^n (α_s) = [2n + 1]_s α_s - [2n]_t α_t`, for the two-colored quantum numbers with
`[2]_s = a_st` and `[2]_t = a_ts`. -/
theorem reflection_mul_reflection_pow_root (n : ℕ) :
    ((P.reflection s * P.reflection t) ^ n) (P.root s) =
      twoColoredQInt (P.cartanMatrix s t) (P.cartanMatrix t s) (2 * n + 1) • P.root s -
        twoColoredQInt (P.cartanMatrix t s) (P.cartanMatrix s t) (2 * n) • P.root t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, show 2 * (n + 1) = 2 * n + 2 by ring,
      pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, reflection_smul_root_sub_smul_root',
      reflection_smul_root_sub_smul_root, ← twoColoredQInt_add_two, ← twoColoredQInt_add_two]

/-- `t(st)^n (α_s) = [2n + 1]_s α_s - [2n + 2]_t α_t`, for the two-colored quantum numbers with
`[2]_s = a_st` and `[2]_t = a_ts`. -/
theorem reflection_reflection_mul_reflection_pow_root (n : ℕ) :
    P.reflection t (((P.reflection s * P.reflection t) ^ n) (P.root s)) =
      twoColoredQInt (P.cartanMatrix s t) (P.cartanMatrix t s) (2 * n + 1) • P.root s -
        twoColoredQInt (P.cartanMatrix t s) (P.cartanMatrix s t) (2 * n + 2) • P.root t := by
  rw [reflection_mul_reflection_pow_root, reflection_smul_root_sub_smul_root',
    ← twoColoredQInt_add_two]

/-- The orbit of `α_s` under the product in the other order:
`(ts)^(n + 1) (α_s) = [2n + 2]_t α_t - [2n + 1]_s α_s`, for the two-colored quantum numbers with
`[2]_s = a_st` and `[2]_t = a_ts`. -/
theorem reflection_mul_reflection_pow_succ_root (n : ℕ) :
    ((P.reflection t * P.reflection s) ^ (n + 1)) (P.root s) =
      twoColoredQInt (P.cartanMatrix t s) (P.cartanMatrix s t) (2 * n + 2) • P.root t -
        twoColoredQInt (P.cartanMatrix s t) (P.cartanMatrix t s) (2 * n + 1) • P.root s := by
  have h : (P.reflection t * P.reflection s) ^ (n + 1) =
      P.reflection t * (P.reflection s * P.reflection t) ^ n * P.reflection s := by
    rw [pow_succ, ← mul_assoc, mul_pow_mul]
  rw [h, mul_apply_eq_comp, mul_apply_eq_comp, reflection_root_self, map_neg, map_neg,
    reflection_reflection_mul_reflection_pow_root, neg_sub]

/-- **The orbit of a coroot under a product of two reflections**, for the dual action
`s(f) = f - f(α_s) α_s^∨`: here `(st)^n (α_s^∨) = [2n + 1]_t α_s^∨ - [2n]_s α_t^∨`, for the
two-colored quantum numbers with `[2]_s = a_st` and `[2]_t = a_ts`. -/
theorem reflection_dual_mul_reflection_dual_pow_coroot (n : ℕ) :
    ((P.dual.reflection s * P.dual.reflection t) ^ n) (P.coroot s) =
      twoColoredQInt (P.cartanMatrix t s) (P.cartanMatrix s t) (2 * n + 1) • P.coroot s -
        twoColoredQInt (P.cartanMatrix s t) (P.cartanMatrix t s) (2 * n) • P.coroot t := by
  simpa using P.dual.reflection_mul_reflection_pow_root s t n

/-- The formula for `(st)^n (α_s)` in the representation of a Coxeter system. -/
theorem representation_simple_mul_simple_pow_root {W : Type*} [Group W] (cs : CoxeterSystem M W)
    (n : ℕ) :
    P.representation cs ((cs.simple s * cs.simple t) ^ n) (P.root s) =
      twoColoredQInt (P.cartanMatrix s t) (P.cartanMatrix t s) (2 * n + 1) • P.root s -
        twoColoredQInt (P.cartanMatrix t s) (P.cartanMatrix s t) (2 * n) • P.root t := by
  rw [map_pow, map_mul, representation_simple, representation_simple,
    reflection_mul_reflection_pow_root]

end CoxeterMatrix.Realization
