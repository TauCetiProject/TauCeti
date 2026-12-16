/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Module
-- Non-public: `TauCeti.lie_pow_toEnd_eq_smul` computes `⁅h, F^p w⁆` in the proof of the `sl₂`
-- formula.
import TauCeti.Algebra.Lie.Weights.Eigenvector

/-!
# Moving a bracket past the powers of an action

Let `L` be a Lie algebra over a commutative ring `R` acting on a module `M`, and write `Z` for the
action `LieModule.toEnd R L M z` of an element `z : L`. This file computes `⁅e, Z^k w⁆` when the
iterated brackets of `e` with `z` stop after at most two steps.

* If `⁅e, z⁆ = 0`, then `⁅e, Z^k w⁆ = Z^k ⁅e, w⁆`.
* If `⁅e, z⁆ = y` and `⁅y, z⁆ = 0`, then `⁅e, Z^k w⁆ = Z^k ⁅e, w⁆ + k ⁅y, Z^(k-1) w⁆`.
* If `⁅e, f⁆ = h` and `⁅h, f⁆ = -2 f`, as for an `sl₂`-triple `(h, e, f)`, and `w` is an
  eigenvector of `h` of eigenvalue `c`, then `⁅e, F^p w⁆ = F^p ⁅e, w⁆ + p (c - p + 1) F^(p-1) w`.

At `k = 0` the natural-number subtraction `k - 1` truncates, but the term it occurs in then has
coefficient zero.

The last formula is the basic computation of the representation theory of `sl₂`.
`IsSl2Triple.HasPrimitiveVectorWith.lie_e_pow_succ_toEnd_f` is its case of a primitive vector,
where `⁅e, w⁆ = 0`. Here `w` is arbitrary, as is needed when the powers of `F` are applied after
other operators, as in the singular vectors of Verma modules. All three formulas are also
instances of `LieModule.toEnd_pow_lie`, which expands `Z^k ⁅e, w⁆` along the iterated adjoint
action of `z` on `e`.

## Main results

* `TauCeti.lie_pow_toEnd_of_lie_eq_zero`: an element commuting with `z` commutes with the powers
  of its action.
* `TauCeti.lie_pow_toEnd_of_lie_eq`: the commutator formula when `⁅e, z⁆` commutes with `z`.
* `TauCeti.lie_pow_toEnd_of_lie_eq_smul`: the `sl₂` commutator formula for an arbitrary
  eigenvector of `h`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §7.2.
-/

public section

open LieModule

namespace TauCeti

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- **An element commuting with `z` commutes with the powers of its action.** If `⁅e, z⁆ = 0`,
then `⁅e, Z^k w⁆ = Z^k ⁅e, w⁆`, where `Z = toEnd R L M z`. -/
theorem lie_pow_toEnd_of_lie_eq_zero {e z : L} (hez : ⁅e, z⁆ = 0) (w : M) (k : ℕ) :
    ⁅e, (toEnd R L M z ^ k) w⁆ = (toEnd R L M z ^ k) ⁅e, w⁆ := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
    rw [leibniz_lie e z, hez, zero_lie, zero_add, ih]

/-- **Moving `e` past the powers of `z` when `⁅e, z⁆` commutes with `z`.** If `⁅e, z⁆ = y` and
`⁅y, z⁆ = 0`, then `⁅e, Z^k w⁆ = Z^k ⁅e, w⁆ + k ⁅y, Z^(k-1) w⁆`, where `Z = toEnd R L M z`. -/
theorem lie_pow_toEnd_of_lie_eq {e y z : L} (hez : ⁅e, z⁆ = y) (hyz : ⁅y, z⁆ = 0) (w : M) :
    ∀ k : ℕ, ⁅e, (toEnd R L M z ^ k) w⁆ =
      (toEnd R L M z ^ k) ⁅e, w⁆ + (k : R) • ⁅y, (toEnd R L M z ^ (k - 1)) w⁆
  | 0 => by simp
  | k + 1 => by
    have hzy : ⁅z, y⁆ = 0 := by rw [← lie_skew, hyz, neg_zero]
    rw [Nat.add_sub_cancel]
    induction k with
    | zero =>
      simp only [zero_add, pow_one, pow_zero, one_apply_eq_self, toEnd_apply_apply]
      rw [leibniz_lie e z, hez]
      push_cast
      module
    | succ k ih =>
      simp only [pow_succ', mul_apply_eq_comp, toEnd_apply_apply] at ih ⊢
      rw [leibniz_lie e z, hez, ih, lie_add, lie_smul, leibniz_lie z y, hzy, zero_lie, zero_add]
      push_cast
      module

/-- **The `sl₂` commutator formula.** If `⁅e, f⁆ = h` and `⁅h, f⁆ = -2 f`, and `w` is an
eigenvector of `h` of eigenvalue `c`, then `⁅e, F^p w⁆ = F^p ⁅e, w⁆ + p (c - p + 1) F^(p-1) w`,
where `F = toEnd R L M f`. -/
theorem lie_pow_toEnd_of_lie_eq_smul {e f h : L} (hef : ⁅e, f⁆ = h)
    (hhf : ⁅h, f⁆ = (-2 : R) • f) {w : M} {c : R} (hw : ⁅h, w⁆ = c • w) :
    ∀ p : ℕ, ⁅e, (toEnd R L M f ^ p) w⁆ =
      (toEnd R L M f ^ p) ⁅e, w⁆ + ((p : R) * (c - p + 1)) • (toEnd R L M f ^ (p - 1)) w
  | 0 => by simp
  | p + 1 => by
    rw [Nat.add_sub_cancel]
    induction p with
    | zero =>
      simp only [zero_add, pow_one, pow_zero, one_apply_eq_self, toEnd_apply_apply]
      rw [leibniz_lie e f, hef, hw]
      push_cast
      module
    | succ p ih =>
      have hh := lie_pow_toEnd_eq_smul hw hhf (p + 1)
      simp only [pow_succ', mul_apply_eq_comp, toEnd_apply_apply] at ih hh ⊢
      rw [leibniz_lie e f, hef, hh, ih, lie_add, lie_smul]
      push_cast
      module

end TauCeti
