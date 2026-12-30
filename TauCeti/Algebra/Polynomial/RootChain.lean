/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.Roots

/-!
# Geometric root chains of polynomials

This file defines the predicate `Polynomial.HasRootChain`, asserting that a scaled polynomial
`P(dX)` factors as a geometric chain `(∏ i ∈ Finset.range t, (X - C (q ^ i))) * S` whose cofactor
`S` divides a bounding polynomial `e`, and proves its basic algebraic properties over any
commutative ring. Over a commutative ring without zero divisors, the geometric chain factor
divides `P(dX)` exactly when all the corresponding scaled points are roots of `P`, provided the
chain powers are distinct.

## Main declarations

* `Polynomial.HasRootChain`: `P(dX)` factors as `(∏ i < t, (X - q ^ i)) * S` with `S ∣ e`.
* `Polynomial.hasRootChain_iff`: characterization lemma for `Polynomial.HasRootChain`.
* `Polynomial.HasRootChain.of_dvd`: monotonicity in the bounding polynomial `e`.
* `Polynomial.HasRootChain.zero_iff`: a length-`0` root chain is equivalent to `P(dX) ∣ e`.
* `Polynomial.HasRootChain.isRoot`: every `d * q ^ i` (`i < t`) is a root of `P`.
* `Polynomial.prod_X_sub_C_pow_dvd_comp_iff`: divisibility by the distinct chain factors is
  equivalent to vanishing at all the scaled chain points.
* `Polynomial.HasRootChain.exists_eq_prod_mul_comp`: unscaling `P(d'X)` when `d * d' = 1`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/LocalGL/SphericalChainLemma.lean`
(`New.Patching.HasRootChain`).
-/

public section

open Finset

namespace Polynomial

section HasRootChain

variable {R : Type*} [CommRing R]

/-- A polynomial `P` has a root chain of length `t` at scale `d` with ratio `q` and cofactor
dividing `e` if `P(dX) = (∏ i ∈ range t, (X - q ^ i)) * S` for some `S ∣ e`. -/
def HasRootChain (P e : R[X]) (q d : R) (t : ℕ) : Prop :=
  ∃ S : R[X], P.comp (C d * X) = (∏ i ∈ range t, (X - C (q ^ i))) * S ∧ S ∣ e

/-- Characterization of `Polynomial.HasRootChain`. -/
theorem hasRootChain_iff {P e : R[X]} {q d : R} {t : ℕ} :
    P.HasRootChain e q d t ↔
      ∃ S : R[X], P.comp (C d * X) = (∏ i ∈ range t, (X - C (q ^ i))) * S ∧ S ∣ e :=
  .rfl

/-- Monotonicity of `Polynomial.HasRootChain` in the divisor bound `e`. -/
theorem HasRootChain.of_dvd {P e₁ e₂ : R[X]} {q d : R} {t : ℕ}
    (h : P.HasRootChain e₁ q d t) (hdvd : e₁ ∣ e₂) : P.HasRootChain e₂ q d t :=
  let ⟨S, hS, hSe⟩ := h
  ⟨S, hS, hSe.trans hdvd⟩

/-- A root chain of length `0` is equivalent to `P(dX) ∣ e`. -/
@[simp]
theorem HasRootChain.zero_iff {P e : R[X]} {q d : R} :
    P.HasRootChain e q d 0 ↔ P.comp (C d * X) ∣ e := by
  simp [hasRootChain_iff]

/-- Every element `d * q ^ i` (`i < t`) of the chain is a root of `P`. -/
theorem HasRootChain.isRoot {P e : R[X]} {q d : R} {t : ℕ}
    (h : P.HasRootChain e q d t) {i : ℕ} (hi : i < t) : P.IsRoot (d * q ^ i) := by
  obtain ⟨S, hS, -⟩ := h
  simpa [eval_prod, prod_eq_zero (f := fun x ↦ q ^ i - q ^ x) (mem_range.mpr hi) (sub_self _)]
    using congrArg (eval (q ^ i)) hS

/-- Over a commutative ring without zero divisors, if the powers `q ^ i` for `i < t` are
pairwise distinct, their linear factors have product dividing `P(dX)` exactly when each
`d * q ^ i` is a root of `P`. -/
theorem prod_X_sub_C_pow_dvd_comp_iff [NoZeroDivisors R] {P : R[X]} {q d : R} {t : ℕ}
    (hpow : Set.InjOn (fun i : ℕ ↦ q ^ i) (range t)) :
    (∏ i ∈ range t, (X - C (q ^ i))) ∣ P.comp (C d * X) ↔ ∀ i < t, P.IsRoot (d * q ^ i) := by
  classical
  rw [← Finset.prod_image (f := fun x ↦ X - C x) hpow, Finset.prod_X_sub_C_dvd_iff,
    Finset.forall_mem_image]
  simp only [mem_range, isRoot_comp, eval_mul, eval_C, eval_X]

/-- When `d * d' = 1`, a root chain `P.HasRootChain e q d' t` unscales to a factorization
`P = (∏ i ∈ range t, (C d * X - C (q ^ i))) * S.comp (C d * X)` with `S ∣ e`. -/
theorem HasRootChain.exists_eq_prod_mul_comp {P e : R[X]} {q d d' : R} {t : ℕ}
    (hd : d * d' = 1) (h : P.HasRootChain e q d' t) :
    ∃ S : R[X], P = (∏ i ∈ range t, (C d * X - C (q ^ i))) * S.comp (C d * X) ∧ S ∣ e := by
  obtain ⟨S, hS, hSe⟩ := h
  refine ⟨S, ?_, hSe⟩
  have hmul : (C d' * X).comp (C d * X) = X := by
    simp [← mul_assoc, ← C_mul, mul_comm d' d, hd]
  have hcomp := congrArg (·.comp (C d * X)) hS
  simpa [comp_assoc, hmul, prod_comp] using hcomp

end HasRootChain

end Polynomial
