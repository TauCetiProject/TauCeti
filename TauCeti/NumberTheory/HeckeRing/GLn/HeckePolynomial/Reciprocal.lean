/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic

import Mathlib.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Ring.QPochhammer.Polynomial

/-!
# Reciprocal `GL n` Hecke polynomials and `q`-Pochhammer factorizations

For the integral `GL n` Hecke polynomial `TauCeti.glnHeckePolynomial n q T`, its degree-`n`
reflection `(glnHeckePolynomial n q T).reflect n` is the reciprocal Hecke polynomial
`∑ i, (-1)^i q^{i(i-1)/2} Tᵢ X^i`. Under theta lifts from rank `n` to `n + s`, a `q`-Pochhammer
factorization of reciprocal Hecke polynomials translates via polynomial reflection and
`TauCeti.glnHeckePolynomial_pow_mul_eq_scaleRoots` into a factorization of
`(glnHeckePolynomial (n + s) q T').scaleRoots a`.

## Main results

* `TauCeti.coeff_reflect_glnHeckePolynomial`, `TauCeti.coeff_reflect_glnHeckePolynomial_of_lt`:
  coefficients of the reciprocal Hecke polynomial `(glnHeckePolynomial n q T).reflect n`.
* `TauCeti.reflect_glnHeckePolynomial_comp_C_mul_X`: rescaling `X ↦ a X` on the reciprocal Hecke
  polynomial twists the eigenvalues `Tᵢ ↦ a^i Tᵢ`.
* `TauCeti.glnHeckePolynomial_pow_mul_eq_mul_prod_X_sub_C`,
  `TauCeti.scaleRoots_glnHeckePolynomial_eq_mul_prod_X_sub_C`,
  `TauCeti.scaleRoots_glnHeckePolynomial_eq_mul_prod_X_sub_C_of_eval`: factorization of the
  twisted / root-scaled Hecke polynomial induced by a `q`-Pochhammer relation on reciprocal Hecke
  polynomials.

## Attribution

Adapted and generalized from `New.scaleRoots_heckePoly_eq`
(`src/Lib/GaloisRep/Main/ThetaLift.lean`) of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

open Finset Polynomial

section Ring

variable {A : Type*} [Ring A] {n : ℕ}

/-- The `i`-th coefficient of the reciprocal Hecke polynomial `(glnHeckePolynomial n q T).reflect n`
is `(-1)^i q^{i(i-1)/2} Tᵢ`. -/
theorem coeff_reflect_glnHeckePolynomial (q : A) (T : Fin (n + 1) → A) (i : Fin (n + 1)) :
    ((glnHeckePolynomial n q T).reflect n).coeff i =
      (-1) ^ (i : ℕ) * q ^ (i : ℕ).choose 2 * T i := by
  rw [coeff_reflect, revAt_le i.is_le, coeff_glnHeckePolynomial]

/-- The reciprocal Hecke polynomial `(glnHeckePolynomial n q T).reflect n` has no coefficients
beyond degree `n`. -/
theorem coeff_reflect_glnHeckePolynomial_of_lt (q : A) (T : Fin (n + 1) → A) {k : ℕ} (hk : n < k) :
    ((glnHeckePolynomial n q T).reflect n).coeff k = 0 := by
  rw [coeff_reflect, revAt_eq_self_of_lt hk, coeff_glnHeckePolynomial_of_lt q T hk]

end Ring

section CommRing

variable {A : Type*} [CommRing A]

/-- Substituting `a X` into the reciprocal Hecke polynomial twists the eigenvalues `Tᵢ` by `a^i`. -/
theorem reflect_glnHeckePolynomial_comp_C_mul_X {n : ℕ} (q a : A) (T : Fin (n + 1) → A) :
    ((glnHeckePolynomial n q T).reflect n).comp (C a * X) =
      (glnHeckePolynomial n q fun i ↦ a ^ (i : ℕ) * T i).reflect n := by
  ext k
  rw [comp_C_mul_X_coeff]
  rcases le_or_gt k n with hk | hk
  · let i : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    rw [show k = (i : ℕ) from rfl, coeff_reflect_glnHeckePolynomial,
      coeff_reflect_glnHeckePolynomial]
    ring
  · rw [coeff_reflect_glnHeckePolynomial_of_lt q T hk, zero_mul,
      coeff_reflect_glnHeckePolynomial_of_lt q _ hk]

/-- If the reciprocal Hecke polynomial of `T'` factors as the rescaled reciprocal Hecke polynomial
of `T` times a `q`-Pochhammer factor, with `μ * a = 1`, then twisting `T'` by `a^i` factors as
`glnHeckePolynomial n q T * ∏ l ∈ range s, (X - C (ν * a * q ^ l))`. -/
theorem glnHeckePolynomial_pow_mul_eq_mul_prod_X_sub_C {q μ ν a : A} {n s : ℕ}
    {T : Fin (n + 1) → A} {T' : Fin (n + s + 1) → A}
    (h_rec : (glnHeckePolynomial (n + s) q T').reflect (n + s) =
      ((glnHeckePolynomial n q T).reflect n).comp (C μ * X) *
        qPochhammer (C ν * X) (C q) s)
    (h_scale : μ * a = 1) :
    (glnHeckePolynomial (n + s) q fun i ↦ a ^ (i : ℕ) * T' i) =
      glnHeckePolynomial n q T * ∏ l ∈ range s, (X - C (ν * a * q ^ l)) := by
  have h_comp : ((glnHeckePolynomial (n + s) q T').reflect (n + s)).comp (C a * X) =
      (glnHeckePolynomial n q T).reflect n * qPochhammer (C (ν * a) * X) (C q) s := by
    rw [h_rec, mul_comp]
    have h1 : (((glnHeckePolynomial n q T).reflect n).comp (C μ * X)).comp (C a * X) =
        (glnHeckePolynomial n q T).reflect n := by
      simp only [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, h_scale,
        map_one, one_mul, comp_X]
    have h2 : (qPochhammer (C ν * X) (C q) s).comp (C a * X) =
        qPochhammer (C (ν * a) * X) (C q) s := by
      have hmap := TauCeti.map_qPochhammer (compRingHom (C a * X)) (C ν * X) (C q) s
      simp only [coe_compRingHom, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul] at hmap
      exact hmap
    rw [h1, h2]
  have h_ref := congrArg (reflect (n + s))
    ((reflect_glnHeckePolynomial_comp_C_mul_X q a T').symm.trans h_comp)
  rw [reflect_reflect, reflect_mul _ _
    (natDegree_reflect_le_of_natDegree_le (natDegree_glnHeckePolynomial_le q T))
    (natDegree_qPochhammer_le _ q s), reflect_reflect, reflect_qPochhammer] at h_ref
  exact h_ref

/-- Under the hypotheses of `TauCeti.glnHeckePolynomial_pow_mul_eq_mul_prod_X_sub_C` and
`T' 0 ≠ 0`, `(glnHeckePolynomial (n + s) q T').scaleRoots a` factors as
`glnHeckePolynomial n q T * ∏ l ∈ range s, (X - C (ν * a * q ^ l))`. -/
theorem scaleRoots_glnHeckePolynomial_eq_mul_prod_X_sub_C {q μ ν a : A} {n s : ℕ}
    {T : Fin (n + 1) → A} {T' : Fin (n + s + 1) → A}
    (hT' : T' 0 ≠ 0)
    (h_rec : (glnHeckePolynomial (n + s) q T').reflect (n + s) =
      ((glnHeckePolynomial n q T).reflect n).comp (C μ * X) *
        qPochhammer (C ν * X) (C q) s)
    (h_scale : μ * a = 1) :
    (glnHeckePolynomial (n + s) q T').scaleRoots a =
      glnHeckePolynomial n q T * ∏ l ∈ range s, (X - C (ν * a * q ^ l)) := by
  rw [← glnHeckePolynomial_pow_mul_eq_scaleRoots hT' a]
  exact glnHeckePolynomial_pow_mul_eq_mul_prod_X_sub_C h_rec h_scale

/-- Pointwise evaluation form of `TauCeti.scaleRoots_glnHeckePolynomial_eq_mul_prod_X_sub_C` over
an infinite integral domain. -/
theorem scaleRoots_glnHeckePolynomial_eq_mul_prod_X_sub_C_of_eval [IsDomain A] [Infinite A]
    {q μ ν a : A} {n s : ℕ} {T : Fin (n + 1) → A} {T' : Fin (n + s + 1) → A}
    (hT' : T' 0 ≠ 0)
    (h_eval : ∀ x : A, ((glnHeckePolynomial (n + s) q T').reflect (n + s)).eval x =
      ((glnHeckePolynomial n q T).reflect n).eval (μ * x) * qPochhammer (ν * x) q s)
    (h_scale : μ * a = 1) :
    (glnHeckePolynomial (n + s) q T').scaleRoots a =
      glnHeckePolynomial n q T * ∏ l ∈ range s, (X - C (ν * a * q ^ l)) := by
  refine scaleRoots_glnHeckePolynomial_eq_mul_prod_X_sub_C hT' ?_ h_scale
  refine eq_of_infinite_eval_eq _ _ <| Set.infinite_univ.mono fun x _ ↦ ?_
  simpa only [Set.mem_ofPred_eq, eval_mul, eval_comp, eval_qPochhammer, eval_C, eval_X] using
    h_eval x

end CommRing

end TauCeti
