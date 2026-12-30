/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic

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

Over a field, reflection turns the inversion formula
`TauCeti.C_coeff_zero_mul_glnHeckePolynomial_comp_C_mul_X` into a statement about roots: if
`T₀ ≠ 0`, `q^{n-1} ≠ 0` and `T'ᵢ Tₙ = T_{n-i}`, as for the images of the Hecke operators under
`[K g K] ↦ [K g⁻¹ K]`, the roots of the Hecke polynomial of `T'` are the `q^{n-1} λ⁻¹` for the
roots `λ` of that of `T`.
This is the root rule relating a Hecke eigensystem to its dual.

## Main results

* `TauCeti.glnHeckePolynomial_pow_mul_eq_mul_prod_X_sub_C`,
  `TauCeti.scaleRoots_glnHeckePolynomial_eq_mul_prod_X_sub_C`,
  `TauCeti.scaleRoots_glnHeckePolynomial_eq_mul_prod_X_sub_C_of_eval`: factorization of the
  twisted / root-scaled Hecke polynomial induced by a `q`-Pochhammer relation on reciprocal Hecke
  polynomials.
* `TauCeti.neg_coeff_pred_glnHeckePolynomial_eq_of_lift_factorization`: the negative
  subleading coefficient from a reciprocal `q`-Pochhammer lift relation.
* `TauCeti.zero_mem_roots_glnHeckePolynomial_iff`: over an integral domain, if `T₀ ≠ 0`, then `0`
  is a root of the Hecke polynomial exactly when `q^{n-1} Tₙ = 0`.
* `TauCeti.roots_glnHeckePolynomial_of_mul_eq_rev`: over a field, if `T₀ ≠ 0` and
  `q^{n-1} ≠ 0`, the root rule `λ ↦ q^{n-1} λ⁻¹` for the inverted Hecke operators.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), §6.3, proof of Theorem 6.3.1.

## Attribution

Adapted and generalized from `New.scaleRoots_heckePoly_eq`
(`src/Lib/GaloisRep/Main/ThetaLift.lean`) of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
The subleading-coefficient formula is adapted from
`New.Selmer.neg_coeff_eq_of_hasLiftHeckePolynomial` in
`src/New/Congruences/GaloisRepresentations/RowsFromEigensystems.lean` of grh-lean (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

open Finset Polynomial

section CommRing

variable {A : Type*} [CommRing A]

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

/-- A `q`-Pochhammer factorization of reciprocal Hecke polynomials determines the negative
subleading coefficient of the target polynomial. The geometric sum is multiplied by the
coefficient `T 0` of `X^n` in the source polynomial, which is one for a normalized eigensystem. -/
theorem neg_coeff_pred_glnHeckePolynomial_eq_of_lift_factorization {q μ ν : A} {n N s : ℕ}
    {T : Fin (n + 1) → A} {U : Fin (N + 1) → A} (hn : 0 < n) (hN : 0 < N)
    (hfactor : (glnHeckePolynomial N q U).reflect N =
      ((glnHeckePolynomial n q T).reflect n).comp (C μ * X) *
        qPochhammer (C ν * X) (C q) s) :
    -(glnHeckePolynomial N q U).coeff (N - 1) =
      μ * T ⟨1, Nat.succ_lt_succ hn⟩ + (ν * ∑ l ∈ range s, q ^ l) * T 0 := by
  have h0 : ((glnHeckePolynomial n q T).reflect n).coeff 0 = T 0 := by
    simp
  have h1 : ((glnHeckePolynomial n q T).reflect n).coeff 1 = -T ⟨1, Nat.succ_lt_succ hn⟩ := by
    simpa [show Nat.choose 1 2 = 0 by decide] using
      coeff_reflect_glnHeckePolynomial q T ⟨1, Nat.succ_lt_succ hn⟩
  rw [← revAt_le hN, ← coeff_reflect, hfactor, mul_coeff_one]
  simp [h0, h1, coeff_one_qPochhammer_C_mul_X]
  ring

/-- **The root `0` of a Hecke polynomial.** Over an integral domain, if `T₀ ≠ 0`, then `0` is a
root of the Hecke polynomial exactly when its constant coefficient `(-1)^n q^{n(n-1)/2} Tₙ`
vanishes, that is when `Tₙ = 0`, or when `n ≥ 2` and `q = 0`. -/
theorem zero_mem_roots_glnHeckePolynomial_iff [IsDomain A] {n : ℕ} {q : A} {T : Fin (n + 1) → A}
    (hT : T 0 ≠ 0) :
    0 ∈ (glnHeckePolynomial n q T).roots ↔ q ^ (n - 1) = 0 ∨ T (Fin.last n) = 0 := by
  have hP : glnHeckePolynomial n q T ≠ 0 := fun h ↦ hT <| by
    rw [← leadingCoeff_glnHeckePolynomial (q := q) hT, h, leadingCoeff_zero]
  -- both `q ^ n.choose 2` and `q ^ (n - 1)` are `1` for `n ≤ 1`, and vanish iff `q = 0` otherwise
  have hpow : q ^ n.choose 2 = 0 ↔ q ^ (n - 1) = 0 := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rw [Nat.choose_eq_zero_of_lt hn, show n - 1 = 0 by omega]
    · rw [pow_eq_zero_iff (Nat.choose_pos hn).ne', pow_eq_zero_iff (by omega)]
  rw [mem_roots hP, IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_zero_glnHeckePolynomial,
    mul_eq_zero, mul_eq_zero, ← hpow, or_iff_right (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))]

end CommRing

section Field

variable {K : Type*} [Field K] {n : ℕ} {q : K} {T : Fin (n + 1) → K}

/-- **Roots of the dual Hecke polynomial.** Over a field, let `T'` satisfy `T'ᵢ Tₙ = T_{n-i}`,
as do the images `Tₙ⁻¹ T_{n-i}` of the Hecke operators `Tᵢ` under the involution
`[K g K] ↦ [K g⁻¹ K]`. If `T₀ ≠ 0` and `q^{n-1} ≠ 0`, the roots of the Hecke polynomial of `T'`
are the `q^{n-1} λ⁻¹` for the roots `λ` of the Hecke polynomial of `T`, with multiplicity; these
`λ` are nonzero (`TauCeti.zero_mem_roots_glnHeckePolynomial_iff`). This is the effect on
geometric Frobenius eigenvalues of passing from a Galois representation `r` to `r^∨ ⊗ ε^{1-n}`. -/
theorem roots_glnHeckePolynomial_of_mul_eq_rev (hq : q ^ (n - 1) ≠ 0) (hT : T 0 ≠ 0)
    {T' : Fin (n + 1) → K} (hT' : ∀ i, T' i * T (Fin.last n) = T i.rev) :
    (glnHeckePolynomial n q T').roots =
      (glnHeckePolynomial n q T).roots.map fun x ↦ q ^ (n - 1) * x⁻¹ := by
  -- `Tₙ ≠ 0`, since `T'ₙ Tₙ = T₀`
  have hTn : T (Fin.last n) ≠ 0 := fun h ↦ hT <| by
    rw [← Fin.rev_last, ← hT' (Fin.last n), h, mul_zero]
  have hP : glnHeckePolynomial n q T ≠ 0 :=
    leadingCoeff_ne_zero.1 (by rwa [leadingCoeff_glnHeckePolynomial hT])
  have hc : (glnHeckePolynomial n q T).coeff 0 ≠ 0 := fun h ↦
    not_or.2 ⟨hq, hTn⟩ <| (zero_mem_roots_glnHeckePolynomial_iff hT).1 <|
      (mem_roots hP).2 (by rwa [IsRoot.def, ← coeff_zero_eq_eval_zero])
  have hb : q ^ (n * (n - 1)) ≠ 0 := by
    rw [mul_comm, pow_mul]
    exact pow_ne_zero _ hq
  -- `P(0) P'(q^{n-1} X) = q^{n(n-1)} X^n P(1/X)`, and `X^n P(1/X)` is the reversal of `P`
  have hroots : ((glnHeckePolynomial n q T').comp (C (q ^ (n - 1)) * X + C 0)).roots =
      (glnHeckePolynomial n q T).roots.map (·⁻¹) := by
    have h := congrArg roots (C_coeff_zero_mul_glnHeckePolynomial_comp_C_mul_X q T hT')
    rw [roots_C_mul _ hc, roots_C_mul _ hb] at h
    rw [map_zero, add_zero, h, ← roots_reverse hc, reverse, natDegree_glnHeckePolynomial hT]
  rw [← map_roots_comp_C_mul_X_add_C _ _ 0 (Ne.isUnit hq), hroots, Multiset.map_map]
  simp only [Function.comp_def, add_zero]

end Field

end TauCeti
