/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Hecke polynomials on the image of a lift

A Hecke polynomial on forms is evaluated with the reciprocal convention: the term for the
`i`-th Hecke operator has degree `i`. When the eigenvalue polynomials of a lift acquire a
common `q`-Pochhammer factor, the evaluated operators intertwine up to that factor. At each
root of the common factor the evaluated operator kills the entire range of the lift, not just
images of eigenvectors. No injectivity of the lift is needed.

The extra factor and the application to range annihilation are those of
`New.DescentPair.hasHeckePolynomial_thetaLift` and
`New.Data.heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero` in
[lsernau/grh-lean, `New/Determinant/Norms/AdjointThetaLift.lean`][adjoint-theta-lift].

[adjoint-theta-lift]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Norms/AdjointThetaLift.lean
-/

public section

open Polynomial

namespace TauCeti

/-- The reciprocal `GL n` Hecke polynomial, reflected in degree `n` even when its leading
coefficient vanishes. -/
theorem reflect_glnHeckePolynomial {A : Type*} [Ring A] {n : ℕ}
    (q : A) (T : Fin (n + 1) → A) :
    (glnHeckePolynomial n q T).reflect n =
      ∑ i : Fin (n + 1), C ((-1) ^ (i : ℕ) * q ^ (i : ℕ).choose 2 * T i) * X ^ (i : ℕ) := by
  let r : A[X] →+ A[X] := ⟨⟨reflect n, reflect_zero⟩, fun p p' ↦ reflect_add p p' n⟩
  calc
    _ = ∑ i : Fin (n + 1), r (C ((-1) ^ (i : ℕ) * q ^ (i : ℕ).choose 2 * T i) * X ^ (n - i)) :=
      (congrArg r (glnHeckePolynomial_def q T)).trans (map_sum r _ _)
    _ = _ := Finset.sum_congr rfl fun i _ ↦
      (reflect_C_mul_X_pow n (n - i)).trans
        (by rw [revAt_le (Nat.sub_le ..), Nat.sub_sub_self i.is_le])

section Operator

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Evaluate the reciprocal Hecke polynomial at `x`, giving an endomorphism of the form space.
The term for the operator `T i` is scaled by `(-x)^i * q^(i.choose 2)`. -/
noncomputable def glnHeckePolynomialOperator {n : ℕ} (q : R) (T : Fin (n + 1) → Module.End R V)
    (x : R) : Module.End R V :=
  ((glnHeckePolynomial n (algebraMap R (Module.End R V) q) T).reflect n).eval₂
    (RingHom.id _) (algebraMap R (Module.End R V) x)

/-- The evaluated operator acts by the weighted sum of the given Hecke actions. -/
theorem glnHeckePolynomialOperator_apply {n : ℕ} (q : R) (T : Fin (n + 1) → Module.End R V)
    (x : R) (v : V) :
    glnHeckePolynomialOperator q T x v =
      ∑ i : Fin (n + 1), ((-1) ^ (i : ℕ) * q ^ (i : ℕ).choose 2 * x ^ (i : ℕ)) • T i v := by
  rw [glnHeckePolynomialOperator, reflect_glnHeckePolynomial, eval₂_finsetSum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval₂_mul_noncomm _ _ (fun j ↦ by
    rw [RingHom.id_apply]
    exact Algebra.commute_algebraMap_right _ _)]
  have hneg : (-1 : Module.End R V) = algebraMap R (Module.End R V) (-1) := by simp
  simp only [eval₂_C, RingHom.id_apply, eval₂_X_pow, hneg, ← map_pow, mul_apply_eq_comp,
    Module.algebraMap_end_apply, map_smul, smul_smul]
  congr 1
  ring

/-- On a simultaneous eigenvector the evaluated operator acts by the scalar reciprocal
polynomial of its eigenvalues. The formula also holds on the zero vector. -/
theorem glnHeckePolynomialOperator_apply_of_forall_apply_eq_smul {n : ℕ} (q : R)
    (T : Fin (n + 1) → Module.End R V) (x : R) {v : V} {t : Fin (n + 1) → R}
    (ht : ∀ i, T i v = t i • v) :
    glnHeckePolynomialOperator q T x v = ((glnHeckePolynomial n q t).reflect n).eval x • v := by
  rw [glnHeckePolynomialOperator_apply, reflect_glnHeckePolynomial, eval_finsetSum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ht, smul_smul]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  congr 1
  ring

/-- If the reciprocal Hecke polynomial of each lifted generator has the same extra
`q`-Pochhammer factor and the same rescaling `c` of its source polynomial, then the evaluated
Hecke operators intertwine through `L` with that factor and rescaling. The generators need not
be independent, and a generator may be killed by `L`. -/
theorem glnHeckePolynomialOperator_comp_eq_smul_of_eigenvalue_factorization
    {ι : Type*} {n N r : ℕ} (L : V →ₗ[R] W) {q α c : R} {b : ι → V}
    (hb : Submodule.span R (Set.range b) = ⊤)
    {T : Fin (n + 1) → Module.End R V} {U : Fin (N + 1) → Module.End R W}
    {t : ι → Fin (n + 1) → R} {u : ι → Fin (N + 1) → R}
    (hT : ∀ j i, T i (b j) = t j i • b j) (hU : ∀ j i, U i (L (b j)) = u j i • L (b j))
    (hfactor : ∀ j, (glnHeckePolynomial N q (u j)).reflect N =
      qPochhammer (C α * X) (C q) r * ((glnHeckePolynomial n q (t j)).reflect n).comp (C c * X))
    (x : R) :
    (glnHeckePolynomialOperator q U x).comp L =
      qPochhammer (α * x) q r • L.comp (glnHeckePolynomialOperator q T (c * x)) := by
  apply LinearMap.ext_on_range hb
  intro j
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    glnHeckePolynomialOperator_apply_of_forall_apply_eq_smul q U x (hU j),
    glnHeckePolynomialOperator_apply_of_forall_apply_eq_smul q T (c * x) (hT j),
    hfactor, eval_mul, eval_qPochhammer, eval_C, eval_X, eval_comp, map_smul, smul_smul]

/-- At a zero of a common `q`-Pochhammer factor of the lifted generators' eigenvalue
polynomials, the target Hecke operator annihilates the image of the lift. Over a field take
`x = (α * q ^ i)⁻¹` for any `i < r` with `α * q ^ i ≠ 0`. In particular `i = r - 1` gives
the last-factor test when `r > 0`. No source Hecke action is needed to deduce annihilation. -/
theorem range_le_ker_glnHeckePolynomialOperator_of_qPochhammer_dvd
    {ι : Type*} {N r : ℕ} (L : V →ₗ[R] W) {q α x : R} {b : ι → V}
    (hb : Submodule.span R (Set.range b) = ⊤)
    {U : Fin (N + 1) → Module.End R W} {u : ι → Fin (N + 1) → R}
    (hU : ∀ j i, U i (L (b j)) = u j i • L (b j))
    (hdvd : ∀ j, qPochhammer (C α * X) (C q) r ∣ (glnHeckePolynomial N q (u j)).reflect N)
    {i : ℕ} (hi : i < r) (hx : (α * x) * q ^ i = 1) :
    LinearMap.range L ≤ LinearMap.ker (glnHeckePolynomialOperator q U x) := by
  rw [LinearMap.range_le_ker_iff]
  apply LinearMap.ext_on_range hb
  intro j
  obtain ⟨p, hp⟩ := hdvd j
  have hz := qPochhammer_eq_zero_of_mul_pow_eq_one hi hx
  simp only [LinearMap.comp_apply,
    glnHeckePolynomialOperator_apply_of_forall_apply_eq_smul q U x (hU j),
    hp, eval_mul, eval_qPochhammer, eval_C, eval_X, hz, zero_mul, zero_smul, LinearMap.zero_apply]

end Operator

end TauCeti
