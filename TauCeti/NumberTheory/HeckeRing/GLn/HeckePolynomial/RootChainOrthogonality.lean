/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.RootChain

import Mathlib.Algebra.Polynomial.Inductions

/-!
# Root-chain orthogonality for `GL n` Hecke polynomials

This file defines `Polynomial.HasRootChain` and derives the orthogonality consequence of
`Module.End.aeval_map_starRingEnd_apply_eq_zero_of_isRoot_glnHeckePolynomial`: when a `GL_N`
Hecke polynomial `P = glnHeckePolynomial (n + 1) q t` has a chain of `k + 1` roots
`d⁻¹, q / d, …, q ^ k / d` whose cofactor divides `R`, any operator `H` preserving a subset `S`
and agreeing in adjointness with `U'` on `S` satisfies
`B (T 0) (aeval H (((X - C (q ^ k)) * R).comp (C d * X)) y) = 0` for all `y ∈ S`.

## Main declarations

* `Polynomial.HasRootChain`: `P(dX)` factors as `(∏ i < t, (X - q ^ i)) * S` with `S ∣ e`.
* `Polynomial.HasRootChain.of_dvd`: monotonicity in the bounding polynomial `e`.
* `Polynomial.HasRootChain.zero_iff`: a length-`0` root chain is equivalent to `P(dX) ∣ e`.
* `Polynomial.HasRootChain.isRoot`: every `d * q ^ i` (`i < t`) is a root of `P`.
* `Polynomial.HasRootChain.exists_eq_prod_mul_comp`: unscaling `P(d'X)` when `d * d' = 1`.
* `LinearMap.apply_aeval_map_apply_eq_apply_aeval_of_mem`: sesquilinear polynomial adjointness
  restricted to an operator-invariant subset `S`.
* `Module.End.apply_aeval_comp_eq_zero_of_hasRootChain`: orthogonality of `T 0` to
  `((dX - q ^ k) * R(dX))(H) y` for `y ∈ S`.

## References

* J. Bernstein, *P-invariant distributions on GL(N) and the classification of unitary
  representations of GL(N) (non-Archimedean case)*, Lecture Notes in Math. 1041, Springer, 1984,
  pp. 50–102.
* M. Tadić, *Classification of unitary representations in irreducible representations of general
  linear group (non-Archimedean case)*, Ann. Sci. Éc. Norm. Supér. (4) 19 (1986), 335–382.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/LocalGL/SphericalChainLemma.lean`
(`New.Patching.HasRootChain`, `New.Patching.adjoint_aeval_map_starRingEnd`, and the orthogonality
half of `New.Patching.chain_lemma` / `New.Patching.pairing_aeval_heckeCoset_eq_zero`).
-/

public section

open ComplexOrder Finset Module Polynomial TauCeti

namespace Polynomial

section HasRootChain

variable {R : Type*} [CommRing R]

/-- A polynomial `P` has a root chain of length `t` at scale `d` with ratio `q` and cofactor
dividing `e` if `P(dX) = (∏ i ∈ range t, (X - q ^ i)) * S` for some `S ∣ e`. -/
def HasRootChain (P e : R[X]) (q d : R) (t : ℕ) : Prop :=
  ∃ S : R[X], P.comp (C d * X) = (∏ i ∈ range t, (X - C (q ^ i))) * S ∧ S ∣ e

/-- Monotonicity of `Polynomial.HasRootChain` in the divisor bound `e`. -/
theorem HasRootChain.of_dvd {P e₁ e₂ : R[X]} {q d : R} {t : ℕ}
    (h : P.HasRootChain e₁ q d t) (hdvd : e₁ ∣ e₂) : P.HasRootChain e₂ q d t :=
  let ⟨S, hS, hSe⟩ := h
  ⟨S, hS, hSe.trans hdvd⟩

/-- A root chain of length `0` is equivalent to `P(dX) ∣ e`. -/
theorem HasRootChain.zero_iff {P e : R[X]} {q d : R} :
    P.HasRootChain e q d 0 ↔ P.comp (C d * X) ∣ e := by
  simp [HasRootChain]

/-- Every element `d * q ^ i` (`i < t`) of the chain is a root of `P`. -/
theorem HasRootChain.isRoot {P e : R[X]} {q d : R} {t : ℕ}
    (h : P.HasRootChain e q d t) {i : ℕ} (hi : i < t) : P.IsRoot (d * q ^ i) := by
  obtain ⟨S, hS, -⟩ := h
  have hval := congrArg (eval (q ^ i)) hS
  rw [eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_prod,
    prod_eq_zero (mem_range.mpr hi) (by simp), zero_mul] at hval
  exact hval

/-- When `d * d' = 1`, a root chain `P.HasRootChain e q d' t` unscales to a factorization
`P = (∏ i ∈ range t, (C d * X - C (q ^ i))) * S.comp (C d * X)` with `S ∣ e`. -/
theorem HasRootChain.exists_eq_prod_mul_comp {P e : R[X]} {q d d' : R} {t : ℕ}
    (hd : d * d' = 1) (h : P.HasRootChain e q d' t) :
    ∃ S : R[X], P = (∏ i ∈ range t, (C d * X - C (q ^ i))) * S.comp (C d * X) ∧ S ∣ e := by
  obtain ⟨S, hS, hSe⟩ := h
  refine ⟨S, ?_, hSe⟩
  have hcomp := congrArg (·.comp (C d * X)) hS
  have hmul : (C d' * X).comp (C d * X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_comm d' d, hd, map_one, one_mul]
  rw [comp_assoc, hmul, comp_X, mul_comp, prod_comp] at hcomp
  simpa [sub_comp, X_comp, C_comp] using hcomp

end HasRootChain

end Polynomial

namespace LinearMap

/-- If `U'` is left-adjoint to `U` for a `σ`-sesquilinear pairing `B` on a `U`-invariant subset `S`,
and `τ` is a right inverse of `σ`, then `B (aeval U' (G.map τ) a) y = B a (aeval U G y)` for every
polynomial `G`, every `a : V`, and every `y ∈ S`. -/
theorem apply_aeval_map_apply_eq_apply_aeval_of_mem {R V M₂ : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid M₂] [Module R M₂] {σ τ : R →+* R}
    [RingHomInvPair σ τ] (B : V →ₛₗ[σ] V →ₗ[R] M₂) {U U' : Module.End R V} {S : Set V}
    (hS : ∀ y ∈ S, U y ∈ S ∧ ∀ a : V, B (U' a) y = B a (U y))
    (G : R[X]) (a : V) {y : V} (hy : y ∈ S) :
    B (aeval U' (G.map τ) a) y = B a (aeval U G y) := by
  induction G using Polynomial.recOnHorner generalizing a y with
  | M0 => simp
  | MC G c _ _ ih =>
    simp [map_add, Polynomial.map_C, aeval_C, Module.algebraMap_end_apply, ih a hy]
  | MX G _ ih =>
    rw [Polynomial.map_mul, Polynomial.map_X, mul_comm (G.map τ) X, map_mul,
      mul_apply_eq_comp, aeval_X, (hS y hy).right, ih a (hS y hy).left]
    simp [map_mul, aeval_X]

end LinearMap

section Orthogonality

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Root-chain orthogonality for `GL_N` Hecke polynomials.** Under the adjoint-recursion
hypotheses of `Module.End.aeval_map_starRingEnd_apply_eq_zero_of_isRoot_glnHeckePolynomial`, let
`H` preserve a subset `S` and have the same left adjoint `U'` on `S`. If
`P = glnHeckePolynomial (n + 1) (q : ℂ) t` satisfies `P.HasRootChain R (q : ℂ) d⁻¹ (k + 1)` with
`d ≠ 0`, then `T 0` is `B`-orthogonal to `(((X - C (q ^ k)) * R).comp (C d * X))(H) y` for every
`y ∈ S`. -/
theorem Module.End.apply_aeval_comp_eq_zero_of_hasRootChain
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}
    (U U' H : End ℂ V) {S : Set V} {n : ℕ} {q : ℝ} {t : Fin (n + 2) → ℂ} (T : Fin (n + 1) → V)
    (hB : ∀ f ≠ (0 : V), 0 < B f f)
    (adj : ∀ a y : V, B (U' a) y = B a (U y))
    (hH : ∀ y ∈ S, H y ∈ S ∧ ∀ a : V, B (U' a) y = B a (H y))
    (hq : 1 < q) (ht_zero : t 0 • T 0 = T 0) (ht_last : t (Fin.last (n + 1)) ≠ 0)
    (rec_U : ∀ j : Fin n,
      U (T j.castSucc) = (q : ℂ) ^ (j : ℕ) • (t j.succ.castSucc • T 0 - T j.succ))
    (rec_U' : ∀ i : Fin n,
      U' (T i.succ) =
        (q : ℂ) ^ (n - (i : ℕ) - 1) •
          ((t i.succ.castSucc / (q : ℂ) ^ n) • U' (T 0) - T i.castSucc))
    (U'_first : U' (T 0) = (q : ℂ) ^ n • (t (Fin.last (n + 1)))⁻¹ • T (Fin.last n))
    (U_last : U (T (Fin.last n)) = (q : ℂ) ^ n • t (Fin.last (n + 1)) • T 0)
    {d : ℂ} (hd : d ≠ 0) {k : ℕ} {R : ℂ[X]}
    (hchain : (glnHeckePolynomial (n + 1) (q : ℂ) t).HasRootChain R (q : ℂ) d⁻¹ (k + 1))
    {y : V} (hy : y ∈ S) :
    B (T 0) (aeval H (((X - C ((q : ℂ) ^ k)) * R).comp (C d * X)) y) = 0 := by
  obtain ⟨Q, hP, F, rfl⟩ := hchain.exists_eq_prod_mul_comp (mul_inv_cancel₀ hd)
  set G : ℂ[X] := (C d * X - C ((q : ℂ) ^ k)) * Q.comp (C d * X)
  have hroot : (glnHeckePolynomial (n + 1) (q : ℂ) t).IsRoot ((q : ℂ) ^ k / d) := by
    simpa [div_eq_inv_mul] using hchain.isRoot (Nat.lt_succ_self k)
  have hfactor : glnHeckePolynomial (n + 1) (q : ℂ) t =
      (∏ i ∈ range k, (C d * X - C ((q : ℂ) ^ i))) * G := by
    rw [hP, prod_range_succ, mul_assoc]
  have hkilled : aeval U' (G.map (starRingEnd ℂ)) (T 0) = 0 :=
    Module.End.aeval_map_starRingEnd_apply_eq_zero_of_isRoot_glnHeckePolynomial
      U U' T hB adj hq ht_zero ht_last rec_U rec_U' U'_first U_last hd k G hroot hfactor
  have hcomp : ((X - C ((q : ℂ) ^ k)) * (Q * F)).comp (C d * X) = F.comp (C d * X) * G := by
    simp only [G, mul_comp, sub_comp, X_comp, C_comp]
    ring
  rw [hcomp, ← B.apply_aeval_map_apply_eq_apply_aeval_of_mem hH _ (T 0) hy,
    Polynomial.map_mul, map_mul, mul_apply_eq_comp, hkilled, map_zero, map_zero,
    LinearMap.zero_apply]

end Orthogonality
