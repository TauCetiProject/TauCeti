/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Invariant
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.PolynomialFamily

/-!
# Hecke polynomials on the image of a lift

A Hecke polynomial on forms is evaluated with the reciprocal convention: the term for the
`i`-th Hecke operator has degree `i` (`TauCeti.glnHeckePolynomialOperator`). On a simultaneous
eigenvector it acts by the scalar reciprocal polynomial of the eigenvalues. When the eigenvalue
polynomials of a lift `L` acquire a common `q`-Pochhammer factor, the evaluated operators
intertwine through `L` up to that factor
(`LinearMap.glnHeckePolynomialOperator_comp_eq_smul_of_eigenvalue_factorization`). At each `x`
with `α x q ^ i = 1` for some `i < r`, a zero of the factor `1 - α x q ^ i` of the common factor,
the evaluated operator kills the entire range of the lift, not just images of eigenvectors
(`LinearMap.range_le_ker_glnHeckePolynomialOperator_of_qPochhammer_dvd`). Over a ring with zero
divisors the common factor can vanish at other points, which this does not cover. No injectivity
of the lift is needed. An operator commuting with every `T i` commutes with the evaluated Hecke
polynomials of `T` (`TauCeti.commute_glnHeckePolynomialOperator_right`), so those of two families
`T` and `S` commute if every `T i` commutes with every `S j`
(`TauCeti.commute_glnHeckePolynomialOperator`). Over a field,
with `q ≠ 0`, the operators `T i` are recovered from the evaluated Hecke polynomials: a subspace
containing `H(x) v` at `n + 1` distinct points `x` contains every `T i v`
(`TauCeti.apply_mem_of_glnHeckePolynomialOperator_apply_mem`, by
`TauCeti.mem_of_forall_sum_range_pow_smul_mem`), so over an infinite field it suffices that it
contains `H(x) v` for every `x`
(`TauCeti.apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem`).

The extra factor and the application to range annihilation are those of
`New.DescentPair.hasHeckePolynomial_thetaLift` and
`New.Data.heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero` in
`grh/src/New/Determinant/Norms/AdjointThetaLift.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), as adapted in TauCetiProject/TauCeti#50500 by sqrt-of-2.

The recovery of the `T i` is adapted from `New.heckeSplit_mem_of_heckePolyOp` in
`src/Lib/Weil/Unramified/SplitHecke.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from grh-lean), from the complex numbers to any field.
-/

public section

open Polynomial

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

namespace TauCeti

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
  rw [glnHeckePolynomialOperator, reflect_glnHeckePolynomial, eval₂_finsetSum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- scalars commute with every endomorphism, so `eval₂` is multiplicative here
  rw [eval₂_mul_noncomm _ _ (fun j ↦ by
    rw [RingHom.id_apply]
    exact Algebra.commute_algebraMap_right _ _)]
  have hneg : (-1 : Module.End R V) = algebraMap R (Module.End R V) (-1) := by simp
  simp only [eval₂_C, RingHom.id_apply, eval₂_X_pow, hneg, ← map_pow, mul_apply_eq_comp,
    Module.algebraMap_end_apply, map_smul, smul_smul]
  congr 1
  ring

/-- An operator commuting with every `T i` commutes with the evaluated Hecke polynomials of the
family `T`. -/
theorem commute_glnHeckePolynomialOperator_right {n : ℕ} (q : R) {A : Module.End R V}
    {T : Fin (n + 1) → Module.End R V} (h : ∀ i, Commute A (T i)) (x : R) :
    Commute A (glnHeckePolynomialOperator q T x) := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [mul_apply_eq_comp, glnHeckePolynomialOperator_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (LinearMap.congr_fun (h i) v)

/-- Evaluated Hecke polynomials of two families `T` and `S` of operators commute if every `T i`
commutes with every `S j`. -/
theorem commute_glnHeckePolynomialOperator {n m : ℕ} (q q' : R) {T : Fin (n + 1) → Module.End R V}
    {S : Fin (m + 1) → Module.End R V} (h : ∀ i j, Commute (T i) (S j)) (x y : R) :
    Commute (glnHeckePolynomialOperator q T x) (glnHeckePolynomialOperator q' S y) :=
  commute_glnHeckePolynomialOperator_right q' (fun j ↦
    (commute_glnHeckePolynomialOperator_right q (fun i ↦ (h i j).symm) x).symm) y

/-- On a simultaneous eigenvector the evaluated operator acts by the scalar reciprocal
polynomial of its eigenvalues. The formula also holds on the zero vector. -/
theorem glnHeckePolynomialOperator_apply_of_forall_apply_eq_smul {n : ℕ} (q : R)
    (T : Fin (n + 1) → Module.End R V) (x : R) {v : V} {t : Fin (n + 1) → R}
    (ht : ∀ i, T i v = t i • v) :
    glnHeckePolynomialOperator q T x v = ((glnHeckePolynomial n q t).reflect n).eval x • v := by
  rw [glnHeckePolynomialOperator_apply, reflect_glnHeckePolynomial, eval_finsetSum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ht, smul_smul]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  congr 1
  ring

section Field

variable {K : Type*} [Field K] [Module K V]

/-- **The Hecke operators from their Hecke polynomials.** With `q ≠ 0`, if the evaluated Hecke
polynomials `H(x) = ∑ i, (-x)^i q^(i.choose 2) T i` send `v` into a subspace `p` at `n + 1`
distinct points `x j`, then so does every `T i`. -/
theorem apply_mem_of_glnHeckePolynomialOperator_apply_mem {n : ℕ} {q : K} (hq : q ≠ 0)
    {T : Fin (n + 1) → Module.End K V} {p : Submodule K V} {v : V} {x : Fin (n + 1) → K}
    (hx : Function.Injective x) (h : ∀ j, glnHeckePolynomialOperator q T (x j) v ∈ p)
    (i : Fin (n + 1)) : T i v ∈ p := by
  -- `H(y) v = ∑ k < n + 1, y ^ k • u k` with `u k = (-1)^k q^(k.choose 2) • T k v`, so `u i ∈ p`
  -- from the values at the `n + 1` distinct points `x j`
  let u (k : ℕ) : V := if hk : k < n + 1 then ((-1) ^ k * q ^ k.choose 2) • T ⟨k, hk⟩ v else 0
  have hsum (y : K) :
      ∑ k ∈ Finset.range (n + 1), y ^ k • u k = glnHeckePolynomialOperator q T y v := by
    rw [glnHeckePolynomialOperator_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [u, k.isLt, dite_true, Fin.eta, smul_smul]
    ring_nf
  have hu := mem_of_forall_sum_range_pow_smul_mem p hx (fun j ↦ (hsum _).symm ▸ h j) i.isLt
  simp only [u, i.isLt, dite_true, Fin.eta] at hu
  exact (p.smul_mem_iff (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (pow_ne_zero _ hq))).1 hu

variable [Infinite K]

/-- **The Hecke operators from their Hecke polynomials.** Over an infinite field, with `q ≠ 0`, if
the evaluated Hecke polynomials `H(x)` send `v` into a subspace `p` for every `x`, then so does
every `T i`. -/
theorem apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem {n : ℕ} {q : K} (hq : q ≠ 0)
    {T : Fin (n + 1) → Module.End K V} {p : Submodule K V} {v : V}
    (h : ∀ x, glnHeckePolynomialOperator q T x v ∈ p) (i : Fin (n + 1)) : T i v ∈ p :=
  apply_mem_of_glnHeckePolynomialOperator_apply_mem hq
    ((Infinite.natEmbedding K).injective.comp Fin.val_injective) (fun _ ↦ h _) i

/-- Over an infinite field, with `q ≠ 0`, a subspace stable under every evaluated Hecke polynomial
`H(x)` is stable under every `T i`. -/
theorem mem_invtSubmodule_of_forall_glnHeckePolynomialOperator {n : ℕ} {q : K} (hq : q ≠ 0)
    {T : Fin (n + 1) → Module.End K V} {p : Submodule K V}
    (h : ∀ x, p ∈ (glnHeckePolynomialOperator q T x).invtSubmodule) (i : Fin (n + 1)) :
    p ∈ (T i).invtSubmodule :=
  (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun _ hv ↦
    apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem hq
      (fun x ↦ (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 (h x) _ hv) i

end Field

end TauCeti

open TauCeti

namespace LinearMap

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

/-- Let `qPochhammer (α X) q r` divide the eigenvalue polynomials of all lifted generators. At an
`x` with `α * x * q ^ i = 1` for some `i < r`, a zero of the factor `1 - α x q ^ i`, the target
Hecke operator annihilates the range of the lift. Over a field take `x = (α * q ^ i)⁻¹` for any
`i < r` with `α * q ^ i ≠ 0`. No source Hecke action is needed. -/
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

end LinearMap
