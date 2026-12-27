/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Trace

/-!
# The trace and determinant as coefficients of the characteristic polynomial

The trace of an endomorphism of a finite free module is minus the next coefficient of its
characteristic polynomial (`LinearMap.trace_eq_neg_charpoly_nextCoeff`), Mathlib's
`Matrix.trace_eq_neg_charpoly_nextCoeff` read in a basis. For finitely many endomorphisms `f i`
and multiplicities `c i`, the weighted sum `∑ i, c i • trace (f i)` is therefore minus the next
coefficient of `∏ i, (f i).charpoly ^ c i` (`LinearMap.sum_nsmul_trace_eq_neg_nextCoeff_prod`).
Since the determinant is likewise read off the characteristic polynomial (Mathlib's
`LinearMap.det_eq_sign_charpoly_coeff`), two endomorphisms of possibly different finite free modules
with the same characteristic polynomial have the same trace and the same determinant
(`LinearMap.trace_eq_of_charpoly_eq`, `LinearMap.det_eq_of_charpoly_eq`). More generally, if the
characteristic polynomial of `f` is that of `g` mapped along `K → L` and raised to the power `m`,
the trace and determinant of `f` are the images of `m • trace g` and `(det g) ^ m`.

## Main results

* `LinearMap.trace_eq_neg_charpoly_nextCoeff`: `trace f = -f.charpoly.nextCoeff`.
* `LinearMap.nextCoeff_charpoly_mul_prod_X_sub_C`:
  `(f.charpoly * ∏ l ∈ s, (X - C (a l))).nextCoeff = -trace f - ∑ l ∈ s, a l`.
* `LinearMap.sum_nsmul_trace_eq_neg_nextCoeff_prod`:
  `∑ i, c i • trace (f i) = -(∏ i, (f i).charpoly ^ c i).nextCoeff`.
* `LinearMap.trace_eq_of_charpoly_eq`, `LinearMap.det_eq_of_charpoly_eq`: endomorphisms with the
  same characteristic polynomial have the same trace and determinant.
* `LinearMap.trace_eq_nsmul_algebraMap_trace_of_charpoly_eq_map_pow`,
  `LinearMap.det_eq_algebraMap_det_pow_of_charpoly_eq_map_pow`: if `χ_f` is the image of `χ_g ^ m`
  under a ring map `K → L`, then `trace f = m • trace g` and `det f = (det g) ^ m`.
-/

public section

namespace LinearMap

/-- The trace of an endomorphism of a finite free module is minus the next coefficient of its
characteristic polynomial (Mathlib's `Matrix.trace_eq_neg_charpoly_nextCoeff`, read in a basis). -/
theorem trace_eq_neg_charpoly_nextCoeff {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] (f : Module.End R M) :
    LinearMap.trace R M f = -f.charpoly.nextCoeff := by
  rw [LinearMap.trace_eq_matrix_trace R (Module.Free.chooseBasis R M),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]

/-- The next coefficient of `f.charpoly * ∏ l ∈ s, (X - C (a l))` is `-trace f - ∑ l ∈ s, a l`. -/
theorem nextCoeff_charpoly_mul_prod_X_sub_C {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (f : Module.End R M) (s : Finset ι)
    (a : ι → R) :
    (f.charpoly * ∏ l ∈ s, (Polynomial.X - Polynomial.C (a l))).nextCoeff =
      -LinearMap.trace R M f - ∑ l ∈ s, a l := by
  rw [f.charpoly_monic.nextCoeff_mul (Polynomial.monic_prod_X_sub_C _ _),
    Polynomial.prod_X_sub_C_nextCoeff, trace_eq_neg_charpoly_nextCoeff, neg_neg, sub_eq_add_neg]

/-- The trace of an endomorphism of a finite free module of positive rank over a nontrivial
commutative ring is minus the `(Module.finrank R M - 1)`-th coefficient of its characteristic
polynomial. -/
theorem trace_eq_neg_charpoly_coeff_finrank_sub_one {R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (hpos : 0 < Module.finrank R M) (f : Module.End R M) :
    LinearMap.trace R M f = -f.charpoly.coeff (Module.finrank R M - 1) := by
  rw [trace_eq_neg_charpoly_nextCoeff,
    Polynomial.nextCoeff_of_natDegree_pos (f.charpoly_natDegree ▸ hpos), f.charpoly_natDegree]

/-- For finitely many endomorphisms `f i` of finite free modules and multiplicities `c i`, the
weighted trace `∑ i, c i • trace (f i)` is minus the next coefficient of
`∏ i, (f i).charpoly ^ c i`. -/
theorem sum_nsmul_trace_eq_neg_nextCoeff_prod {R ι : Type*} [CommRing R]
    [Fintype ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)] (f : ∀ i, Module.End R (M i))
    (c : ι → ℕ) :
    ∑ i, c i • LinearMap.trace R (M i) (f i) = -(∏ i, (f i).charpoly ^ c i).nextCoeff := by
  rw [Polynomial.Monic.nextCoeff_prod _ _ fun i _ => (charpoly_monic _).pow _,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(charpoly_monic _).nextCoeff_pow, trace_eq_neg_charpoly_nextCoeff, smul_neg]

section CharpolyEq

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
  {f : Module.End R M} {g : Module.End R N}

/-- Endomorphisms of finite free modules with the same characteristic polynomial have the same
trace; the first-power case of `LinearMap.trace_pow_eq_of_charpoly_eq`. -/
theorem trace_eq_of_charpoly_eq (h : f.charpoly = g.charpoly) :
    LinearMap.trace R M f = LinearMap.trace R N g := by
  rw [trace_eq_neg_charpoly_nextCoeff, trace_eq_neg_charpoly_nextCoeff, h]

/-- Endomorphisms of finite free modules with the same characteristic polynomial have the same
determinant. -/
theorem det_eq_of_charpoly_eq (h : f.charpoly = g.charpoly) : f.det = g.det := by
  nontriviality R
  rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, ← f.charpoly_natDegree,
    ← g.charpoly_natDegree, h]

end CharpolyEq

section CharpolyEqMapPow

open Polynomial

variable {K L M N : Type*} [CommRing K] [CommRing L] [Nontrivial L] [Algebra K L]
  [AddCommGroup M] [Module L M] [Module.Free L M] [Module.Finite L M]
  [AddCommGroup N] [Module K N] [Module.Free K N] [Module.Finite K N]
  {f : Module.End L M} {g : Module.End K N} {m : ℕ}

/-- If the characteristic polynomial of `f` is that of `g`, mapped along `K → L`, to the power `m`,
then the trace of `f` is `m` times the image of the trace of `g`. -/
theorem trace_eq_nsmul_algebraMap_trace_of_charpoly_eq_map_pow
    (h : f.charpoly = g.charpoly.map (algebraMap K L) ^ m) :
    LinearMap.trace L M f = m • algebraMap K L (LinearMap.trace K N g) := by
  rw [trace_eq_neg_charpoly_nextCoeff, h, (g.charpoly_monic.map _).nextCoeff_pow,
    nextCoeff_map_eq_of_isUnit_leadingCoeff _ (g.charpoly_monic.leadingCoeff ▸ isUnit_one),
    trace_eq_neg_charpoly_nextCoeff, map_neg, smul_neg]

/-- If the characteristic polynomial of `f` is that of `g`, mapped along `K → L`, to the power `m`,
then the determinant of `f` is the image of the determinant of `g` to the power `m`. -/
theorem det_eq_algebraMap_det_pow_of_charpoly_eq_map_pow
    (h : f.charpoly = g.charpoly.map (algebraMap K L) ^ m) :
    f.det = algebraMap K L g.det ^ m := by
  have : Nontrivial K := (algebraMap K L).domain_nontrivial
  have hdim : Module.finrank L M = m * Module.finrank K N := by
    rw [← f.charpoly_natDegree, h, (g.charpoly_monic.map _).natDegree_pow,
      g.charpoly_monic.natDegree_map, g.charpoly_natDegree]
  simp [det_eq_sign_charpoly_coeff, h, hdim, coeff_zero_eq_eval_zero, aeval_def, eval₂_at_zero,
    mul_pow, pow_mul']

end CharpolyEqMapPow

end LinearMap
