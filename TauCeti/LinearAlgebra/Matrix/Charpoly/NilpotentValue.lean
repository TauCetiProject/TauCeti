/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring

/-!
# Nilpotent values of characteristic polynomials

Let `M` be a square matrix over a commutative ring `R` with characteristic polynomial `χ`, killed by
a polynomial `p`, and let `ζ` be a root of `p` at which `p'` is a unit. If `χ(ζ)` is nilpotent, then
it is zero (`Matrix.isRoot_charpoly_of_isNilpotent_eval`). Indeed, writing
`p = (X - ζ) (p'(ζ) + (X - ζ) h)` and evaluating at `M` expresses `p'(ζ) (ζ - M)` as a multiple of
`(ζ - M)²`, so `χ(ζ) = det (ζ - M)` is a multiple of its own square.

For `p = X ^ m - 1` with `m` a unit of `R`, this says that the eigenvalues of a matrix of finite
order do not move under infinitesimal deformation: if `ζ ^ m = 1` and `ζ` is an eigenvalue of the
reduction of `M` modulo an ideal of nilpotent elements, then `ζ` is a root of `χ`
(`Matrix.isRoot_charpoly_of_isRoot_charpoly_map`).

## Main results

* `Matrix.isRoot_charpoly_of_isNilpotent_eval`: a nilpotent value of `χ` at a root of `p` at which
  `p'` is a unit is zero, for `p` killing `M`.
* `Matrix.isRoot_charpoly_of_isRoot_charpoly_map`: for `M ^ m = 1`, roots of unity in the spectrum
  lift along ring homomorphisms with nilpotent kernel.
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {M : Matrix n n R}

/-- Let `p` be a polynomial killing `M` and `ζ` a root of `p` at which its derivative is a unit. If
the value at `ζ` of the characteristic polynomial of `M` is nilpotent, then it is zero. -/
theorem isRoot_charpoly_of_isNilpotent_eval {p : R[X]} (hp : aeval M p = 0) {ζ : R}
    (hζ : p.IsRoot ζ) (hζ' : IsUnit (p.derivative.eval ζ))
    (h : IsNilpotent (M.charpoly.eval ζ)) : M.charpoly.IsRoot ζ := by
  set u := p.derivative.eval ζ
  set K := scalar n ζ - M
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hζ
  have hqζ : q.eval ζ = u := by simp [u, hq, derivative_mul]
  obtain ⟨r, hr⟩ := X_sub_C_dvd_sub_C_eval (a := ζ) (p := q)
  have hX : aeval M (X - C ζ) = -K := by
    rw [map_sub, aeval_X, aeval_C, neg_sub, scalar_apply, ← smul_one_eq_diagonal,
      Algebra.algebraMap_eq_smul_one]
  -- Evaluating `p = (X - ζ) (u + (X - ζ) r)` at `M` gives `u K = K (K r(M))`.
  have hK : u • K = K * (K * aeval M r) := by
    have hqM : aeval M q = u • (1 : Matrix n n R) - K * aeval M r := by
      rw [← sub_add_cancel q (C (q.eval ζ)), hr, map_add, map_mul, hX, aeval_C, hqζ,
        Algebra.algebraMap_eq_smul_one, neg_mul, neg_add_eq_sub]
    rw [hq, map_mul, hX, hqM, neg_mul, neg_eq_zero, mul_sub, sub_eq_zero, Matrix.mul_smul,
      Matrix.mul_one] at hp
    exact hp
  -- So `d = χ(ζ)` satisfies `d (uⁿ - d e) = 0`, where the second factor is a unit.
  have hd := congrArg det hK
  rw [det_smul, det_mul, det_mul, ← eval_charpoly, ← sub_eq_zero] at hd
  have hnil : IsNilpotent (M.charpoly.eval ζ * (aeval M r).det) :=
    (Commute.all _ _).isNilpotent_mul_right h
  have hunit : IsUnit (u ^ Fintype.card n - M.charpoly.eval ζ * (aeval M r).det) := by
    rw [sub_eq_add_neg]
    exact hnil.neg.isUnit_add_left_of_commute (hζ'.pow _) (Commute.all _ _)
  exact hunit.mul_left_eq_zero.1 (by rw [← hd]; ring)

/-- **Eigenvalues of matrices of finite order do not move.** Let `f : R →+* S` have kernel
consisting of nilpotent elements, and let `M ^ m = 1` and `ζ ^ m = 1` with `m` a unit of `R`. If
`f ζ` is a root of the characteristic polynomial of the image of `M`, then `ζ` is a root of the
characteristic polynomial of `M`. -/
theorem isRoot_charpoly_of_isRoot_charpoly_map {S : Type*} [CommRing S] {f : R →+* S}
    (hf : RingHom.ker f ≤ nilradical R) {m : ℕ} (hm : IsUnit (m : R)) (hM : M ^ m = 1) {ζ : R}
    (hζ : ζ ^ m = 1) (h : (M.map f).charpoly.IsRoot (f ζ)) : M.charpoly.IsRoot ζ := by
  refine isRoot_charpoly_of_isNilpotent_eval (p := X ^ m - 1) (by simp [hM]) (by simp [hζ]) ?_
    (mem_nilradical.1 (hf ?_))
  · rcases eq_or_ne m 0 with rfl | hm0
    · have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa using hm))
      exact isUnit_of_subsingleton _
    · simpa [derivative_X_pow] using And.intro hm ((IsUnit.of_pow_eq_one hζ hm0).pow (m - 1))
  · rwa [RingHom.mem_ker, ← eval_map_apply, ← charpoly_map]

end Matrix
