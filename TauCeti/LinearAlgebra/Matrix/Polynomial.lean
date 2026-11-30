/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Polynomial evaluation on matrices, intertwining, and fixed-point lifting

Basic compatibility lemmas for evaluating polynomials at matrices and algebras with star
structures: compatibility of `Polynomial.aeval` with `star`, intertwining of matrix polynomials
across rectangular matrices, commutativity of `aeval x w`ᴴ and `aeval x z` for star-normal
matrices `x`, and lifting `σ`-fixed elements of `GL n S` along an injective ring homomorphism.

## Main results

* `Polynomial.star_aeval`: in a star algebra with compatible scalar star (`[StarModule R A]`),
  `star (aeval x q) = aeval (star x) (q.map (starRingEnd R))`.
* `Matrix.mul_aeval_eq_aeval_mul`: if `c * x = y * c` for a rectangular matrix `c`, then
  `c * aeval x q = aeval y q * c` for every polynomial `q`.
* `Matrix.commute_conjTranspose_aeval`: for a star-normal matrix `x`, `(aeval x w)ᴴ` commutes
  with `aeval x z`.
* `Matrix.GeneralLinearGroup.exists_map_eq_of_map_eq_self`: an element of `GL n S` fixed by a ring
  endomorphism `σ` lifts along any injective `ψ : R →+* S` whose range contains the fixed points
  of `σ`.

## Provenance

Adapted from `New.star_aeval`, `New.aeval_semiconj`, `New.commute_conjTranspose_aeval`, and
`New.exists_gl_map_eq_of_fixed` in `grh/src/Lib/General/LinearAlgebra/MatrixPolynomials.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/MatrixPolynomials.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), weakened from `[CommRing R]` to
`[CommSemiring R]` where possible.
-/

public section

namespace Polynomial

/-- For an `R`-algebra `A` with compatible star structures, the star of `aeval x q` is the value
at `star x` of the polynomial obtained from `q` by applying `starRingEnd R` to its coefficients. -/
theorem star_aeval {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A]
    [Algebra R A] [StarModule R A] (x : A) (q : R[X]) :
    star (aeval x q) = aeval (star x) (q.map (starRingEnd R)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial i a =>
    simp only [Polynomial.map_monomial, aeval_monomial, ← Algebra.smul_def, star_smul, star_pow,
      starRingEnd_apply]

end Polynomial

namespace Matrix

open Polynomial

section

variable {R : Type*} [CommSemiring R]

/-- **Intertwining of matrix polynomials.** If a rectangular matrix `c : Matrix m n R` intertwines
`x : Matrix n n R` and `y : Matrix m m R` (`c * x = y * c`), then it intertwines `aeval x q` and
`aeval y q` for every polynomial `q : R[X]`. -/
theorem mul_aeval_eq_aeval_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {c : Matrix m n R} {x : Matrix n n R} {y : Matrix m m R} (h : c * x = y * c) (q : R[X]) :
    c * aeval x q = aeval y q * c := by
  induction q using Polynomial.recOnHorner with
  | M0 => simp
  | MC p a _ _ ih => simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_add, Matrix.add_mul, ih]
  | MX p _ ih => simp [← Matrix.mul_assoc c, ih, Matrix.mul_assoc, h]

/-- For a star-normal matrix `x`, the conjugate transpose of `aeval x w` commutes with `aeval x z`.
-/
theorem commute_conjTranspose_aeval {n : Type*} [Fintype n] [DecidableEq n] [StarRing R]
    (x : Matrix n n R) [IsStarNormal x] (w z : R[X]) :
    Commute (aeval x w)ᴴ (aeval x z) := by
  have h_star : Commute (star x) (aeval x w) := mul_aeval_eq_aeval_mul (star_comm_self' x) w
  have h_conj : Commute (aeval x w)ᴴ x := h_star.symm.star_left
  exact mul_aeval_eq_aeval_mul h_conj.eq z

end

/-- **Fixed-point lifting for `GL n`.** Let `σ : S →+* S` be a ring endomorphism and `ψ : R →+* S`
an injective ring homomorphism whose range contains every fixed point of `σ`. If `g : GL n S`
satisfies `g.map σ = g`, then `g = GeneralLinearGroup.map ψ k` for some `k : GL n R`. -/
theorem GeneralLinearGroup.exists_map_eq_of_map_eq_self {R S n : Type*} [CommRing R] [CommRing S]
    [Fintype n] [DecidableEq n] {ψ : R →+* S} {σ : S →+* S} (hψ_inj : Function.Injective ψ)
    (h_fixed : ∀ x : S, σ x = x → x ∈ ψ.range) {g : GL n S} (hg : g.map σ = g) :
    ∃ k : GL n R, GeneralLinearGroup.map ψ k = g := by
  have h_lift {u : GL n S} (hu : u.map σ = u) : ∃ N : Matrix n n R, N.map ψ = u := by
    choose N hN using fun i j : n ↦ h_fixed (u i j) ((GeneralLinearGroup.ext_iff _ _).1 hu i j)
    exact ⟨of N, Matrix.ext hN⟩
  obtain ⟨N, hN⟩ := h_lift hg
  obtain ⟨M, hM⟩ := h_lift (u := g⁻¹) (by rw [map_inv, hg])
  have h_inv : N * M = 1 := map_injective hψ_inj (by simp [hN, hM])
  exact ⟨Units.mkOfMulEqOne N M h_inv, Units.ext hN⟩

end Matrix
