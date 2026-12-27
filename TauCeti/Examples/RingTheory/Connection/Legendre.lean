/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import TauCeti.Algebra.CharP.Lemmas

/-!
# The `5`-curvature of the Legendre connection

Let `A` be a ring of characteristic `5` with a derivation `D` and an element `l` such that
`D l = 1` and `D ^ 5 = 0`, and suppose that `l` and `l - 1` have inverses `u` and `v`. The example
to keep in mind is `A = 𝔽_5[l, 1 / (l (l - 1))]` with `D = d/dl`. We consider a connection whose
covariant derivative along `D` has, in a frame `ω`, `η`, the matrix
`[-1/(2(l-1)), -1/(2(l-1)); 1/(2l(l-1)), 1/(2(l-1))]`,
where the columns are the derivatives of `ω` and `η`. This is the matrix of the Gauss–Manin
connection of the Legendre family `y ^ 2 = x (x - 1) (x - l)`; that fact is not used or proved here.
As `-1/2 = 2` in characteristic `5`, no denominators are needed.

We compute its `5`-curvature along `D`. At `l = 2` it is the matrix `[1, 1; 4, 4]`.
-/

namespace TauCeti.Examples.LegendreConnection

section Curvature

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M] [IsScalarTower R A M] (c : ModuleConnection (KaehlerDifferential.D R A) M)
  {D : Derivation R A A} {l u v : A} {ω η : M}

/-- One more covariant derivative of a combination of `ω` and `η`. -/
private theorem iterate_succ (hω : c.evalDerivation D ω = (2 * v) • ω + (-2 * (u * v)) • η)
    (hη : c.evalDerivation D η = (2 * v) • ω + (-2 * v) • η) {n : ℕ} {m : M} {a b a' b' : A}
    (h : (c.evalDerivation D)^[n] m = a • ω + b • η) (ha : D a + 2 * v * a + 2 * v * b = a')
    (hb : D b - 2 * (u * v) * a - 2 * v * b = b') :
    (c.evalDerivation D)^[n + 1] m = a' • ω + b' • η := by
  rw [Function.iterate_succ_apply', h, map_add, c.evalDerivation_leibniz,
    c.evalDerivation_leibniz, hω, hη, ← ha, ← hb]
  module

/-- Expand the derivative of a polynomial in `u` and `v` and compare in characteristic `5`. -/
local macro "legendre_simp" : tactic =>
  `(tactic| (simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg,
    Derivation.map_ofNat, smul_eq_mul, nsmul_eq_mul, *]; grind))

variable [ExpChar A 5] (hD : D.pPow 5 = 0) (hl : D l = 1) (hu : l * u = 1) (hv : (l - 1) * v = 1)
  (hω : c.evalDerivation D ω = (2 * v) • ω + (-2 * (u * v)) • η)
  (hη : c.evalDerivation D η = (2 * v) • ω + (-2 * v) • η)
include hD hl hu hv hω hη

/-- The value of the `5`-curvature along `D` on the first basis vector `ω`. -/
public theorem pCurvature_left : c.pCurvature 5 D ω =
    (-(l + 1) * (l ^ 2 - l + 1) * u ^ 4 * v ^ 5) • ω +
      (2 * (l ^ 2 - l + 1) ^ 2 * u ^ 5 * v ^ 5) • η := by
  have hDu : D u = -u ^ 2 := by
    simpa [hl, smul_eq_mul, sq] using D.leibniz_of_mul_eq_one (mul_eq_one_comm.mp hu)
  have hDv : D v = -v ^ 2 := by
    simpa [hl, map_sub, D.map_one_eq_zero, smul_eq_mul, sq] using
      D.leibniz_of_mul_eq_one (mul_eq_one_comm.mp hv)
  have h5 : (5 : A) = 0 := by
    simpa using TauCeti.natCast_pow_expChar_eq_zero (R := A) (p := 5) (n := 1) (by decide)
  have h1 : (c.evalDerivation D)^[1] ω = (2 * v) • ω + (2 * u - 2 * v) • η := by
    rw [Function.iterate_one, hω]
    congr 2
    grind
  have h2 := iterate_succ c hω hη h1 (a' := u - 2 * v ^ 2 - v)
    (b' := -2 * u ^ 2 + 2 * v ^ 2) (by legendre_simp) (by legendre_simp)
  have h3 := iterate_succ c hω hη h2 (a' := -2 * u ^ 2 + 2 * u - v ^ 3 - v ^ 2 - 2 * v)
    (b' := -u ^ 3 - 2 * u ^ 2 + u + v ^ 3 - 2 * v ^ 2 - v) (by legendre_simp) (by legendre_simp)
  have h4 := iterate_succ c hω hη h3 (a' := u ^ 3 - 2 * u ^ 2 - u - 2 * v ^ 4 + v ^ 3 + v ^ 2 + v)
    (b' := -2 * u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + 2 * v ^ 4 - 2 * v ^ 3 + 2 * v ^ 2)
    (by legendre_simp) (by legendre_simp)
  rw [ModuleConnection.pCurvature_apply, hD, map_zero, LinearMap.zero_apply, sub_zero,
    pow_apply_eq_iterate]
  exact iterate_succ c hω hη h4 (by legendre_simp) (by legendre_simp)

/-- The value of the `5`-curvature along `D` on the second basis vector `η`. -/
public theorem pCurvature_right : c.pCurvature 5 D η =
    (2 * (l + 1) ^ 2 * u ^ 3 * v ^ 5) • ω +
      ((l + 1) * (l ^ 2 - l + 1) * u ^ 4 * v ^ 5) • η := by
  have hDu : D u = -u ^ 2 := by
    simpa [hl, smul_eq_mul, sq] using D.leibniz_of_mul_eq_one (mul_eq_one_comm.mp hu)
  have hDv : D v = -v ^ 2 := by
    simpa [hl, map_sub, D.map_one_eq_zero, smul_eq_mul, sq] using
      D.leibniz_of_mul_eq_one (mul_eq_one_comm.mp hv)
  have h5 : (5 : A) = 0 := by
    simpa using TauCeti.natCast_pow_expChar_eq_zero (R := A) (p := 5) (n := 1) (by decide)
  have h1 : (c.evalDerivation D)^[1] η = (2 * v) • ω + (-2 * v) • η := by
    rw [Function.iterate_one, hη]
  have h2 := iterate_succ c hω hη h1 (a' := -2 * v ^ 2)
    (b' := u + 2 * v ^ 2 - v) (by legendre_simp) (by legendre_simp)
  have h3 := iterate_succ c hω hη h2 (a' := -2 * u - v ^ 3 - 2 * v ^ 2 + 2 * v)
    (b' := -u ^ 2 - 2 * u + v ^ 3 - v ^ 2 + 2 * v) (by legendre_simp) (by legendre_simp)
  have h4 := iterate_succ c hω hη h3 (a' := -u ^ 2 - 2 * v ^ 4 - 2 * v ^ 3 + v ^ 2)
    (b' := 2 * u ^ 3 + u ^ 2 - u + 2 * v ^ 4 + v ^ 3 - 2 * v ^ 2 + v)
    (by legendre_simp) (by legendre_simp)
  rw [ModuleConnection.pCurvature_apply, hD, map_zero, LinearMap.zero_apply, sub_zero,
    pow_apply_eq_iterate]
  exact iterate_succ c hω hη h4 (by legendre_simp) (by legendre_simp)

end Curvature

/-- At `l = 2` the matrix of the `5`-curvature is `[1, 1; 4, 4]`. -/
public theorem pCurvature_matrix_at_two {A : Type*} [CommRing A] {l u v : A}
    (hu : l * u = 1) (hv : (l - 1) * v = 1) (φ : A →+* ZMod 5) (h : φ l = 2) :
    !![φ (-(l + 1) * (l ^ 2 - l + 1) * u ^ 4 * v ^ 5), φ (2 * (l + 1) ^ 2 * u ^ 3 * v ^ 5);
      φ (2 * (l ^ 2 - l + 1) ^ 2 * u ^ 5 * v ^ 5), φ ((l + 1) * (l ^ 2 - l + 1) * u ^ 4 * v ^ 5)] =
    !![1, 1; 4, 4] := by
  have hu' : φ u = 3 := by
    have h1 := congrArg φ hu
    rw [map_mul, h, map_one] at h1
    generalize φ u = a at h1 ⊢
    decide +revert
  have hv' : φ v = 1 := by
    simpa [h, show (2 - 1 : ZMod 5) = 1 by decide] using congrArg φ hv
  simp only [map_mul, map_neg, map_add, map_sub, map_pow, map_one, map_ofNat, h, hu', hv']
  decide

end TauCeti.Examples.LegendreConnection
