/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.Derivation.PCurvature.Matrix
import TauCeti.Algebra.CharP.Lemmas

/-!
# The `5`-curvature of the Legendre connection

Let `A` be a ring of characteristic `5` with a derivation `D` and an element `l` such that
`D l = 1` and `D ^ 5 = 0`, and suppose that `l` and `l - 1` have inverses `u` and `v`. The example
to keep in mind is `A = 𝔽_5[l, 1 / (l (l - 1))]` with `D = d/dl`. We consider a connection on
`A ^ 2` whose connection matrix along `D` is
`[-1/(2(l-1)), -1/(2(l-1)); 1/(2l(l-1)), 1/(2(l-1))]`,
where the columns are the derivatives of the two standard basis vectors. This is the matrix of the
Gauss–Manin connection of the Legendre family `y ^ 2 = x (x - 1) (x - l)` in the frame `ω = dx/y`,
`η = x dx/y` of the first de Rham cohomology; that fact is not used or proved here. As `-1/2 = 2` in
characteristic `5`, no denominators are needed.

We compute the matrix of its `5`-curvature along `D` with the general recursion
`Derivation.iteratedConnectionMatrix`. At `l = 2` it is the matrix `[1, 1; 4, 4]`.

## Main results

* `TauCeti.Examples.LegendreConnection.iteratedConnectionMatrix_five`: the matrix `Γ_5(D)`.
* `TauCeti.Examples.LegendreConnection.pCurvature_five_eq_toLin'`: the `5`-curvature along `D`.
* `TauCeti.Examples.LegendreConnection.map_toMatrix'_pCurvature_five`: its matrix at `l = 2`.
-/

namespace TauCeti.Examples.LegendreConnection

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D : Derivation R A A} {l u v : A}

/-- The matrix of the Legendre connection in characteristic `5`, for `u = 1 / l` and
`v = 1 / (l - 1)`. -/
public abbrev connectionMatrix (u v : A) : Matrix (Fin 2) (Fin 2) A :=
  !![2 * v, 2 * v; -2 * (u * v), -2 * v]

/-- The matrix of the `5`-curvature of the Legendre connection, for `u = 1 / l` and
`v = 1 / (l - 1)`. -/
public abbrev pCurvatureMatrix (l u v : A) : Matrix (Fin 2) (Fin 2) A :=
  !![-(l + 1) * (l ^ 2 - l + 1) * u ^ 4 * v ^ 5, 2 * (l + 1) ^ 2 * u ^ 3 * v ^ 5;
    2 * (l ^ 2 - l + 1) ^ 2 * u ^ 5 * v ^ 5, (l + 1) * (l ^ 2 - l + 1) * u ^ 4 * v ^ 5]

private theorem map_eq_neg_sq {a b : A} (h : a * b = 1) (ha : D a = 1) : D b = -b ^ 2 := by
  simpa [ha, smul_eq_mul, sq] using D.leibniz_of_mul_eq_one (mul_eq_one_comm.mp h)

/-- One more step of the recursion `Γ_{n + 1} = D(Γ_n) + Γ Γ_n`, entry by entry. -/
private theorem iteratedConnectionMatrix_succ_eq {n : ℕ} {a b c d a' b' c' d' : A}
    (h : D.iteratedConnectionMatrix (connectionMatrix u v) n = !![a, b; c, d])
    (ha : D a + 2 * v * a + 2 * v * c = a') (hb : D b + 2 * v * b + 2 * v * d = b')
    (hc : D c - 2 * (u * v) * a - 2 * v * c = c') (hd : D d - 2 * (u * v) * b - 2 * v * d = d') :
    D.iteratedConnectionMatrix (connectionMatrix u v) (n + 1) = !![a', b'; c', d'] := by
  rw [Derivation.iteratedConnectionMatrix_succ, h, ← ha, ← hb, ← hc, ← hd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Expand the derivative of a polynomial in `u` and `v` and compare in characteristic `5`. -/
local macro "legendre_simp" : tactic =>
  `(tactic| (simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg,
    Derivation.map_ofNat, smul_eq_mul, nsmul_eq_mul, *]; grind))

variable [ExpChar A 5]

/-- The matrix `Γ_5(D)` of the Legendre connection, defined by `Γ_0 = 1` and
`Γ_{n + 1} = D(Γ_n) + Γ(D) Γ_n`. -/
public theorem iteratedConnectionMatrix_five (hl : D l = 1) (hu : l * u = 1)
    (hv : (l - 1) * v = 1) :
    D.iteratedConnectionMatrix (connectionMatrix u v) 5 = pCurvatureMatrix l u v := by
  have hDu : D u = -u ^ 2 := map_eq_neg_sq hu hl
  have hDv : D v = -v ^ 2 := map_eq_neg_sq hv (by simp [hl])
  have h5 : (5 : A) = 0 := by
    simpa using TauCeti.natCast_pow_expChar_eq_zero (R := A) (p := 5) (n := 1) (by decide)
  have h1 : D.iteratedConnectionMatrix (connectionMatrix u v) 1 =
      !![2 * v, 2 * v; 2 * u - 2 * v, -2 * v] := by
    rw [Derivation.iteratedConnectionMatrix_one, connectionMatrix,
      show -2 * (u * v) = 2 * u - 2 * v by grind]
  have h2 := iteratedConnectionMatrix_succ_eq h1
    (a' := u - 2 * v ^ 2 - v) (b' := -2 * v ^ 2)
    (c' := -2 * u ^ 2 + 2 * v ^ 2) (d' := u + 2 * v ^ 2 - v)
    (by legendre_simp) (by legendre_simp) (by legendre_simp) (by legendre_simp)
  have h3 := iteratedConnectionMatrix_succ_eq h2
    (a' := -2 * u ^ 2 + 2 * u - v ^ 3 - v ^ 2 - 2 * v)
    (b' := -2 * u - v ^ 3 - 2 * v ^ 2 + 2 * v)
    (c' := -u ^ 3 - 2 * u ^ 2 + u + v ^ 3 - 2 * v ^ 2 - v)
    (d' := -u ^ 2 - 2 * u + v ^ 3 - v ^ 2 + 2 * v)
    (by legendre_simp) (by legendre_simp) (by legendre_simp) (by legendre_simp)
  have h4 := iteratedConnectionMatrix_succ_eq h3
    (a' := u ^ 3 - 2 * u ^ 2 - u - 2 * v ^ 4 + v ^ 3 + v ^ 2 + v)
    (b' := -u ^ 2 - 2 * v ^ 4 - 2 * v ^ 3 + v ^ 2)
    (c' := -2 * u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + 2 * v ^ 4 - 2 * v ^ 3 + 2 * v ^ 2)
    (d' := 2 * u ^ 3 + u ^ 2 - u + 2 * v ^ 4 + v ^ 3 - 2 * v ^ 2 + v)
    (by legendre_simp) (by legendre_simp) (by legendre_simp) (by legendre_simp)
  exact iteratedConnectionMatrix_succ_eq h4
    (by legendre_simp) (by legendre_simp) (by legendre_simp) (by legendre_simp)

variable (c : ModuleConnection (KaehlerDifferential.D R A) (Fin 2 → A)) (hD : D.pPow 5 = 0)
  (hl : D l = 1) (hu : l * u = 1) (hv : (l - 1) * v = 1)
  (hc : c.connectionMatrix D = connectionMatrix u v)
include hD hl hu hv hc

/-- The `5`-curvature along `D` of a connection on `A ^ 2` with the Legendre connection matrix. -/
public theorem pCurvature_five_eq_toLin' :
    c.pCurvature 5 D = Matrix.toLin' (pCurvatureMatrix l u v) := by
  have h0 : c.connectionMatrix (D.pPow 5) = 0 := by
    ext i j
    simp [hD]
  rw [c.pCurvature_eq_toLin', hc, iteratedConnectionMatrix_five hl hu hv, h0, sub_zero]

/-- At `l = 2` the matrix of the `5`-curvature along `D` is `[1, 1; 4, 4]`. -/
public theorem map_toMatrix'_pCurvature_five (φ : A →+* ZMod 5) (h : φ l = 2) :
    (LinearMap.toMatrix' (c.pCurvature 5 D)).map φ = !![1, 1; 4, 4] := by
  have hu' : φ u = 3 := by
    have h1 := congrArg φ hu
    rw [map_mul, h, map_one] at h1
    generalize φ u = a at h1 ⊢
    decide +revert
  have hv' : φ v = 1 := by
    simpa [h, show (2 - 1 : ZMod 5) = 1 by decide] using congrArg φ hv
  rw [pCurvature_five_eq_toLin' c hD hl hu hv hc, Matrix.toLin'_apply',
    Matrix.toMatrix'_mulVecLin]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pCurvatureMatrix, Matrix.map_apply, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_mul, map_neg, map_add, map_sub, map_pow, map_one, map_ofNat, h, hu', hv'] <;>
    decide

end TauCeti.Examples.LegendreConnection
