/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Multivariate polynomials over an algebra of functions

Let `𝕋` be an `R`-subalgebra of the functions `S → K`. A polynomial with coefficients in `𝕋` gives
a polynomial over `K` for each `x : S`, by evaluating the coefficients at `x`. This file defines the
resulting algebra homomorphism from `MvPolynomial J 𝕋` to the families `S → MvPolynomial J K`.

## Main definitions

* `TauCeti.mvPolynomialMapPi J 𝕋`: polynomials over `𝕋` as families of polynomials over `K`.

## Main results

* `TauCeti.mvPolynomialMapPi_apply`: its value at `x` is `MvPolynomial.map` for the evaluation at
  `x`.
* `TauCeti.mvPolynomialMapPi_C`, `TauCeti.mvPolynomialMapPi_X`: its values on constants and
  variables.
* `TauCeti.coeff_mvPolynomialMapPi`: the coefficients of its value at `x` are those of the
  polynomial, evaluated at `x`.
* `TauCeti.mvPolynomialMapPi_injective`: a polynomial over `𝕋` is determined by its family of
  polynomials over `K`.
-/

public section

noncomputable section

namespace TauCeti

variable {R K S : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K] (J : Type*)
  (𝕋 : Subalgebra R (S → K))

/-- A polynomial with coefficients in an algebra `𝕋` of functions `S → K`, read as a family of
polynomials over `K` indexed by `S`: evaluate the coefficients at each `x : S`. -/
def mvPolynomialMapPi : MvPolynomial J 𝕋 →ₐ[R] S → MvPolynomial J K :=
  AlgHom.pi fun x ↦ MvPolynomial.mapAlgHom ((Pi.evalAlgHom R (fun _ : S ↦ K) x).comp 𝕋.val)

variable {J 𝕋}

/-- `mvPolynomialMapPi J 𝕋 F` at `x` is `F` with its coefficients evaluated at `x`. -/
theorem mvPolynomialMapPi_apply (F : MvPolynomial J 𝕋) (x : S) :
    mvPolynomialMapPi J 𝕋 F x =
      MvPolynomial.map ((Pi.evalRingHom (fun _ : S ↦ K) x).comp 𝕋.val.toRingHom) F := by
  rfl

/-- `mvPolynomialMapPi` sends the constant polynomial `a ∈ 𝕋` to the constants `a x`. -/
@[simp]
theorem mvPolynomialMapPi_C (a : 𝕋) :
    mvPolynomialMapPi J 𝕋 (MvPolynomial.C a) = fun x ↦ MvPolynomial.C (a.val x) := by
  funext x
  simp [mvPolynomialMapPi_apply]

/-- `mvPolynomialMapPi` sends the variable `X j` to the constant family `X j`. -/
@[simp]
theorem mvPolynomialMapPi_X (j : J) :
    mvPolynomialMapPi J 𝕋 (MvPolynomial.X j) = fun _ ↦ MvPolynomial.X j := by
  funext x
  simp [mvPolynomialMapPi_apply]

/-- The coefficients of `mvPolynomialMapPi J 𝕋 F x` are those of `F`, evaluated at `x`. -/
@[simp]
theorem coeff_mvPolynomialMapPi (F : MvPolynomial J 𝕋) (x : S) (d : J →₀ ℕ) :
    (mvPolynomialMapPi J 𝕋 F x).coeff d = (F.coeff d).val x := by
  simp [mvPolynomialMapPi_apply, MvPolynomial.coeff_map]

/-- A polynomial over `𝕋` is determined by its family of polynomials over `K`. -/
theorem mvPolynomialMapPi_injective : Function.Injective (mvPolynomialMapPi J 𝕋) :=
  fun F F' h ↦ MvPolynomial.ext _ _ fun d ↦ Subtype.ext <| funext fun x ↦ by
    simpa only [coeff_mvPolynomialMapPi] using congr((($h) x).coeff d)

end TauCeti
