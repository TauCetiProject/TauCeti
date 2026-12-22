/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.HochschildCohomology.HKR
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The Hochschild–Kostant–Rosenberg map on the plane

For `A = k[x, y]`, the Hochschild–Kostant–Rosenberg map sends `∂/∂x ∧ ∂/∂y` to the determinant
cocycle, whose values at `(x, y)` and `(y, x)` are `1` and `-1`. The cup product
`∂/∂x ∪ ∂/∂y` takes the values `1` and `0` there, and it is not alternating in the derivations:
`∂/∂x ∪ ∂/∂x` is nonzero when `k` is nontrivial.

In characteristic two the determinant cocycle of two derivations is a coboundary, so for
`k = 𝔽₂` the cocycle of `∂/∂x ∧ ∂/∂y` is nonzero but its class is zero.
-/

public section

open MvPolynomial
open scoped KaehlerDifferential

namespace TauCeti.Examples.HochschildHKRPlane

section Plane

variable (k : Type*) [CommRing k]

/-- The polyvector field `∂/∂x ∧ ∂/∂y` on the plane. -/
noncomputable abbrev pderivXWedgeY :
    KaehlerDifferential.Polyvector k (MvPolynomial (Fin 2) k) 2 :=
  exteriorPower.ιMulti _ 2 ![pderiv 0, pderiv 1]

/-- The Hochschild cochain of `∂/∂x ∧ ∂/∂y` takes the value `1` at `(x, y)`. -/
theorem hkrMap_pderiv_x_y :
    hkrMap k (MvPolynomial (Fin 2) k) 2 (pderivXWedgeY k) ![X 0, X 1] = 1 := by
  rw [hkrMap_ιMulti, detCochain_apply, Matrix.det_fin_two]
  simp [pderiv_X]

/-- The Hochschild cochain of `∂/∂x ∧ ∂/∂y` takes the value `-1` at `(y, x)`. -/
theorem hkrMap_pderiv_y_x :
    hkrMap k (MvPolynomial (Fin 2) k) 2 (pderivXWedgeY k) ![X 1, X 0] = -1 := by
  rw [hkrMap_ιMulti, detCochain_apply, Matrix.det_fin_two]
  simp [pderiv_X]

/-- The cup product `∂/∂x ∪ ∂/∂y` takes the value `1` at `(x, y)`. -/
theorem cupDerivations_pderiv_x_y :
    cupDerivations (k := k) (A := MvPolynomial (Fin 2) k) ![pderiv 0, pderiv 1] ![X 0, X 1] =
      1 := by
  simp [Fin.prod_univ_two]

/-- The cup product `∂/∂x ∪ ∂/∂y` takes the value `0` at `(y, x)`. -/
theorem cupDerivations_pderiv_y_x :
    cupDerivations (k := k) (A := MvPolynomial (Fin 2) k) ![pderiv 0, pderiv 1] ![X 1, X 0] =
      0 := by
  simp [Fin.prod_univ_two, pderiv_X]

/-- The cup product is not alternating in the derivations: `∂/∂x ∪ ∂/∂x ≠ 0`. -/
theorem cupDerivations_pderiv_x_x_ne_zero [Nontrivial k] :
    cupDerivations (k := k) (A := MvPolynomial (Fin 2) k) ![pderiv 0, pderiv 0] ≠ 0 := by
  intro h
  simpa [Fin.prod_univ_two] using congr($h ![X 0, X 0])

/-- The differentials of the plane are finite projective, so its Hochschild–Kostant–Rosenberg maps
are injective in every degree. -/
theorem hkrMap_plane_injective (n : ℕ) :
    Function.Injective (hkrMap k (MvPolynomial (Fin 2) k) n) :=
  have : Module.Projective (MvPolynomial (Fin 2) k) Ω[MvPolynomial (Fin 2) k⁄k] :=
    .of_basis (KaehlerDifferential.mvPolynomialBasis k (Fin 2))
  hkrMap_injective _ _ _

/-- The Hochschild cochain of `∂/∂x ∧ ∂/∂y` is nonzero over every nontrivial ring. -/
theorem hkrMap_pderiv_ne_zero [Nontrivial k] :
    hkrMap k (MvPolynomial (Fin 2) k) 2 (pderivXWedgeY k) ≠ 0 := by
  intro h
  simpa [h] using hkrMap_pderiv_x_y k

end Plane

/-- In characteristic two the determinant cocycle of two derivations is a coboundary: it is
cohomologous to `2 · (D₁ ∪ D₂) = 0`. -/
theorem detCochain_two_mem_coboundaries {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CharP k 2] (derivs : Fin 2 → Derivation k A A) :
    detCochain derivs ∈ hochschildBimoduleCoboundaries k A A 2 := by
  have h := detCochain_sub_factorial_smul_cupDerivations_mem derivs
  have h₂ : Nat.factorial 2 • cupDerivations derivs = 0 := by
    rw [← Nat.cast_smul_eq_nsmul k, show ((Nat.factorial 2 : ℕ) : k) = 0 from
      CharP.cast_eq_zero k 2, zero_smul]
  rwa [h₂, sub_zero] at h

/-- Over `𝔽₂` the cocycle of `∂/∂x ∧ ∂/∂y` is a coboundary, although it is nonzero. -/
theorem hkrMap_pderiv_mem_coboundaries :
    hkrMap (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) 2 (pderivXWedgeY (ZMod 2)) ∈
      hochschildBimoduleCoboundaries (ZMod 2) _ _ 2 := by
  rw [hkrMap_ιMulti]
  exact detCochain_two_mem_coboundaries _

end TauCeti.Examples.HochschildHKRPlane
