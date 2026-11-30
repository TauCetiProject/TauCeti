/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.Kaehler.Polyvector

/-!
# The antisymmetrization of `dx ∧ dy` on the plane

For `A = k[x, y]`, the antisymmetrization map sends `dx ∧ dy` to the class of
`1 ⊗ x ⊗ y - 1 ⊗ y ⊗ x` in `HH_2(A/k)`. Its HKR projection is `2 dx ∧ dy`, and pairing with the
polyvector `∂/∂x ∧ ∂/∂y` gives `2`. So the class is nonzero whenever `2 ≠ 0` in `k`.
-/

public section

open MvPolynomial TauCeti.normalizedHochschildChains
open scoped KaehlerDifferential

namespace TauCeti.Examples.HKRPlane

variable (k : Type*) [CommRing k]

/-- The coordinates `x = X 0` and `y = X 1` of the plane `k[x, y]`. -/
noncomputable abbrev xy : Fin 2 → MvPolynomial (Fin 2) k :=
  ![X 0, X 1]

/-- The antisymmetrized chain of `1; x, y` is `1 ⊗ x ⊗ y - 1 ⊗ y ⊗ x`. -/
theorem antisymmetrizedChain_xy :
    antisymmetrizedChain k (MvPolynomial (Fin 2) k) 2 1 (xy k) =
      tensor k (MvPolynomial (Fin 2) k) 2 ![1, X 0, X 1] -
        tensor k (MvPolynomial (Fin 2) k) 2 ![1, X 1, X 0] := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [antisymmetrizedChain_apply, huniv, Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

/-- `ε_2 (dx ∧ dy)` is the class of `1 ⊗ x ⊗ y - 1 ⊗ y ⊗ x`. -/
theorem hkrAntisymmetrization_dx_dy :
    hkrAntisymmetrization k (MvPolynomial (Fin 2) k) 2
        (exteriorPower.ιMulti _ 2 fun i ↦ KaehlerDifferential.D k _ (xy k i)) =
      antisymmetrizedClass k (MvPolynomial (Fin 2) k) 2 1 (xy k) :=
  hkrAntisymmetrization_ιMulti _ _ _ _

/-- Pairing `∂/∂x ∧ ∂/∂y` with `dx ∧ dy` gives `1`. -/
theorem polyvectorPairing_pderiv_dx_dy :
    KaehlerDifferential.polyvectorPairing k (MvPolynomial (Fin 2) k) 2
        (exteriorPower.ιMulti _ 2 ![pderiv 0, pderiv 1])
        (exteriorPower.ιMulti _ 2 fun i ↦ KaehlerDifferential.D k _ (xy k i)) = 1 := by
  rw [KaehlerDifferential.polyvectorPairing_ιMulti_ιMulti_D, Matrix.det_fin_two]
  simp [pderiv_X]

/-- **`ε_2 (dx ∧ dy) ≠ 0`** when `2 ≠ 0` in `k`: its HKR projection `2 dx ∧ dy` pairs to `2`
with `∂/∂x ∧ ∂/∂y`. -/
theorem hkrAntisymmetrization_dx_dy_ne_zero (h : (2 : k) ≠ 0) :
    hkrAntisymmetrization k (MvPolynomial (Fin 2) k) 2
        (exteriorPower.ιMulti _ 2 fun i ↦ KaehlerDifferential.D k _ (xy k i)) ≠ 0 := by
  intro h0
  have hπ := congrArg (KaehlerDifferential.polyvectorPairing k (MvPolynomial (Fin 2) k) 2
    (exteriorPower.ιMulti _ 2 ![pderiv 0, pderiv 1]))
    (congrArg (hkrHomologyProjection k (MvPolynomial (Fin 2) k) 2) h0)
  rw [hkrHomologyProjection_hkrAntisymmetrization, map_nsmul, polyvectorPairing_pderiv_dx_dy]
    at hπ
  exact h (by simpa [Nat.factorial, map_ofNat] using congrArg constantCoeff hπ)

end TauCeti.Examples.HKRPlane
