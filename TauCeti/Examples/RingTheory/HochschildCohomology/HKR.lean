/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.HochschildCohomology.HKR
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The Hochschild–Kostant–Rosenberg map on the plane

For `A = k[x, y]`, the Hochschild–Kostant–Rosenberg map sends `∂/∂x ∧ ∂/∂y` to the determinant
cocycle, whose values at `(x, y)` and `(y, x)` are `1` and `-1`. The cup product
`∂/∂x ∪ ∂/∂y` takes the values `1` and `0` there, and it is not alternating in the derivations:
`∂/∂x ∪ ∂/∂x` is nonzero when `k` is nontrivial.

The class of `∂/∂x ∪ ∂/∂y` evaluates to `1` on the class of `1 ⊗ x ⊗ y - 1 ⊗ y ⊗ x`, the
antisymmetrization of `dx ∧ dy`, so it is nonzero when `k` is nontrivial. The class of the
determinant cocycle evaluates to `2` there. The evaluation needs no flatness: it gives the same
values for `𝔽₂[x, y]` as an algebra over `ℤ`.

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
  hkrMap_injective _ _ _

/-- The Hochschild cochain of `∂/∂x ∧ ∂/∂y` is nonzero over every nontrivial ring. -/
theorem hkrMap_pderiv_ne_zero [Nontrivial k] :
    hkrMap k (MvPolynomial (Fin 2) k) 2 (pderivXWedgeY k) ≠ 0 := by
  intro h
  simpa [h] using hkrMap_pderiv_x_y k

/-- The antisymmetrization of `dx ∧ dy`, a class in the second Hochschild homology of the plane. -/
noncomputable abbrev antisymmetrizedDXWedgeDY :
    hochschildCommHomology k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) 2 :=
  formsToHochschildCommHomology k _ 2
    (exteriorPower.ιMulti _ 2 fun i ↦ KaehlerDifferential.D k _ (![X 0, X 1] i))

/-- The class of the cup product `∂/∂x ∪ ∂/∂y`. -/
noncomputable abbrev cupClass :
    hochschildCommBimoduleCohomology k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) 2 :=
  hochschildCommBimoduleCohomology.mk k _ _ 2 ⟨cupDerivations ![pderiv 0, pderiv 1],
    mem_hochschildCommBimoduleCocycles_iff.2 (cupDerivations_mem_cocycles _)⟩

/-- The class of `∂/∂x ∪ ∂/∂y` evaluates to `1` on the antisymmetrization of `dx ∧ dy`. -/
theorem hochschildEvaluationPairing_cupClass :
    hochschildEvaluationPairing k _ _ 2 (cupClass k) (antisymmetrizedDXWedgeDY k) = 1 := by
  rw [hochschildEvaluationPairing_mk_cupDerivations_eq_polyvectorPairing,
    KaehlerDifferential.polyvectorPairing_ιMulti_ιMulti_D, Matrix.det_fin_two]
  simp [pderiv_X]

/-- The class of `∂/∂x ∪ ∂/∂y` is nonzero over every nontrivial ring. -/
theorem cupClass_ne_zero [Nontrivial k] : cupClass k ≠ 0 := by
  intro h
  simpa [h] using hochschildEvaluationPairing_cupClass k

/-- The class of the determinant cocycle of `∂/∂x` and `∂/∂y` evaluates to `2` on the
antisymmetrization of `dx ∧ dy`. -/
theorem hochschildEvaluationPairing_hkrMap_pderiv :
    hochschildEvaluationPairing k _ _ 2 (hochschildCommBimoduleCohomology.mk k _ _ 2
        ⟨hkrMap k _ 2 (pderivXWedgeY k),
          mem_hochschildCommBimoduleCocycles_iff.2 (hkrMap_mem_cocycles _)⟩)
      (antisymmetrizedDXWedgeDY k) = 2 := by
  rw [hochschildEvaluationPairing_mk_hkrMap,
    KaehlerDifferential.polyvectorPairing_ιMulti_ιMulti_D, Matrix.det_fin_two]
  simp [pderiv_X]

end Plane

section NotFlat

/-- The derivations `∂/∂x` and `∂/∂y` of `𝔽₂[x, y]`, as derivations over `ℤ`. -/
noncomputable abbrev intPderiv :
    Fin 2 → Derivation ℤ (MvPolynomial (Fin 2) (ZMod 2)) (MvPolynomial (Fin 2) (ZMod 2)) :=
  fun i ↦ (pderiv i).restrictScalars ℤ

/-- The `ℤ`-algebra `𝔽₂[x, y]` is not flat. -/
theorem not_flat_int : ¬ Module.Flat ℤ (MvPolynomial (Fin 2) (ZMod 2)) := by
  intro h
  have := Module.Flat.isSMulRegular_of_isRegular (M := MvPolynomial (Fin 2) (ZMod 2))
    (.of_ne_zero (two_ne_zero (α := ℤ)))
  exact one_ne_zero (this (show (2 : ℤ) • (1 : MvPolynomial (Fin 2) (ZMod 2)) = (2 : ℤ) • 0 by
    simp [CharTwo.two_eq_zero]))

/-- Over `ℤ`, the class of `∂/∂x ∪ ∂/∂y` on `𝔽₂[x, y]` evaluates to `1` on the antisymmetrization
of `dx ∧ dy`. -/
example :
    hochschildEvaluationPairing ℤ _ _ 2 (hochschildCommBimoduleCohomology.mk ℤ _ _ 2
        ⟨cupDerivations intPderiv,
          mem_hochschildCommBimoduleCocycles_iff.2 (cupDerivations_mem_cocycles _)⟩)
      (formsToHochschildCommHomology ℤ _ 2
        ((1 : MvPolynomial (Fin 2) (ZMod 2)) • exteriorPower.ιMulti _ 2 fun i ↦
          KaehlerDifferential.D ℤ _ (X i))) = 1 := by
  rw [hochschildEvaluationPairing_mk_cupDerivations, Matrix.det_fin_two]
  simp [pderiv_X]

/-- Over `ℤ`, the class of the determinant cocycle of `∂/∂x` and `∂/∂y` on `𝔽₂[x, y]` evaluates to
`2 = 0` on the antisymmetrization of `dx ∧ dy`. -/
example :
    hochschildEvaluationPairing ℤ _ _ 2 (hochschildCommBimoduleCohomology.mk ℤ _ _ 2
        ⟨detCochain intPderiv,
          mem_hochschildCommBimoduleCocycles_iff.2 (detCochain_mem_cocycles _)⟩)
      (formsToHochschildCommHomology ℤ _ 2
        ((1 : MvPolynomial (Fin 2) (ZMod 2)) • exteriorPower.ιMulti _ 2 fun i ↦
          KaehlerDifferential.D ℤ _ (X i))) = 0 := by
  rw [hochschildEvaluationPairing_mk_detCochain, Matrix.det_fin_two]
  simp [CharTwo.two_eq_zero]

end NotFlat

/-- In characteristic two the determinant cocycle of two derivations is a coboundary: it is
cohomologous to `2 · (D₁ ∪ D₂) = 0`. -/
theorem detCochain_two_mem_coboundaries {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CharP k 2] (derivs : Fin 2 → Derivation k A A) :
    detCochain derivs ∈ hochschildBimoduleCoboundaries k A A 2 := by
  have h := detCochain_sub_factorial_smul_cupDerivations_mem_coboundaries derivs
  have h₂ : Nat.factorial 2 • cupDerivations derivs = 0 := by
    rw [Nat.factorial_two, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  rwa [h₂, sub_zero] at h

/-- Over `𝔽₂` the cocycle of `∂/∂x ∧ ∂/∂y` is a coboundary, although it is nonzero. -/
theorem hkrMap_pderiv_mem_coboundaries :
    hkrMap (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) 2 (pderivXWedgeY (ZMod 2)) ∈
      hochschildBimoduleCoboundaries (ZMod 2) _ _ 2 := by
  rw [hkrMap_ιMulti]
  exact detCochain_two_mem_coboundaries _

end TauCeti.Examples.HochschildHKRPlane
