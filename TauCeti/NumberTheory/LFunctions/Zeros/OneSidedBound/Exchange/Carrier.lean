/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MatchedPoly

/-!
# The carrier of the third exchange and its coefficients

Let `E` be a CM field with Weil data `W`, containing primitive fourth and seventh roots of unity.

* `TauCeti.OneSidedBound.carrierSigns`, `TauCeti.OneSidedBound.carrierPoly`: the signs of the
  space `S` of signature `(2m, m)` and the polynomial `∏_τ det(y⁻_τ) ^ (2m)`.
* `TauCeti.WeilData.carrierForm`: the carrier `φ°`, the theta lift of the constant function `1`
  from `U(I_m⁻)` to `U(S)`, `S` of signature `(2m, m)`, with characters `υ ^ m` and `1`, trivial
  modulus and the polynomial `∏_τ det(y⁻_τ) ^ (2m)` in the `m × m` blocks `y⁻_τ` of the variables in
  the rows of sign `-1`. The measure on `U(I_m⁻)` and the theta functional are parameters.
* `TauCeti.WeilData.carrierCoeff`: `a_c(h)`, the class sum over `U(I_m)` at full level of the
  theta kernel of `(I_m, I_n′)` with characters `c` and `1`, trivial modulus and polynomial `1`.

## Provenance

Adapted from `New.Rows.unitModulus`, `New.Rows.carrierForm` and `New.Rows.carrierCoeff` in
`src/New/OneLift/ComparisonOperator/ExchangeData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.OneSidedBound

/-- The signs of the space `S` of signature `(2m, m)`: `1` on `2m` and `-1` on `m` indices. -/
def carrierSigns (m : ℕ) : Fin (2 * m) ⊕ Fin m → ℤˣ := Sum.elim 1 fun _ ↦ -1

/-- The first `2m` signs of `S` are `1`. -/
@[simp] theorem carrierSigns_inl (m : ℕ) (a : Fin (2 * m)) : carrierSigns m (.inl a) = 1 := (rfl)

/-- The last `m` signs of `S` are `-1`. -/
@[simp] theorem carrierSigns_inr (m : ℕ) (a : Fin m) : carrierSigns m (.inr a) = -1 := (rfl)

variable {E : Type} [Field E] [NumberField E]

/-- The polynomial `∏_τ det(y⁻_τ) ^ (2m)` in the variables of `Hom(I_m⁻, S)`, with `y⁻_τ` the
`m × m` minor of the variables in the rows of sign `-1`. -/
def carrierPoly (m : ℕ) : MvPolynomial (InfinitePlace E × (Fin (2 * m) ⊕ Fin m) × Fin m) ℂ :=
  ∏ τ : InfinitePlace E, variableMinor τ (Sum.inr : Fin m → Fin (2 * m) ⊕ Fin m) id ^ (2 * m)

/-- The defining formula of `carrierPoly`. -/
theorem carrierPoly_def (m : ℕ) :
    carrierPoly (E := E) m =
      ∏ τ : InfinitePlace E, variableMinor τ (Sum.inr : Fin m → Fin (2 * m) ⊕ Fin m) id ^ (2 * m) :=
  (rfl)

end TauCeti.OneSidedBound

namespace TauCeti.WeilData

open adelicUnitaryGroup OneSidedBound

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)]

/-- **The carrier** `φ°(x) = ∫ θ_{υ^m, 1}[1, ∏_τ det(y⁻_τ) ^ (2m)](g, x) dν(g)`: the theta lift of
the constant function `1` from `U(I_m⁻)` to the space `S` of signature `(2m, m)`, with trivial
modulus. For the quotient measure `ν` of `U(I_m⁻)` it is the carrier of the third exchange. -/
def carrierForm (m : ℕ)
    (θ : W.spaceOfData (pairSigns (carrierSigns m) (fun _ : Fin m ↦ -1)) →L[ℂ] ℂ)
    [MeasurableSpace (adelicUnitaryGroup E fun _ : Fin m ↦ -1)]
    (ν : Measure (adelicUnitaryGroup E fun _ : Fin m ↦ -1))
    (x : adelicUnitaryGroup E (carrierSigns m)) : ℂ :=
  ∫ g, W.modKernel (normOneAutomorphicRestriction W.υ ^ m) 1 h₄ h₇ θ Modulus.isConjFree_one
    (fun _ ↦ 1) (carrierPoly m) (g, x) ∂ν

/-- The defining formula of `carrierForm`. -/
theorem carrierForm_def (m : ℕ)
    (θ : W.spaceOfData (pairSigns (carrierSigns m) (fun _ : Fin m ↦ -1)) →L[ℂ] ℂ)
    [MeasurableSpace (adelicUnitaryGroup E fun _ : Fin m ↦ -1)]
    (ν : Measure (adelicUnitaryGroup E fun _ : Fin m ↦ -1))
    (x : adelicUnitaryGroup E (carrierSigns m)) :
    W.carrierForm h₄ h₇ m θ ν x =
      ∫ g, W.modKernel (normOneAutomorphicRestriction W.υ ^ m) 1 h₄ h₇ θ Modulus.isConjFree_one
        (fun _ ↦ 1) (carrierPoly m) (g, x) ∂ν := (rfl)

/-- **The coefficients** `a_c(h)`: the class sum over `U(I_m)` at full level of the theta kernel
of `(I_m, I_n′)` with characters `c` and `1`, trivial modulus, constant datum and polynomial `1`,
at the finite points `(g, h)`. -/
def carrierCoeff (m : ℕ) {n' : Type*} [Fintype n'] [DecidableEq n']
    (θ : W.spaceOfData (pairSigns (1 : n' → ℤˣ) (1 : Fin m → ℤˣ)) →L[ℂ] ℂ)
    (c : normOneAutomorphicCharacters E) (h : finiteAdelicUnitaryGroup E n') : ℂ :=
  doubleCosetClassSum (FramedHermitianSpace.standard E (Fin m)).finiteRationalPoints
    (integralAdelicUnitaryGroup E (Fin m))
    fun g ↦ W.modKernel c 1 h₄ h₇ θ Modulus.isConjFree_one (fun _ ↦ 1) 1
      (ofFinite E 1 g, ofFinite E 1 h)

/-- The defining formula of `carrierCoeff`. -/
theorem carrierCoeff_def (m : ℕ) {n' : Type*} [Fintype n'] [DecidableEq n']
    (θ : W.spaceOfData (pairSigns (1 : n' → ℤˣ) (1 : Fin m → ℤˣ)) →L[ℂ] ℂ)
    (c : normOneAutomorphicCharacters E) (h : finiteAdelicUnitaryGroup E n') :
    W.carrierCoeff h₄ h₇ m θ c h =
      doubleCosetClassSum (FramedHermitianSpace.standard E (Fin m)).finiteRationalPoints
        (integralAdelicUnitaryGroup E (Fin m))
        fun g ↦ W.modKernel c 1 h₄ h₇ θ Modulus.isConjFree_one (fun _ ↦ 1) 1
          (ofFinite E 1 g, ofFinite E 1 h) := (rfl)

end TauCeti.WeilData
