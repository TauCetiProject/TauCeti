/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus.Coefficient

/-!
# The carrier of the third exchange and its coefficients

Let `E` be a CM field with Weil data `W`, containing primitive fourth and seventh roots of unity.

* `TauCeti.WeilData.carrierForm`: the carrier `φ°`, the theta lift of the constant function `1`
  from `U(I_m⁻)` to `U(S)`, `S` of signature `(2m, m)`, with characters `υ ^ m` and `1`, trivial
  modulus and the polynomial `∏_τ det(y⁻_τ) ^ (2m)` in the `m × m` blocks `y⁻_τ` of the variables in
  the rows of sign `-1`. The measure on `U(I_m⁻)` and the theta functional are parameters.
* `TauCeti.WeilData.carrierCoeff`: `a_c(h)`, the class sum over `U(I_m)` at full level of the
  theta kernel of `(I_m, I_n′)` with characters `c` and `1`, trivial modulus and polynomial `1`.
* `TauCeti.WeilData.matrixTraceChar`: the additive character `y ↦ ψ_𝔪(tr(y Λ))` of matrices of
  residues modulo `𝔪 Ô`.

## Provenance

Adapted from `New.Rows.unitModulus`, `New.Rows.carrierForm` and `New.Rows.carrierCoeff` in
`src/New/OneLift/ComparisonOperator/ExchangeData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the
datum `ψ_Λ` of the choice functions is written inline; here it is `matrixTraceChar`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)]

/-- The character `υ` of the Weil data, as an automorphic character of `U(1)`. -/
def upsilonChar : normOneAutomorphicCharacters E :=
  circleNormOneAutomorphicCharacter W.υ.normOneRestriction
    W.υ.normOneRestriction_apply_of_mem_principalSubgroup

/-- The signs of the space `S` of signature `(2m, m)`: `1` on `2m` and `-1` on `m` indices. -/
def carrierSigns (m : ℕ) : Fin (2 * m) ⊕ Fin m → ℤˣ := Sum.elim 1 fun _ ↦ -1

/-- The polynomial `∏_τ det(y⁻_τ) ^ (2m)` in the variables of `Hom(I_m⁻, S)`, with `y⁻_τ` the
`m × m` block of the variables in the rows of sign `-1`. -/
def carrierPoly (m : ℕ) : MvPolynomial (InfinitePlace E × (Fin (2 * m) ⊕ Fin m) × Fin m) ℂ :=
  ∏ τ : InfinitePlace E,
    (Matrix.of fun a b : Fin m ↦ MvPolynomial.X (τ, Sum.inr a, b)).det ^ (2 * m)

/-- **The carrier** `φ°(x) = ∫ θ_{υ^m, 1}[1, ∏_τ det(y⁻_τ) ^ (2m)](g, x) dν(g)`: the theta lift of
the constant function `1` from `U(I_m⁻)` to the space `S` of signature `(2m, m)`, with trivial
modulus. For the quotient measure `ν` of `U(I_m⁻)` it is the carrier of the third exchange. -/
def carrierForm (m : ℕ)
    (θ : W.spaceOfData (pairSigns (WeilData.carrierSigns m) (fun _ : Fin m ↦ -1)) →L[ℂ] ℂ)
    [MeasurableSpace (adelicUnitaryGroup E fun _ : Fin m ↦ -1)]
    (ν : Measure (adelicUnitaryGroup E fun _ : Fin m ↦ -1))
    (x : adelicUnitaryGroup E (carrierSigns m)) : ℂ :=
  ∫ g, W.modKernel (W.upsilonChar ^ m) 1 h₄ h₇ θ Modulus.isConjFree_one (fun _ ↦ 1)
    (carrierPoly m) (g, x) ∂ν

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

/-- The additive character `y ↦ ψ_𝔪(tr(y Λ))` of the residues modulo `𝔪 Ô` of the maps
`n′ × n`, attached to a matrix `Λ` of residues, with `ψ_𝔪` the primitive character
`completedIdealAddChar` of `Ô / 𝔪 Ô` for the idele `t` representing `𝔪`. -/
def matrixTraceChar {𝔪 : Modulus E} {t : (𝔸ᶠ[E])ˣ} (ht : toFractionalIdeal t = FractionalIdeal.mk0 E
      ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)
    {n n' : Type*} [Fintype n] [Fintype n']
    (Λ : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart))
    (y : n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) : ℂ :=
  completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
    𝔪.finitePart_ne_bot ht (y ⬝ᵥ fun p ↦ Λ p.2 p.1)

end TauCeti.WeilData
