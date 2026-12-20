/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ReadsAt
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction

/-!
# Theta integrals with finite data at a set of places

Let `E` be a CM field with a CM type `Φ` and Weil data `W` with splitting character `υ`, containing
a primitive fourth and a primitive seventh root of unity, `υ₁` the restriction of `υ` to the
norm-one ideles, `ν` an automorphic character of `U(1)`, and `S` a finite set of finite places of
`E` containing no place together with its conjugate. Write `E_S = ∏_{v ∈ S} E_v`, and let
`π : 𝔸_f → E_S` be the restriction to `S` (`IsDedekindDomain.FiniteAdeleRing.restrictAt`).

Let `X` be a hermitian space with index set `n`, of signs `s`, and `V` one with index set `r`, of
signs `t`. For a Fock vector `v` of the real coordinates of `Hom(X, V)` and a locally constant
function `Φ` with compact support on the `r × n` matrices over `E_S`, the **large theta integral**
(`TauCeti.WeilData.thetaLarge`) is the function

  `I_large(v, Φ)(g) = ∫_{[U(V)]} θ(ω(g, h)(v ⊗ (Φ ∘ π)·vac)) dh`

on `U(X)(𝔸)`: the theta integral over `[U(V)]` of the datum with real part `v`, the function
`x ↦ Φ(π x)` at `S` and the vacuum elsewhere (`TauCeti.WeilData.localDatum`), for the Weil
representation `ω` of the pair with the character `ν⁻¹ υ₁^{⌊n/2⌋}` on both groups.

For a space `U` with index set `b`, of signs `u`, a Fock vector `y` of the real coordinates of
`Hom(X, U)` and a locally constant function `Ψ` with compact support on the `n × b` matrices over
`E_S`, the **small theta integral** (`TauCeti.WeilData.thetaSmall`) is the theta integral over
`[U(U)]` of the datum with real part `y` and the function `x ↦ Ψ(π(conj x)ᵀ)` at the conjugates of
the places of `S`, for the characters `ν υ₁^{⌊n/2⌋}` on `U(X)` and `υ₁^{#b}` on `U(U)`.

Here `[U(V)]` carries the measure `Γ_V.cutoffMeasure μ` of a measure `μ` on `U(V)(𝔸)`, the
quotient measure when `μ` is a Haar measure, and `θ` is a bounded form invariant under the
rational vectors of `Hom(X, V)`, for instance a theta functional.

## Main definitions

* `TauCeti.WeilData.thetaLarge`: the theta integral `I_large(v, Φ)`.
* `TauCeti.WeilData.thetaSmall`: the theta integral `I_small(y, Ψ)`.

## Main results

* `TauCeti.WeilData.thetaLarge_apply`, `TauCeti.WeilData.thetaSmall_apply`: the integrals of the
  theta kernel that define them.
* `TauCeti.indicatorOne_preimage_conjPlace_mul_star`: the conjugates of a set of places disjoint
  from its conjugates are disjoint from their conjugates.

## References

Adapted from `New.Exchange.thetaLarge` in `src/Lib/Weil/DualPair/ThetaIntegrals.lean`, from
`New.Exchange.thetaSmall` in `src/New/Determinant/Exchange/EquivariantDifference.lean` and from
`New.Exchange.ReadsAt.star` in `src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the character is the one of a bundled
split tame character, `Φ` is any function on matrices and the theta functional is fixed; here
`ν` is any automorphic character, `Φ` and `Ψ` are locally constant with compact support, as
`TauCeti.WeilData.localDatum` requires, and the form `θ` and the measure are parameters.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- If a set `S` of finite places contains no place together with its conjugate, in the form
`e_S · conj e_S = 0`, then so does the set `conj⁻¹ S` of the conjugates of its places. -/
theorem indicatorOne_preimage_conjPlace_mul_star {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) :
    indicatorOne (K := E) (conjPlace ⁻¹' S) * star (indicatorOne (K := E) (conjPlace ⁻¹' S)) =
      0 := by
  rw [← star_indicatorOne, star_star, mul_comm, hS]

open ReproducingModel

namespace WeilData

variable [DecidableEq (InfinitePlace E)] {Φ : CMType E} (W : WeilData Φ)
  {n r b : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype b]
  [DecidableEq b] {s : n → ℤˣ} {t : r → ℤˣ} {u : b → ℤˣ}
  {X : FramedHermitianSpace E s} {V : FramedHermitianSpace E t} {U : FramedHermitianSpace E u}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (ν : normOneAutomorphicCharacters E) {S : Set (HeightOneSpectrum (𝓞 E))} (hSf : S.Finite)
  (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)

/-- The **large theta integral** `I_large(v, Φ)` on `U(X)(𝔸)`: the theta integral over `[U(V)]`,
for the measure `Γ_V.cutoffMeasure μ` and the form `θ`, of the datum with real part `v`, the
function `x ↦ Φ(π x)` of the components `π x ∈ E_S` of `x` at the finite set `S`, and the vacuum
elsewhere, for the Weil representation of the pair `(X, V)` with the character `ν⁻¹ υ₁^{⌊n/2⌋}` on
both groups. Here `Φ` is a function of the `r × n` matrices over `E_S`, written as functions on
`r × n`. -/
def thetaLarge {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (Φ' : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ) :
    adelicUnitaryGroup E s → ℂ :=
  (W.pairThetaKernel (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
      (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ hθ).thetaIntegral
    (V.rationalPoints.cutoffMeasure μ)
    (W.localDatum (pairSigns t s) hS (readsAt_restrictAt hSf) Φ' v)

/-- The large theta integral at `g` is `∫ θ(ω(g, h)(v ⊗ (Φ ∘ π)·vac)) dh` over `[U(V)]`, for the
Weil representation of the pair with the character `ν⁻¹ υ₁^{⌊n/2⌋}` on both groups. -/
theorem thetaLarge_apply {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (Φ' : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ)
    (g : adelicUnitaryGroup E s) :
    W.thetaLarge h₄ h₇ ν hSf hS hθ μ v Φ' g =
      ∫ h, θ (W.pairWeilRep s t (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
        (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ (g, h)
          (W.localDatum (pairSigns t s) hS (readsAt_restrictAt hSf) Φ' v))
        ∂V.rationalPoints.cutoffMeasure μ := by
  rw [thetaLarge, FramedHermitianSpace.ThetaKernel.thetaIntegral_def, pairThetaKernel_omega,
    pairThetaKernel_theta]

/-- The **small theta integral** `I_small(y, Ψ)` on `U(X)(𝔸)`: the theta integral over `[U(U)]`,
for the measure `Γ_U.cutoffMeasure μ` and the form `θ`, of the datum with real part `y`, the
function `x ↦ Ψ(π(conj x)ᵀ)` of the components of `x` at the conjugates of the places of `S`, and
the vacuum elsewhere, for the Weil representation of the pair `(X, U)` with the characters
`ν υ₁^{⌊n/2⌋}` on `U(X)` and `υ₁^{#b}` on `U(U)`. Here `Ψ` is a function of the `n × b` matrices
over `E_S`, written as functions on `n × b`, and its transpose `x ↦ Ψ(xᵀ)` is
`LocallyConstant.compactlySupported.congrLeftₗ` along the homeomorphism
`Homeomorph.piCongrLeft (Equiv.prodComm n b)`. -/
def thetaSmall {θ : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom U).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E u)] (μ : Measure (adelicUnitaryGroup E u))
    (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s)))
    (Ψ : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ) :
    adelicUnitaryGroup E s → ℂ :=
  (W.pairThetaKernel (normOneAutomorphicRestriction W.υ ^ Fintype.card b)
      (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ hθ).thetaIntegral
    (U.rationalPoints.cutoffMeasure μ)
    (W.localDatum (pairSigns u s) (indicatorOne_preimage_conjPlace_mul_star hS)
      (readsAt_restrictAt hSf).comp_star
      (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
        (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
          (Equiv.prodComm n b)) Ψ) y)

/-- The small theta integral at `g` is `∫ θ(ω(g, h)(y ⊗ (x ↦ Ψ(π(conj x)ᵀ))·vac)) dh` over
`[U(U)]`, for the Weil representation of the pair with the characters `ν υ₁^{⌊n/2⌋}` on `U(X)` and
`υ₁^{#b}` on `U(U)`. -/
theorem thetaSmall_apply {θ : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom U).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E u)] (μ : Measure (adelicUnitaryGroup E u))
    (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s)))
    (Ψ : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ)
    (g : adelicUnitaryGroup E s) :
    W.thetaSmall h₄ h₇ ν hSf hS hθ μ y Ψ g =
      ∫ h, θ (W.pairWeilRep s u (normOneAutomorphicRestriction W.υ ^ Fintype.card b)
        (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ (g, h)
          (W.localDatum (pairSigns u s) (indicatorOne_preimage_conjPlace_mul_star hS)
            (readsAt_restrictAt hSf).comp_star
            (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
              (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
                (Equiv.prodComm n b)) Ψ) y))
        ∂U.rationalPoints.cutoffMeasure μ := by
  rw [thetaSmall, FramedHermitianSpace.ThetaKernel.thetaIntegral_def, pairThetaKernel_omega,
    pairThetaKernel_theta]

end WeilData

end TauCeti
