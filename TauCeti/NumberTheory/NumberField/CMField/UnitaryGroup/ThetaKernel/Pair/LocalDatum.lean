/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic

/-!
# Theta integrals of local data

Let `E` be a CM field with Weil data `W`, containing primitive fourth and seventh roots of unity,
`S`, `T` framed hermitian spaces on `n`, `m`, `a` an automorphic character of `U(1)` and `θ` a form
on the space of data of `Hom(S, T)` invariant under its rational vectors. Let `π : 𝔸_f → F` read a
set `A` of finite places disjoint from its conjugate (`TauCeti.ReadsAt O A π`), for instance the
projection to the product `E_A` of the completions at a finite set `A`
(`TauCeti.readsAt_restrictAt`).

The **theta integral of a local datum** (`TauCeti.WeilData.localThetaIntegral`) of a Fock vector
`v` and a locally constant function `Ψ` with compact support on the `m × n` matrices over `F` is
`I(v, Ψ)(g) = ∫ θ(ω_{a,a}(g, h) D(v, Ψ)) dμ(h)`, where `D(v, Ψ) = v ⊗ ((Ψ ∘ π)·vac)` is the local
datum (`TauCeti.WeilData.localDatum`) and `μ` is a measure on `G(t)`. For a split tame character
`𝔠 = (ν, A)` of `U(1)`, `F = E_A`, `a = ν⁻¹ υ₁^⌊n/2⌋` and `μ` the quotient measure of `[U(T)]`,
this is the theta integral `I_𝔠(v, Ψ)` of `𝔠`; the constant terms of these integrals along
isotropic lines are computed from the line terms of their data.

## Main definitions

* `TauCeti.WeilData.localThetaIntegral`: the theta integral `I(v, Ψ)` of a local datum.

## Main results

* `TauCeti.WeilData.localThetaIntegral_smul_right`, `TauCeti.WeilData.localThetaIntegral_smul_left`
  and the `_zero` lemmas: `I(v, Ψ)` is homogeneous in `v` and in `Ψ`, and vanishes when either is
  `0`.

## References

Ported from `New.Exchange.thetaLarge` in `src/Lib/Weil/DualPair/ThetaIntegrals.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the character of the Weil
representation is `ν⁻¹ υ₁^⌊n/2⌋` for the bundled split tame character `𝔠 = (ν, A)`, the finite
places are read through the completions at `A` and the measure is the quotient measure of
`[U(T)]`; here the character `a`, the reading map `π` and the measure `μ` are parameters.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open MeasureTheory NumberField
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [Ring F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {Φ : CMType E} (W : WeilData Φ) {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [DecidableEq (InfinitePlace E)] {s : n → ℤˣ} {t : m → ℤˣ}
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
  (a : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t))
  (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)

/-- The **theta integral of a local datum**
`I(v, Ψ)(g) = ∫ θ(ω_{a,a}(g, h)(v ⊗ (Ψ ∘ π)·vac)) dμ(h)` of a Fock vector `v` of the real
coordinates of `Hom(S, T)` and a locally constant function `Ψ` with compact support on the
`m × n` matrices over `F`, for the measure `μ` on `G(t)`. -/
def localThetaIntegral (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    adelicUnitaryGroup E s → ℂ :=
  (W.pairThetaKernel a a h₄ h₇ hθ).thetaIntegral μ (W.localDatum (pairSigns t s) hc h Ψ v)

/-- The theta integral of a local datum is the theta integral, for the kernel of the pair with
both characters `a`, of the local datum `v ⊗ (Ψ ∘ π)·vac`. -/
theorem localThetaIntegral_def (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ v =
      (W.pairThetaKernel a a h₄ h₇ hθ).thetaIntegral μ (W.localDatum (pairSigns t s) hc h Ψ v) :=
  (rfl)

/-- The theta integral of a local datum at `g` is `∫ θ(ω_{a,a}(g, h)(v ⊗ (Ψ ∘ π)·vac)) dμ(h)`. -/
theorem localThetaIntegral_apply (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (g : adelicUnitaryGroup E s) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ v g =
      ∫ x, θ (W.pairWeilRep s t a a h₄ h₇ (g, x) (W.localDatum (pairSigns t s) hc h Ψ v)) ∂μ := by
  rw [localThetaIntegral_def, FramedHermitianSpace.ThetaKernel.thetaIntegral_def,
    pairThetaKernel_omega, pairThetaKernel_theta]

/-- The theta integral of the local datum of the Fock vector `0` is `0`. -/
@[simp]
theorem localThetaIntegral_zero_right (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ 0 = 0 := by
  simp [localThetaIntegral_def]

/-- The theta integral of a local datum is homogeneous in the Fock vector. -/
theorem localThetaIntegral_smul_right (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ)
    (c : ℂ) (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ (c • v) =
      c • W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ v := by
  rw [localThetaIntegral_def, localDatum_smul_right,
    FramedHermitianSpace.ThetaKernel.thetaIntegral_smul,
    localThetaIntegral_def]

/-- The theta integral of the local datum of the function `0` is `0`. -/
@[simp]
theorem localThetaIntegral_zero_left
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h 0 v = 0 := by
  simp [localThetaIntegral_def]

/-- The theta integral of a local datum is homogeneous in the function `Ψ`. -/
theorem localThetaIntegral_smul_left (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ)
    (c : ℂ) (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h (c • Ψ) v =
      c • W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ v := by
  rw [localThetaIntegral_def, localDatum_smul_left,
    FramedHermitianSpace.ThetaKernel.thetaIntegral_smul,
    localThetaIntegral_def]

end WeilData

end TauCeti
