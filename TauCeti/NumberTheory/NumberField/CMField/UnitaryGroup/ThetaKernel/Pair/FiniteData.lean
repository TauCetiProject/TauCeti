/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ReadsAt
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.LocalDatum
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
function `f` with compact support on the `r × n` matrices over `E_S`, the **large theta integral**
(`TauCeti.WeilData.thetaLarge`) is the function

  `I_large(v, f)(g) = ∫_{[U(V)]} θ(ω(g, h)(v ⊗ (f ∘ π)·vac)) dh`

on `U(X)(𝔸)`: the theta integral over `[U(V)]` of the datum with real part `v`, the function
`x ↦ f(π x)` at `S` and the vacuum elsewhere (`TauCeti.WeilData.localDatum`), for the Weil
representation `ω` of the pair with the character `ν⁻¹ υ₁^{⌊n/2⌋}` on both groups.

For a space `U` with index set `b`, of signs `u`, a Fock vector `y` of the real coordinates of
`Hom(X, U)` and a locally constant function `f'` with compact support on the `n × b` matrices over
`E_S`, the **small theta integral** (`TauCeti.WeilData.thetaSmall`) is the theta integral over
`[U(U)]` of the datum with real part `y` and the function `x ↦ f'(π(conj x)ᵀ)` at the conjugates of
the places of `S`, for the Weil representation of the pair with the character `ν υ₁^{⌊n/2⌋}` of
`X`, evaluated at `det h` for `h ∈ U(U)(𝔸)`, and the character `υ₁^{#b}` of `U`, entering inverted
at `det g` for `g ∈ U(X)(𝔸)` (`TauCeti.WeilData.pairWeilRep`).

Here `[U(V)]` carries the measure `Γ_V.cutoffMeasure μ` of a measure `μ` on `U(V)(𝔸)`, the
quotient measure when `μ` is a Haar measure, and `θ` is a bounded form invariant under the
rational vectors of `Hom(X, V)`, for instance a theta functional.

## Main definitions

* `TauCeti.WeilData.thetaLarge`: the theta integral `I_large(v, f)`.
* `TauCeti.WeilData.thetaSmall`: the theta integral `I_small(y, f')`.

## Main results

* `TauCeti.WeilData.thetaLarge_def`, `TauCeti.WeilData.thetaSmall_def`: they are theta integrals
  `TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegral` of pair theta kernels.
* `TauCeti.WeilData.thetaLarge_apply`, `TauCeti.WeilData.thetaSmall_apply`: the integrals of the
  theta kernel that define them.
* `TauCeti.WeilData.thetaLarge_smul_left`, `TauCeti.WeilData.thetaSmall_smul_left`: they are
  homogeneous in the Fock vector.
* `TauCeti.WeilData.thetaLarge_eq_localThetaIntegral`: the large theta integral is the theta
  integral of a local datum (`TauCeti.WeilData.localThetaIntegral`).
* `TauCeti.WeilData.thetaLarge_smul_right`, `TauCeti.WeilData.thetaLarge_add_right`: the large
  theta integral is homogeneous in `f`, and additive on functions supported on matrices of full
  row rank when `v` has finite moments and the measure on `[U(V)]` is finite.
* `TauCeti.WeilData.isAutomorphicFunction_thetaLarge`,
  `TauCeti.WeilData.isAutomorphicFunction_thetaSmall`: on functions supported on matrices of full
  rank, for `S` nonempty and a Fock vector of finite moments, the theta integrals are automorphic.
* `TauCeti.WeilData.exists_linearMap_eq_thetaLarge`,
  `TauCeti.WeilData.exists_linearMap_eq_thetaSmall`: on such functions they are the values of a
  linear map.

## References

Adapted from `New.Exchange.thetaLarge` in `src/Lib/Weil/DualPair/ThetaIntegrals.lean`, from
`New.Exchange.thetaSmall` in `src/New/Determinant/Exchange/EquivariantDifference.lean` and from
`New.Exchange.ReadsAt.star` in `src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the character is the one of a bundled
split tame character, `f` is any function on matrices and the theta functional is fixed; here
`ν` is any automorphic character, `f` and `f'` are locally constant with compact support, as
`TauCeti.WeilData.localDatum` requires, and the form `θ` and the measure are parameters.
Additivity is adapted from `New.Exchange.exists_linear_thetaLarge` in
`src/New/Determinant/Exchange/EquivariantDifference.lean` of the same repository.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

open ReproducingModel

namespace WeilData

variable [DecidableEq (InfinitePlace E)] {Φ : CMType E} (W : WeilData Φ)
  {n r b : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype b]
  [DecidableEq b] {s : n → ℤˣ} {t : r → ℤˣ} {u : b → ℤˣ}
  {X : FramedHermitianSpace E s} {V : FramedHermitianSpace E t} {U : FramedHermitianSpace E u}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (ν : normOneAutomorphicCharacters E) {S : Set (HeightOneSpectrum (𝓞 E))} (hSf : S.Finite)
  (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)

/-- The **large theta integral** `I_large(v, f)` on `U(X)(𝔸)`: the theta integral over `[U(V)]`,
for the measure `Γ_V.cutoffMeasure μ` and the form `θ`, of the datum with real part `v`, the
function `x ↦ f(π x)` of the components `π x ∈ E_S` of `x` at the finite set `S`, and the vacuum
elsewhere, for the Weil representation of the pair `(X, V)` with the character `ν⁻¹ υ₁^{⌊n/2⌋}` on
both groups. Here `f` is a function of the `r × n` matrices over `E_S`, written as functions on
`r × n`. -/
def thetaLarge {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (f : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ) :
    adelicUnitaryGroup E s → ℂ :=
  (W.pairThetaKernel (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
      (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ hθ).thetaIntegral
    (V.rationalPoints.cutoffMeasure μ)
    (W.localDatum (pairSigns t s) hS (readsAt_restrictAt hSf) f v)

/-- The large theta integral is the theta integral over `[U(V)]` of the pair theta kernel with the
character `ν⁻¹ υ₁^{⌊n/2⌋}` on both groups, at the datum `v ⊗ (f ∘ π)·vac`. -/
theorem thetaLarge_def {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (f : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ) :
    W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f =
      (W.pairThetaKernel (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ hθ).thetaIntegral
        (V.rationalPoints.cutoffMeasure μ)
        (W.localDatum (pairSigns t s) hS (readsAt_restrictAt hSf) f v) :=
  (rfl)

/-- The large theta integral at `g` is `∫ θ(ω(g, h)(v ⊗ (f ∘ π)·vac)) dh` over `[U(V)]`, for the
Weil representation of the pair with the character `ν⁻¹ υ₁^{⌊n/2⌋}` on both groups. -/
theorem thetaLarge_apply {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (f : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ)
    (g : adelicUnitaryGroup E s) :
    W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f g =
      ∫ h, θ (W.pairWeilRep s t (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
        (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ (g, h)
          (W.localDatum (pairSigns t s) hS (readsAt_restrictAt hSf) f v))
        ∂V.rationalPoints.cutoffMeasure μ := by
  rw [thetaLarge, FramedHermitianSpace.ThetaKernel.thetaIntegral_def, pairThetaKernel_omega,
    pairThetaKernel_theta]

/-- The large theta integral is homogeneous in the Fock vector. -/
theorem thetaLarge_smul_left {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t)) (c : ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (f : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ) :
    W.thetaLarge h₄ h₇ ν hSf hS hθ μ (c • v) f = c • W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f := by
  rw [thetaLarge_def, thetaLarge_def, localDatum_smul_right,
    FramedHermitianSpace.ThetaKernel.thetaIntegral_smul]

/-- The large theta integral is the theta integral of a local datum, for the character
`ν⁻¹ υ₁^{⌊n/2⌋}` and the measure `Γ_V.cutoffMeasure μ`. -/
theorem thetaLarge_eq_localThetaIntegral {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (f : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ) :
    W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f =
      W.localThetaIntegral (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇
        hθ (V.rationalPoints.cutoffMeasure μ) hS (readsAt_restrictAt hSf) f v := by
  rw [thetaLarge_def, localThetaIntegral_def]

/-- The large theta integral is homogeneous in the function `f`. -/
theorem thetaLarge_smul_right {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t)) (c : ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (f : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ) :
    W.thetaLarge h₄ h₇ ν hSf hS hθ μ v (c • f) = c • W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f := by
  rw [thetaLarge_eq_localThetaIntegral, thetaLarge_eq_localThetaIntegral,
    localThetaIntegral_smul_left]

/-- **The large theta integral is additive in the function**, on functions supported on the
`r × n` matrices `x` over `E_S` with `L xᵀ = 1` for some `L`, for `S` nonempty, a Fock vector `v`
of finite moments and a finite measure `Γ_V.cutoffMeasure μ`. -/
theorem thetaLarge_add_right {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
    (μ : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
    (hne : S.Nonempty) {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))}
    (hv : Fock.HasFiniteMoments v)
    {f f' : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ}
    (hf : ∀ x, f.val x ≠ 0 →
      ∃ L : Matrix r n (∀ w : S, w.val.adicCompletion E),
        L * (Matrix.of (Function.curry x)).transpose = 1)
    (hf' : ∀ x, f'.val x ≠ 0 →
      ∃ L : Matrix r n (∀ w : S, w.val.adicCompletion E),
        L * (Matrix.of (Function.curry x)).transpose = 1) :
    W.thetaLarge h₄ h₇ ν hSf hS hθ μ v (f + f') =
      W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f + W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f' := by
  have : Nonempty S := hne.to_subtype
  rw [thetaLarge_eq_localThetaIntegral, thetaLarge_eq_localThetaIntegral,
    thetaLarge_eq_localThetaIntegral]
  exact W.localThetaIntegral_add_left _ h₄ h₇ hθ _ hS _ hf hf' hv

/-- **The large theta integral is automorphic** on functions supported on the `r × n` matrices `x`
over `E_S` with `L xᵀ = 1` for some `L`, for `S` nonempty, a Fock vector `v` of finite moments and a
finite measure `Γ_V.cutoffMeasure μ`. -/
theorem isAutomorphicFunction_thetaLarge {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
    (μ : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
    (hne : S.Nonempty) {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))}
    (hv : Fock.HasFiniteMoments v)
    {f : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ}
    (hf : ∀ x, f.val x ≠ 0 →
      ∃ L : Matrix r n (∀ w : S, w.val.adicCompletion E),
        L * (Matrix.of (Function.curry x)).transpose = 1) :
    X.IsAutomorphicFunction (W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f) := by
  have : Nonempty S := hne.to_subtype
  rw [thetaLarge_def]
  exact (W.isTargetBounded_localDatum _ _ h₄ h₇ hθ hS _ hf hv).isAutomorphicFunction_thetaIntegral _

/-- **The large theta integral as a linear map.** For `S` nonempty, a Fock vector `v` of finite
moments and a finite measure `Γ_V.cutoffMeasure μ`, some linear map of `f` agrees with
`I_large(v, f)` on the functions supported on the `r × n` matrices `x` over `E_S` with `L xᵀ = 1`
for some `L`. -/
theorem exists_linearMap_eq_thetaLarge {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
    (μ : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
    (hne : S.Nonempty) {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))}
    (hv : Fock.HasFiniteMoments v) :
    ∃ Λ : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
        adelicUnitaryGroup E s → ℂ,
      ∀ f, (∀ x, f.val x ≠ 0 → ∃ L : Matrix r n (∀ w : S, w.val.adicCompletion E),
          L * (Matrix.of (Function.curry x)).transpose = 1) →
        Λ f = W.thetaLarge h₄ h₇ ν hSf hS hθ μ v f := by
  have : Nonempty S := hne.to_subtype
  obtain ⟨Λ, hΛ⟩ := (W.pairThetaKernel
    (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
    (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) h₄ h₇ hθ
    ).exists_linearMap_eq_thetaIntegral (V.rationalPoints.cutoffMeasure μ)
  -- the local datum `f ↦ v ⊗ (f ∘ π)·vac` is linear in `f`
  let D : LocallyConstant.compactlySupported ℂ (r × n → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
      W.spaceOfData (pairSigns t s) :=
    { toFun f := W.localDatum (pairSigns t s) hS (readsAt_restrictAt hSf) f v
      map_add' f f' := W.localDatum_add_left _ hS _ f f' v
      map_smul' c f := W.localDatum_smul_left _ hS _ f c v }
  exact ⟨Λ ∘ₗ D, fun f hf ↦
    (hΛ _ (W.isTargetBounded_localDatum _ _ h₄ h₇ hθ hS _ hf hv)).trans (thetaLarge_def ..).symm⟩

/-- The **small theta integral** `I_small(y, f')` on `U(X)(𝔸)`: the theta integral over `[U(U)]`,
for the measure `Γ_U.cutoffMeasure μ` and the form `θ`, of the datum with real part `y`, the
function `x ↦ f'(π(conj x)ᵀ)` of the components of `x` at the conjugates of the places of `S`, and
the vacuum elsewhere, for the Weil representation of the pair `(X, U)` with the character
`ν υ₁^{⌊n/2⌋}` of `X`, evaluated at `det h` for `h ∈ U(U)(𝔸)`, and the character `υ₁^{#b}` of `U`,
entering inverted at `det g` for `g ∈ U(X)(𝔸)`. Here `f'` is a function of the `n × b` matrices
over `E_S`, written as functions on `n × b`, and its transpose `x ↦ f'(xᵀ)` is
`LocallyConstant.compactlySupported.congrLeftₗ` along the homeomorphism
`Homeomorph.piCongrLeft (Equiv.prodComm n b)`. -/
def thetaSmall {θ : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom U).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E u)] (μ : Measure (adelicUnitaryGroup E u))
    (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s)))
    (f' : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ) :
    adelicUnitaryGroup E s → ℂ :=
  (W.pairThetaKernel (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
      (normOneAutomorphicRestriction W.υ ^ Fintype.card b) h₄ h₇ hθ).thetaIntegral
    (U.rationalPoints.cutoffMeasure μ)
    (W.localDatum (pairSigns u s) (indicatorOne_preimage_conjPlace_mul_star_eq_zero hS)
      (readsAt_restrictAt hSf).comp_star
      (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
        (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
          (Equiv.prodComm n b)) f') y)

/-- The small theta integral is the theta integral over `[U(U)]` of the pair theta kernel with the
character `ν υ₁^{⌊n/2⌋}` of `X`, evaluated at `det h` for `h ∈ U(U)(𝔸)`, and the character
`υ₁^{#b}` of `U`, entering inverted at `det g` for `g ∈ U(X)(𝔸)`, at the datum
`y ⊗ (x ↦ f'(π(conj x)ᵀ))·vac`. -/
theorem thetaSmall_def {θ : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom U).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E u)] (μ : Measure (adelicUnitaryGroup E u))
    (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s)))
    (f' : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ) :
    W.thetaSmall h₄ h₇ ν hSf hS hθ μ y f' =
      (W.pairThetaKernel (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (normOneAutomorphicRestriction W.υ ^ Fintype.card b) h₄ h₇ hθ).thetaIntegral
        (U.rationalPoints.cutoffMeasure μ)
        (W.localDatum (pairSigns u s) (indicatorOne_preimage_conjPlace_mul_star_eq_zero hS)
          (readsAt_restrictAt hSf).comp_star
          (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
            (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
              (Equiv.prodComm n b)) f') y) :=
  (rfl)

/-- The small theta integral at `g` is `∫ θ(ω(g, h)(y ⊗ (x ↦ f'(π(conj x)ᵀ))·vac)) dh` over
`[U(U)]`, where `ω(g, h)` is the Weil representation of the pair: `ν υ₁^{⌊n/2⌋}(det h)` times
`υ₁^{#b}(det g)⁻¹` times the Weil operator of `x ↦ h x g⁻¹`. -/
theorem thetaSmall_apply {θ : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom U).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E u)] (μ : Measure (adelicUnitaryGroup E u))
    (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s)))
    (f' : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ)
    (g : adelicUnitaryGroup E s) :
    W.thetaSmall h₄ h₇ ν hSf hS hθ μ y f' g =
      ∫ h, θ (W.pairWeilRep s u (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
        (normOneAutomorphicRestriction W.υ ^ Fintype.card b) h₄ h₇ (g, h)
          (W.localDatum (pairSigns u s) (indicatorOne_preimage_conjPlace_mul_star_eq_zero hS)
            (readsAt_restrictAt hSf).comp_star
            (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
              (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
                (Equiv.prodComm n b)) f') y))
        ∂U.rationalPoints.cutoffMeasure μ := by
  rw [thetaSmall, FramedHermitianSpace.ThetaKernel.thetaIntegral_def, pairThetaKernel_omega,
    pairThetaKernel_theta]

omit [DecidableEq n] [Fintype b] in
/-- The transpose `x ↦ f'(xᵀ)` of a function `f'` of the `n × b` matrices is supported on the
`b × n` matrices `x` with `L xᵀ = 1` for some `L` if `f'` is supported on the matrices `y` with
`L y = 1` for some `L`. -/
private theorem exists_mul_transpose_eq_one_of_transpose {F : Type*} [Ring F] [TopologicalSpace F]
    {f' : LocallyConstant.compactlySupported ℂ (n × b → F) ℂ}
    (hf' : ∀ y, f'.val y ≠ 0 → ∃ L : Matrix b n F, L * Matrix.of (Function.curry y) = 1)
    (x : b × n → F)
    (hx : (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
      (Homeomorph.piCongrLeft (Y := fun _ ↦ F) (Equiv.prodComm n b)) f').val x ≠ 0) :
    ∃ L : Matrix b n F, L * (Matrix.of (Function.curry x)).transpose = 1 := by
  rw [LocallyConstant.compactlySupported.congrLeftₗ_apply] at hx
  obtain ⟨L, hL⟩ := hf' _ hx
  refine ⟨L, hL ▸ congrArg (L * ·) ?_⟩
  ext i j
  simp [Homeomorph.piCongrLeft_symm_apply]

/-- **The small theta integral is automorphic** on functions supported on the `n × b` matrices `y`
over `E_S` with `L y = 1` for some `L`, for `S` nonempty, a Fock vector `y` of finite moments and a
finite measure `Γ_U.cutoffMeasure μ`. -/
theorem isAutomorphicFunction_thetaSmall {θ : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom U).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E u)] [OpensMeasurableSpace (adelicUnitaryGroup E u)]
    (μ : Measure (adelicUnitaryGroup E u)) [IsFiniteMeasure (U.rationalPoints.cutoffMeasure μ)]
    (hne : S.Nonempty) {y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s))}
    (hy : Fock.HasFiniteMoments y)
    {f' : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ}
    (hf' : ∀ z, f'.val z ≠ 0 →
      ∃ L : Matrix b n (∀ w : S, w.val.adicCompletion E), L * Matrix.of (Function.curry z) = 1) :
    X.IsAutomorphicFunction (W.thetaSmall h₄ h₇ ν hSf hS hθ μ y f') := by
  have : Nonempty S := hne.to_subtype
  rw [thetaSmall_def]
  exact (W.isTargetBounded_localDatum _ _ h₄ h₇ hθ _ _
    (exists_mul_transpose_eq_one_of_transpose hf') hy).isAutomorphicFunction_thetaIntegral _

/-- **The small theta integral as a linear map.** For `S` nonempty, a Fock vector `y` of finite
moments and a finite measure `Γ_U.cutoffMeasure μ`, some linear map of `f'` agrees with
`I_small(y, f')` on the functions supported on the `n × b` matrices `z` over `E_S` with `L z = 1`
for some `L`. -/
theorem exists_linearMap_eq_thetaSmall {θ : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom U).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E u)] [OpensMeasurableSpace (adelicUnitaryGroup E u)]
    (μ : Measure (adelicUnitaryGroup E u)) [IsFiniteMeasure (U.rationalPoints.cutoffMeasure μ)]
    (hne : S.Nonempty) {y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s))}
    (hy : Fock.HasFiniteMoments y) :
    ∃ Λ : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
        adelicUnitaryGroup E s → ℂ,
      ∀ f', (∀ z, f'.val z ≠ 0 → ∃ L : Matrix b n (∀ w : S, w.val.adicCompletion E),
          L * Matrix.of (Function.curry z) = 1) →
        Λ f' = W.thetaSmall h₄ h₇ ν hSf hS hθ μ y f' := by
  have : Nonempty S := hne.to_subtype
  obtain ⟨Λ, hΛ⟩ := (W.pairThetaKernel
    (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
    (normOneAutomorphicRestriction W.υ ^ Fintype.card b) h₄ h₇ hθ
    ).exists_linearMap_eq_thetaIntegral (U.rationalPoints.cutoffMeasure μ)
  -- the local datum of the transpose of `f'` is linear in `f'`
  let D : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
      W.spaceOfData (pairSigns u s) :=
    { toFun f' := W.localDatum (pairSigns u s) (indicatorOne_preimage_conjPlace_mul_star_eq_zero hS)
        (readsAt_restrictAt hSf).comp_star
        (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
          (Homeomorph.piCongrLeft (Y := fun _ ↦ ∀ w : S, w.val.adicCompletion E)
            (Equiv.prodComm n b)) f') y
      map_add' f f' := by
        simp only [map_add]
        exact W.localDatum_add_left _ _ _ _ _ y
      map_smul' c f := by
        simp only [map_smul, RingHom.id_apply]
        exact W.localDatum_smul_left _ _ _ _ c y }
  exact ⟨Λ ∘ₗ D, fun f' hf' ↦ (hΛ _ (W.isTargetBounded_localDatum _ _ h₄ h₇ hθ _ _
    (exists_mul_transpose_eq_one_of_transpose hf') hy)).trans (thetaSmall_def ..).symm⟩

/-- The small theta integral is homogeneous in the Fock vector. -/
theorem thetaSmall_smul_left {θ : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom U).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E u)] (μ : Measure (adelicUnitaryGroup E u)) (c : ℂ)
    (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s)))
    (f' : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ) :
    W.thetaSmall h₄ h₇ ν hSf hS hθ μ (c • y) f' = c • W.thetaSmall h₄ h₇ ν hSf hS hθ μ y f' := by
  rw [thetaSmall_def, thetaSmall_def, localDatum_smul_right,
    FramedHermitianSpace.ThetaKernel.thetaIntegral_smul]

end WeilData

end TauCeti
