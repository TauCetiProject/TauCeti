/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ConstantTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.HomLocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.ThetaLift.StandardData.Tame

/-!
# Theta integrals of local data, plane data and their constant terms

Let `E` be a CM field with Weil data `W`, containing primitive fourth and seventh roots of unity,
`S`, `T` framed hermitian spaces on `n`, `m`, `a` an automorphic character of `U(1)` and `θ` a form
on the space of data of `Hom(S, T)` invariant under its rational vectors. Let `π : 𝔸_f → F` read a
set `A` of finite places disjoint from its conjugate (`TauCeti.ReadsAt O A π`), for instance the
projection to the product `E_A` of the completions at a finite set `A`
(`TauCeti.readsAt_restrictAt`).

* The **theta integral of a local datum** (`TauCeti.WeilData.localThetaIntegral`) of a Fock vector
  `v` and a locally constant function `Ψ` with compact support on the `m × n` matrices over `F` is
  `I(v, Ψ)(g) = ∫ θ(ω_{a,a}(g, h) D(v, Ψ)) dμ(h)`, where `D(v, Ψ) = v ⊗ ((Ψ ∘ π)·vac)` is the local
  datum (`TauCeti.WeilData.localDatum`) and `μ` is a measure on `G(t)`. For a split tame character
  `𝔠 = (ν, A)` of `U(1)`, `F = E_A`, `a = ν⁻¹ υ₁^⌊n/2⌋` and `μ` the quotient measure of `[U(T)]`,
  this is the theta integral `I_𝔠(v, Ψ)` of `𝔠`.

Let moreover `D` be a base-adapted isotropic splitting of `S′` over `S` along `p` and `T′` a framed
hermitian space on `m′`, with an identification `σ : b ⊕ m′ ≃ n′` of the coordinates of `S′`, let
`χ` be a locally constant multiplicative character of `O` and `y` an integral `b × n` matrix.

* The **plane row datum** (`TauCeti.IsotropicSplitting.planeRowDatum`) is the standard row datum
  of `y` composed with the projection `S′ → S`, read in the coordinates `σ`: the function
  `x ↦ χ⁻¹(det(y I^∨; x))` on the `m′ × n′` matrices `x` with `(y I^∨; x) ∈ GL_{n′}(O)`, and `0`
  elsewhere, where `I^∨` is the coordinate of the core in the adapted frame of `D`
  (`TauCeti.IsotropicSplitting.adaptedFrame`).
* The **plane datum** (`TauCeti.WeilData.planeDatum`) is the local datum on `Hom(S′, T′)` of a Fock
  vector `v` and the plane row datum.
* The **plane constant term** (`TauCeti.WeilData.planeConstantTerm`) is the constant term along
  `D` (`TauCeti.IsotropicSplitting.constantTerm`), at a Levi point `m(u, g)`, of the theta integral
  of `(S′, T′)` at the plane datum.

## Main definitions

* `TauCeti.WeilData.localThetaIntegral`: the theta integral `I(v, Ψ)` of a local datum.
* `TauCeti.IsotropicSplitting.planeRowDatum`: the standard row datum composed with the projection
  to the core.
* `TauCeti.WeilData.planeDatum`: the plane datum.
* `TauCeti.WeilData.planeConstantTerm`: the constant term along `D` of the theta integral of the
  plane datum.

## References

Ported from `New.Exchange.thetaLarge` in `src/Lib/Weil/DualPair/ThetaIntegrals.lean` and from
`New.Exchange.planeDatum` and `New.Exchange.planeConstantTerm` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the character of the Weil
representation is `ν⁻¹ υ₁^⌊n/2⌋` for the bundled split tame character `𝔠 = (ν, A)`, the local
character is `χ_𝔠`, the finite places are read through the completions at `A`, the splitting is
along a line and the measure is the quotient measure of `[U(T)]`; here the character `a`, the
local character `χ`, the reading map `π`, the rank `p` of the splitting and the measure `μ` are
parameters.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [CommRing F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}

/-! ### Theta integrals of local data -/

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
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

end WeilData

/-! ### The plane row datum -/

namespace IsotropicSplitting

variable {n n' p b m' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {D : IsotropicSplitting S'.gram S.gram p}
  (hD : IsBaseAdapted S' S D) (h : ReadsAt O A π)
  (σ : b ⊕ m' ≃ n') (y : Matrix b n O)

/-- The integral `b × (b ⊕ m′)` matrix `y I^∨`, read in the coordinates `σ` of `S′`: the matrix
`y` composed with the projection `S′ → S` of the adapted frame of `D`. -/
def planeRow : Matrix b (b ⊕ m') O :=
  Matrix.of fun i j ↦ ⟨(y.map Subtype.val * (adaptedFrame hD h).dualI) i (σ j),
    O.sum_mem fun k _ ↦ O.mul_mem (y i k).property ((adaptedFrame hD h).mem_dualI k (σ j))⟩

/-- The entries of `planeRow` are those of `y I^∨`, read in the coordinates `σ`. -/
@[simp]
theorem coe_planeRow_apply (i : b) (j : b ⊕ m') :
    (planeRow hD h σ y i j : F) = (y.map Subtype.val * (adaptedFrame hD h).dualI) i (σ j) :=
  (rfl)

variable [Fintype b] [DecidableEq b] [Fintype m'] [DecidableEq m'] (χ : MulChar O ℂ)
  (hχ : IsLocallyConstant χ)

include h hχ in
/-- The standard row datum of `planeRow`, with the columns of the `m′ × n′` matrices read in the
order `σ`, is locally constant. -/
theorem isLocallyConstant_standardRowDatum_planeRow :
    IsLocallyConstant fun x : m' × n' → F ↦
      O.standardRowDatum χ (planeRow hD h σ y) (Matrix.of fun i j ↦ x (i, σ j)) := by
  have := h.isTopologicalRing
  exact (O.isLocallyConstant_standardRowDatum χ (planeRow hD h σ y) h.isOpen hχ).comp_continuous
    (continuous_matrix fun i j ↦ continuous_apply (i, σ j))

include h in
/-- The standard row datum of `planeRow`, with the columns of the `m′ × n′` matrices read in the
order `σ`, has compact support. -/
theorem hasCompactSupport_standardRowDatum_planeRow :
    HasCompactSupport fun x : m' × n' → F ↦
      O.standardRowDatum χ (planeRow hD h σ y) (Matrix.of fun i j ↦ x (i, σ j)) := by
  have : T2Space F := h.isEmbedding_lift.t2Space
  -- Reading the columns in the order `σ` is a homeomorphism onto the matrices.
  let e : (m' × n' → F) ≃ₜ Matrix m' (b ⊕ m') F :=
    { toFun x := Matrix.of fun i j ↦ x (i, σ j)
      invFun M ij := M ij.1 (σ.symm ij.2)
      left_inv x := by ext ij; simp
      right_inv M := by ext i j; simp
      continuous_toFun := continuous_matrix fun i j ↦ continuous_apply (i, σ j)
      continuous_invFun := continuous_pi fun ij ↦
        (continuous_apply (σ.symm ij.2)).comp (continuous_apply ij.1) }
  exact (O.hasCompactSupport_standardRowDatum χ (planeRow hD h σ y) h.isCompact).comp_homeomorph e

/-- The **plane row datum** of an integral `b × n` matrix `y`: the standard row datum of `y`
composed with the projection `S′ → S` of the adapted frame of `D`, in the coordinates `σ` of `S′`.
It sends an `m′ × n′` matrix `x` to `χ⁻¹(det(y I^∨; x))` if the matrix with the rows of `y I^∨`
and of `x` (columns in the order `σ`) lies in `GL_{n′}(O)`, and to `0` otherwise. -/
def planeRowDatum : LocallyConstant.compactlySupported ℂ (m' × n' → F) ℂ :=
  ⟨⟨_, isLocallyConstant_standardRowDatum_planeRow hD h σ y χ hχ⟩,
    LocallyConstant.mem_compactlySupported.2
      (hasCompactSupport_standardRowDatum_planeRow hD h σ y χ)⟩

/-- The plane row datum at `x` is the standard row datum of `y I^∨` at `x`, both read in the
coordinates `σ`. -/
theorem planeRowDatum_apply (x : m' × n' → F) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) x =
      O.standardRowDatum χ (planeRow hD h σ y) (Matrix.of fun i j ↦ x (i, σ j)) :=
  (rfl)

end IsotropicSplitting

/-! ### The plane datum and its constant term -/

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n n' p b m' : Type*} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p] [Fintype b] [DecidableEq b]
  [Fintype m'] [DecidableEq m'] [DecidableEq (InfinitePlace E)]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T' : FramedHermitianSpace E t'}
  {D : IsotropicSplitting S'.gram S.gram p} (hD : IsotropicSplitting.IsBaseAdapted S' S D)
  (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
  (σ : b ⊕ m' ≃ n') (y : Matrix b n O) (χ : MulChar O ℂ) (hχ : IsLocallyConstant χ)
  (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s')))

/-- The **plane datum** of a Fock vector `v` of the real coordinates of `Hom(S′, T′)` and an
integral `b × n` matrix `y`: the local datum on `Hom(S′, T′)` with `v` at the real places and the
plane row datum of `y` (the standard row datum of `y` composed with the projection `S′ → S`) above
`A`. -/
def planeDatum : W.spaceOfData (pairSigns t' s') :=
  W.localDatum (pairSigns t' s') hc h (IsotropicSplitting.planeRowDatum hD h σ y χ hχ) v

/-- The plane datum is the local datum of `v` and the plane row datum. -/
theorem planeDatum_def :
    W.planeDatum hD hc h σ y χ hχ v =
      W.localDatum (pairSigns t' s') hc h (IsotropicSplitting.planeRowDatum hD h σ y χ hχ) v :=
  (rfl)

variable (a : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E t')] (μ : Measure (adelicUnitaryGroup E t'))
  {j : Eˣ} (hj : star (j : E) = -j)

/-- The **plane constant term** at the Levi point `m(u, g)` of the stabiliser of the isotropic
frame of `D`, for `u ∈ GL_p(𝔸)` and `g ∈ G(s)`: the mean over the unipotent radical of that
stabiliser, modulo its rational points, of the theta integral of `(S′, T′)` at the plane datum,
for the characters `a, a` and the measure `μ`. -/
def planeConstantTerm (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s) :
    ℂ :=
  D.constantTerm hj (W.localThetaIntegral a h₄ h₇ hθ μ hc h
    (IsotropicSplitting.planeRowDatum hD h σ y χ hχ) v) x

/-- The plane constant term is the constant term along `D` of the theta integral of the local
datum of `v` and the plane row datum. -/
theorem planeConstantTerm_def
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s) :
    W.planeConstantTerm hD hc h σ y χ hχ v a h₄ h₇ hθ μ hj x =
      D.constantTerm hj (W.localThetaIntegral a h₄ h₇ hθ μ hc h
        (IsotropicSplitting.planeRowDatum hD h σ y χ hχ) v) x :=
  (rfl)

end WeilData

end TauCeti
