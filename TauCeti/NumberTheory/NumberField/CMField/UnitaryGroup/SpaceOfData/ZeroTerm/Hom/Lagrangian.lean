/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom

/-!
# Zero terms along Lagrangians

Let `V = (J, x)` be a framed hermitian space of signs `s` on `n` over a CM field `E`, with Gram
matrix `J` and adelic frame `x`, and `T` a framed hermitian space of signs `s′` on `n′`; write
`x_H` for the adelic frame of the space of maps `Hom(V, T)`. A complete splitting `P` of `J`
(`Matrix.CompleteSplitting`), with frames `P.k`, `P.l` and coordinates `P.kCoord`, `P.lCoord`, is
a splitting of `V` over the standard space of rank zero. It induces a splitting of `Hom(V, T)`
over the rank-zero space `Hom(0, T)` (`TauCeti.IsotropicSplitting.homSource`), whose frame `k`
we write `k_H`. The matrix slices `f ↦ f[X]` of `Hom(V, T)` (`TauCeti.IsotropicSplitting.homSlice`)
take values in the data of `Hom(0, T)`, functions on a point. Evaluating there gives the value
`f[X](0)` of `f` at `X` in the Schrödinger model of `P`. For a finite measure `μ` and a form `θ`
invariant under the rational vectors of `Hom(V, T)`, the value at `X = 0` is the mean
`∫ θ(ϱ(x_H⁻¹ k_H b) f) dμ(b)` along `k_H`.

The **zero term along a Lagrangian** `L` of `V` is the value at `0` for the complete splitting
chosen for `L` (`Matrix.IsLagrangian.chosenSplitting`) and the Haar probability measure. For a
form `θ` invariant under the rational vectors of `Hom(V, T)` it depends on `L` only: it is the
value at `0` of every complete splitting whose Lagrangian is `L`, for every right-invariant
probability measure.

## Main definitions

* `Matrix.CompleteSplitting.mixedValue`: the value `f ↦ f[X](0)` in the model of a complete
  splitting.
* `Matrix.IsLagrangian.zeroTerm`: the zero term along a Lagrangian.

## Main results

* `Matrix.CompleteSplitting.mixedValue_apply`: the value at `X` is the value at `0` of the
  translate `ϱ(X · P.kCoord · x) f`.
* `Matrix.CompleteSplitting.mixedValue_zero_apply`: the value at `0` is the mean along `k_H`.
* `Matrix.CompleteSplitting.mixedValue_zero_eq_of_lagrangian_eq`: complete splittings with the
  same Lagrangian have the same value at `0`.
* `Matrix.IsLagrangian.zeroTerm_eq_mixedValue_zero`: the zero term along `L` is the value at `0`
  of every complete splitting whose Lagrangian is `L`.
* `Matrix.CompleteSplitting.hasSum_mixedValue_standard`: for the standard definite space `T`
  and values `f[ξ]` taken with an invariant probability measure on the adelic quotient, `θ(f)` is
  the sum of the values `f[ξ]` over the rational matrices `ξ`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`, declarations
`New.SiegelWeil.mixedValue`, `New.SiegelWeil.Lagrangian.zeroTerm` and
`New.SiegelWeil.zeroTerm_lagrangian_eq_theta`. There the theta functionals and measures are the
canonical ones; here the form `θ` on `Hom(V, T)` and the measure of `mixedValue` are parameters,
`Hom(0, T)` is read through evaluation at its point, and the adelic matrix `X` is given by its
archimedean and finite components.

`Matrix.CompleteSplitting.hasSum_mixedValue_standard` is a step of
`New.SiegelWeil.siegel_weil_one_vector` in `src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0), which descends from grh-lean.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

open TauCeti TauCeti.ReproducingModel TauCeti.WeilData TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p] [Fintype q]
  [DecidableEq q] {s : n → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)

namespace Matrix.CompleteSplitting

variable (P : CompleteSplitting V.gram p)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- The **value at `X` in the Schrödinger model** of a complete splitting `P` of `V`: the form
`f ↦ f[X](0)` on `𝒮(Hom(V, T))`, where `f[X]` is the matrix slice of `f` at the adelic `n′ × p`
matrix `X`, a datum of the rank-zero space `Hom(0, T)`, evaluated at its point. -/
def mixedValue (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ :=
  evalCLM 0 ∘L (P.copy rfl gram_standard).homSlice T W μ θ (evalCLM 0) X

/-- The value at `X` is the evaluation of the matrix slice at `X`. -/
theorem mixedValue_def (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    P.mixedValue T W μ θ X =
      evalCLM 0 ∘L (P.copy rfl gram_standard).homSlice T W μ θ (evalCLM 0) X :=
  (rfl)

/-- The value at `X` is the value at `0` of the translate `ϱ(X · P.kCoord · x) f`, by the adelic
`n′ × n` matrix `X · P.kCoord · x` read as a vector of `Hom(V, T)`, `x` being the frame of `V`. -/
theorem mixedValue_apply (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    P.mixedValue T W μ θ X f = P.mixedValue T W μ θ 0 (W.dataHeisenbergRep (pairSigns s' s)
      (adelicUncurry E n' n (X.1 * (P.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        X.2 * (P.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _)))) f) := by
  rw [mixedValue_def, mixedValue_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, IsotropicSplitting.homSlice_apply,
    IsotropicSplitting.homSlice_zero, IsotropicSplitting.copy_kCoord]

section Standard

variable {θ' : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s) →L[ℂ] ℂ}

/-- **The theta functional is the sum of the values at the rational matrices**, for the standard
definite space: `θ(f) = ∑_{ξ ∈ E^{n′ × p}} f[ξ]`, where the values `f[ξ]` are taken with a
right-invariant probability measure `μ` on the adelic quotient `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem hasSum_mixedValue_standard [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (hθ' : IsLatticeInvariant (V.hom (FramedHermitianSpace.standard E n')).rationalVectors θ')
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s)) :
    HasSum (fun ξ : Matrix n' p E ↦ P.mixedValue (FramedHermitianSpace.standard E n') W μ θ'
      (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f) (θ' f) := by
  let ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((FramedHermitianSpace.standard E Empty).hom
      (FramedHermitianSpace.standard E n')).rationalVectors.range) :=
      Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_addHaarMeasure_top
  simpa [mixedValue_def, frame_standard] using
    (P.copy rfl gram_standard).hasSum_apply_homSlice (FramedHermitianSpace.standard E n') W μ
      hθ' h₄ h₇ (isThetaFunctional_evalCLM_zero ν₀) f

end Standard

variable [IsFiniteMeasure μ] {θ} (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)

include hθ in
/-- **The value at `0` is the mean along `k_H`**: for a finite measure `μ` and a form `θ`
invariant under the rational vectors of `Hom(V, T)`, the value of `f` at `0` is
`∫ θ(ϱ(x_H⁻¹ k_H b) f) dμ(b)`, the integral running over `b ∈ 𝔸^{n′ × p} / E^{n′ × p}`, with `x_H`
the frame of `Hom(V, T)` and `k_H` the frame of the splitting of `Hom(V, T)` induced by `P`. -/
theorem mixedValue_zero_apply (f : W.spaceOfData (pairSigns s' s)) :
    P.mixedValue T W μ θ 0 f = ∫ r, θ (W.dataHeisenbergRep (pairSigns s' s)
      (((P.copy rfl gram_standard).homSource T).kVec (Quotient.out r)) f) ∂μ := by
  rw [mixedValue_def, ContinuousLinearMap.comp_apply, IsotropicSplitting.homSlice_zero,
    IsotropicSplitting.zeroTerm_evalCLM_zero _ W μ hθ, ContinuousLinearMap.smulRight_apply,
    evalCLM_apply, ReproducingModel.smul_apply, dataVacuum_eq, vacuum_apply_zero, mul_one,
    IsotropicSplitting.kMean_apply]

omit [IsFiniteMeasure μ] in
include hθ in
/-- **Complete splittings with the same Lagrangian have the same value at `0`**: for complete
splittings `P` and `P'` of `V` with `P.lagrangian = P'.lagrangian`, a form `θ` invariant under
the rational vectors of `Hom(V, T)` and right-invariant probability measures `μ` and `μ'`, the
values at `0` in the models of `P` and `P'` agree. -/
theorem mixedValue_zero_eq_of_lagrangian_eq [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (P' : CompleteSplitting V.gram q) (h : P.lagrangian = P'.lagrangian)
    (μ' : Measure (((n' × q → InfiniteAdeleRing E) × (n' × q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × q)).rationalVectors.range))
    [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant] :
    P.mixedValue T W μ θ 0 = P'.mixedValue T W μ' θ 0 := by
  have hk : LinearMap.range (P'.copy rfl gram_standard).k.mulVecLin =
      LinearMap.range (P.copy rfl gram_standard).k.mulVecLin := by
    rw [IsotropicSplitting.copy_k, IsotropicSplitting.copy_k, ← P.lagrangian_def,
      ← P'.lagrangian_def, h]
  have hH : LinearMap.range ((P'.copy rfl gram_standard).homSource T).k.mulVecLin =
      LinearMap.range ((P.copy rfl gram_standard).homSource T).k.mulVecLin := by
    rw [IsotropicSplitting.homSource_k, IsotropicSplitting.homSource_k,
      ← IsotropicSplitting.kroneckerSource_k _ T.isHermitian_gram T.isUnit_gram,
      ← IsotropicSplitting.kroneckerSource_k _ T.isHermitian_gram T.isUnit_gram]
    exact le_antisymm (IsotropicSplitting.range_kroneckerSource_k_le _ _ _ hk.le)
      (IsotropicSplitting.range_kroneckerSource_k_le _ _ _ hk.ge)
  ext1 f
  rw [P.mixedValue_zero_apply T W μ hθ, P'.mixedValue_zero_apply T W μ' hθ,
    ← IsotropicSplitting.kMean_apply _ W μ hθ, ← IsotropicSplitting.kMean_apply _ W μ' hθ,
    IsotropicSplitting.kMean_eq_of_range_k_eq W μ μ' hθ _ hH]

end Matrix.CompleteSplitting

namespace Matrix.IsLagrangian

variable {L : Submodule E (n → E)} (hL : V.gram.IsLagrangian L)
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- The **zero term along a Lagrangian** `L` of `V`: the value at `0` in the Schrödinger model of
the complete splitting chosen for `L`, taken against the Haar probability measure, a form on
`𝒮(Hom(V, T))`. For a form `θ` invariant under the rational vectors of `Hom(V, T)` it is the
value at `0` of every complete splitting whose Lagrangian is `L`, for every right-invariant
probability measure (`Matrix.IsLagrangian.zeroTerm_eq_mixedValue_zero`). -/
def zeroTerm : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ :=
  (hL.chosenSplitting V.isHermitian_gram V.isUnit_gram).mixedValue T W
    (Measure.addHaarMeasure ⊤) θ 0

/-- The zero term along `L` is the value at `0` of the chosen splitting for the Haar probability
measure. -/
theorem zeroTerm_def :
    hL.zeroTerm T W θ = (hL.chosenSplitting V.isHermitian_gram V.isUnit_gram).mixedValue T W
      (Measure.addHaarMeasure ⊤) θ 0 :=
  (rfl)

variable {θ} in
/-- **The zero term along a Lagrangian does not depend on the splitting**: for a form `θ`
invariant under the rational vectors of `Hom(V, T)`, every complete splitting `P` of `V` whose
Lagrangian is `L` and every right-invariant probability measure `μ'`, the zero term along `L` is
the value at `0` in the model of `P`. -/
theorem zeroTerm_eq_mixedValue_zero (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    (P : CompleteSplitting V.gram q) (hP : P.lagrangian = L)
    (μ' : Measure (((n' × q → InfiniteAdeleRing E) × (n' × q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × q)).rationalVectors.range))
    [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant] :
    hL.zeroTerm T W θ = P.mixedValue T W μ' θ 0 := by
  have : IsProbabilityMeasure (Measure.addHaarMeasure ⊤ : Measure (((n' ×
      Fin (Module.finrank E L) → InfiniteAdeleRing E) × (n' × Fin (Module.finrank E L) → 𝔸ᶠ[E])) ⧸
        (FramedHermitianSpace.standard E (n' × Fin (Module.finrank E L))).rationalVectors.range)) :=
    ⟨Measure.addHaarMeasure_self⟩
  exact CompleteSplitting.mixedValue_zero_eq_of_lagrangian_eq T W _ _ hθ P
    (by rw [lagrangian_chosenSplitting, hP]) μ'

end Matrix.IsLagrangian
