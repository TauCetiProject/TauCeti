/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Action
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Stages
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic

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
* `Matrix.IsLagrangian.zeroTerm_dataHeisenbergRep`: the zero term along `L` is invariant under
  `ϱ(Z ξᴴ J x)` when the columns of the rational matrix `ξ` lie in `L`.
* `TauCeti.IsotropicSplitting.zeroTerm_lagrangianEquiv`: for a splitting `D` of `V` over a space
  `V₀`, a form `θ` invariant under the rational vectors of `Hom(V, T)`, a theta functional `θ₀`
  for the rational vectors of `Hom(V₀, T)` and right-invariant probability measures, the zero term
  of `θ` along the Lagrangian through the frame `k` of `D` that corresponds to a Lagrangian `L₀` of
  `V₀` (`TauCeti.IsotropicSplitting.lagrangianEquiv`) is the zero term of `θ₀` along `L₀` taken
  after the zero term `𝒮(Hom(V, T)) → 𝒮(Hom(V₀, T))` of `D`.
* `Matrix.CompleteSplitting.mixedValue_zero_smul_pairWeilRep`: for a form `θ` invariant under the
  rational vectors of `Hom(V, T)`, a finite measure `μ'` and a rational isometry `γ` of `V`, the
  value at `0` in the model of `γ • P` at `ω_{a,b}(γ, 1) f` is the value at `0` in the model of
  `P` at `f`.
* `Matrix.IsLagrangian.zeroTerm_smul_pairWeilRep`: for a form `θ` invariant under the rational
  vectors of `Hom(V, T)`, the zero term along `γ L` at `ω_{a,b}(γ, 1) f` is the zero term along
  `L` at `f`.
* `Matrix.CompleteSplitting.hasSum_mixedValue`: for values `f[X]` taken with an invariant
  probability measure on the adelic quotient, `θ(f)` is the sum of the values `f[x_T⁻¹ ξ]` over the
  rational matrices `ξ`, with `x_T` the adelic frame of `T`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`, declarations
`New.SiegelWeil.mixedValue`, `New.SiegelWeil.Lagrangian.zeroTerm` and
`New.SiegelWeil.zeroTerm_lagrangian_eq_theta`. There the theta functionals and measures are the
canonical ones; here the form `θ` on `Hom(V, T)` and the measure of `mixedValue` are parameters,
`Hom(0, T)` is read through evaluation at its point, and the adelic matrix `X` is given by its
archimedean and finite components.

The zero terms along moved Lagrangians are adapted from `New.SiegelWeil.zeroTerm_isometrySplitting`
and `New.SiegelWeil.zeroTerm_lagrangian_isometrySplitting_comp` in the same file. There the core is
the standard space; here it is any framed hermitian space and the form on its maps is a parameter.

`Matrix.CompleteSplitting.hasSum_mixedValue` is a step of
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

variable {θ} in
/-- **The theta functional is the sum of the values at the rational matrices**:
`θ(f) = ∑_{ξ ∈ E^{n′ × p}} f[x_T⁻¹ ξ]`, with `x_T` the adelic frame of `T`, where the values
`f[X]` are taken with a right-invariant probability measure `μ` on the adelic quotient
`𝔸^{n′ × p} / E^{n′ × p}`. For the standard definite space `x_T = 1`. -/
theorem hasSum_mixedValue [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (f : W.spaceOfData (pairSigns s' s)) :
    HasSum (fun ξ : Matrix n' p E ↦ P.mixedValue T W μ θ
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f) (θ f) := by
  let ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((FramedHermitianSpace.standard E Empty).hom T).rationalVectors.range) :=
      Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_addHaarMeasure_top
  simpa only [mixedValue_def, ContinuousLinearMap.comp_apply] using
    (P.copy rfl gram_standard).hasSum_apply_homSlice T W μ hθ h₄ h₇
      (isThetaFunctional_evalCLM_zero ν₀) f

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

/-- With `K C = ξ`, the map `Z Cᴴ (Kᴴ J) x` is `Z ξᴴ J x`. -/
private theorem mul_conjTranspose_map_mul {E R : Type*} [Field E] [StarRing E]
    [CommRing R] (φ : E →+* R) {n n' p q : Type*} [Fintype n] [Fintype p] [Fintype q]
    {J : Matrix n n E} {ξ : Matrix n q E} {K : Matrix n p E} {C : Matrix p q E}
    (hKC : K * C = ξ) (Z : Matrix n' q R) (x : Matrix n n R) :
    Z * Cᴴ.map φ * ((Kᴴ * J).map φ * x) = Z * ((ξᴴ * J).map φ * x) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Cᴴ.map φ), ← Matrix.map_mul, ← Matrix.mul_assoc Cᴴ,
    ← conjTranspose_mul, hKC]

variable {θ} in
/-- **The zero term along `L` is invariant along `L`.** Let `θ` be invariant under the rational
vectors of `Hom(V, T)` and let the columns of a rational `n × q` matrix `ξ` lie in the Lagrangian
`L` of `V`. Then the zero term of `θ` along `L` is invariant under the Heisenberg operator
`ϱ(Z ξᴴ J x)` of the adelic map `Z ξᴴ J x`, for any adelic `n′ × q` matrix `Z`. -/
theorem zeroTerm_dataHeisenbergRep (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    {q : Type*} [Fintype q] {ξ : Matrix n q E} (hξ : ∀ j, (fun i ↦ ξ i j) ∈ L)
    (Z : Matrix n' q (InfiniteAdeleRing E) × Matrix n' q 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    hL.zeroTerm T W θ (W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n
          (Z.1 * ((ξᴴ * V.gram).map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
            Z.2 * ((ξᴴ * V.gram).map (algebraMap E _) * (V.frame.2 : Matrix n n _)))) f) =
      hL.zeroTerm T W θ f := by
  set P := hL.chosenSplitting V.isHermitian_gram V.isUnit_gram
  have hP : P.lagrangian = L := hL.lagrangian_chosenSplitting _ _
  -- The columns of `ξ` are combinations `K C` of the columns of the frame `K` of `P`.
  have hv (j : q) : ∃ v, P.k *ᵥ v = fun i ↦ ξ i j := by
    simpa [← hP, CompleteSplitting.lagrangian_def] using hξ j
  choose v hv using hv
  have hKC : P.k * of (fun r j ↦ v j r) = ξ := by
    ext i j; simp only [Matrix.mul_apply, of_apply]; exact congrFun (hv j) i
  obtain ⟨μ, hμ₁, hμ₂⟩ : ∃ μ : Measure (((n' × Fin (Module.finrank E L) → InfiniteAdeleRing E) ×
      (n' × Fin (Module.finrank E L) → 𝔸ᶠ[E])) ⧸
        (standard E (n' × Fin (Module.finrank E L))).rationalVectors.range),
      IsProbabilityMeasure μ ∧ μ.IsAddRightInvariant :=
    ⟨Measure.addHaarMeasure ⊤, ⟨Measure.addHaarMeasure_self⟩, inferInstance⟩
  -- The map `Z ξᴴ J x` is the vector `x⁻¹ k b` of the induced splitting at `Z Cᴴ`.
  have hvec := ((P.copy rfl gram_standard).homSource_kVec T
    (Z.1 * (of fun r j ↦ v j r)ᴴ.map (algebraMap E _),
      Z.2 * (of fun r j ↦ v j r)ᴴ.map (algebraMap E _)))
  simp only [IsotropicSplitting.lCoord_def, IsotropicSplitting.copy_k,
    mul_conjTranspose_map_mul _ hKC] at hvec
  rw [hL.zeroTerm_eq_mixedValue_zero T W hθ P hP μ,
    CompleteSplitting.mixedValue_zero_apply T W _ μ hθ,
    CompleteSplitting.mixedValue_zero_apply T W _ μ hθ, ← IsotropicSplitting.kMean_apply _ W μ hθ,
    ← IsotropicSplitting.kMean_apply _ W μ hθ, ← hvec,
    IsotropicSplitting.kMean_dataHeisenbergRep_kVec]

end Matrix.IsLagrangian

/-! ### Lagrangians through a frame and rational isometries -/

section LagrangianEquiv

variable {n₀ r : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype r] [DecidableEq r] {s₀ : n₀ → ℤˣ}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram r)
  (μ : Measure (((n' × r → InfiniteAdeleRing E) × (n' × r → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × r)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

namespace TauCeti.IsotropicSplitting

include h₄ h₇ hθ hθ₀ in
/-- **Zero terms along the Lagrangians through `k`.** For a form `θ` invariant under the rational
vectors of `Hom(V, T)`, a theta functional `θ₀` for the rational vectors of `Hom(V₀, T)`, and
right-invariant probability measures `μ` and `ν₀`, the zero term of `θ` along the Lagrangian of
`V` that corresponds to a Lagrangian `L₀` of the core is the zero term of `θ₀` along `L₀` taken
after the zero term `𝒮(Hom(V, T)) → 𝒮(Hom(V₀, T))` of the splitting induced by `D`. -/
theorem zeroTerm_lagrangianEquiv (L₀ : {L₀ : Submodule E (n₀ → E) // V₀.gram.IsLagrangian L₀})
    (f : W.spaceOfData (pairSigns s' s)) :
    (D.lagrangianEquiv L₀).property.1.zeroTerm T W θ f =
      L₀.property.zeroTerm T W θ₀ ((D.homSource T).zeroTerm W μ θ θ₀ f) := by
  set P₀ := L₀.property.chosenSplitting V₀.isHermitian_gram V₀.isUnit_gram
  let μ'' : Measure (((n' × (r ⊕ Fin (Module.finrank E L₀.val)) → InfiniteAdeleRing E) ×
      (n' × (r ⊕ Fin (Module.finrank E L₀.val)) → 𝔸ᶠ[E])) ⧸ (FramedHermitianSpace.standard E
        (n' × (r ⊕ Fin (Module.finrank E L₀.val)))).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  let μ' : Measure (((n' × Fin (Module.finrank E L₀.val) → InfiniteAdeleRing E) ×
      (n' × Fin (Module.finrank E L₀.val) → 𝔸ᶠ[E])) ⧸ (FramedHermitianSpace.standard E
        (n' × Fin (Module.finrank E L₀.val))).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  let ν₁ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
      ((FramedHermitianSpace.standard E Empty).hom T).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have hP : CompleteSplitting.lagrangian (D.comp P₀) = (D.lagrangianEquiv L₀).val := by
    rw [lagrangian_comp, coe_lagrangianEquiv_apply, IsLagrangian.lagrangian_chosenSplitting]
  rw [(D.lagrangianEquiv L₀).property.1.zeroTerm_eq_mixedValue_zero T W hθ (D.comp P₀) hP μ'',
    IsLagrangian.zeroTerm_def, CompleteSplitting.mixedValue_def,
    CompleteSplitting.mixedValue_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, homSlice_zero, homSlice_zero]
  have hcomp : (D.comp P₀).copy rfl gram_standard = D.comp (P₀.copy rfl gram_standard) :=
    IsotropicSplitting.ext (by simp) (by simp) (by simp)
  rw [hcomp, zeroTerm_homSource_comp D T W μ μ' h₄ h₇ hθ hθ₀ _ μ''
    (isThetaFunctional_evalCLM_zero ν₁), ContinuousLinearMap.comp_apply]

end TauCeti.IsotropicSplitting

namespace Matrix.CompleteSplitting

variable (P : CompleteSplitting V.gram p) (γ : unitaryGroupOf V.gram)
  (a b : TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicCharacters E)
  (μ' : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [IsFiniteMeasure μ']

include hθ in
/-- **Values at `0` under rational isometries.** For a form `θ` invariant under the rational vectors
of `Hom(V, T)` and a finite measure `μ'`, the value at `0` in the model of the complete splitting
moved by a rational isometry `γ` of `V`, at `ω_{a,b}(γ, 1) f`, is the value at `0` in the model of
`P` at `f`. -/
theorem mixedValue_zero_smul_pairWeilRep (f : W.spaceOfData (pairSigns s' s)) :
    (γ • P).mixedValue T W μ' θ 0 (W.pairWeilRep s s' a b h₄ h₇ (V.rationalEmbedding γ, 1) f) =
      P.mixedValue T W μ' θ 0 f := by
  have hcopy : (γ • P).copy rfl gram_standard = γ • P.copy rfl gram_standard :=
    IsotropicSplitting.ext (by simp) (by simp) (by simp)
  rw [mixedValue_zero_apply T W _ μ' hθ, mixedValue_zero_apply T W _ μ' hθ, hcopy]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only
  rw [WeilData.apply_dataHeisenbergRep_pairWeilRep_of_mem_rationalPoints W hθ
      (V.rationalEmbedding_mem_rationalPoints γ) (one_mem _),
    IsotropicSplitting.smul_homSource_kVec, inv_smul_smul]

end Matrix.CompleteSplitting

namespace Matrix.IsLagrangian

variable {L : Submodule E (n → E)} (hL : V.gram.IsLagrangian L) (γ : unitaryGroupOf V.gram)
  (a b : TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicCharacters E)

include hθ in
/-- **Zero terms under rational isometries.** For a form `θ` invariant under the rational vectors
of `Hom(V, T)`, the zero term along the Lagrangian `γ L`, at `ω_{a,b}(γ, 1) f`, is the zero term
along `L` at `f`, for a rational isometry `γ` of `V`. -/
theorem zeroTerm_smul_pairWeilRep (f : W.spaceOfData (pairSigns s' s)) :
    (hL.smul γ).zeroTerm T W θ (W.pairWeilRep s s' a b h₄ h₇ (V.rationalEmbedding γ, 1) f) =
      hL.zeroTerm T W θ f := by
  set P := hL.chosenSplitting V.isHermitian_gram V.isUnit_gram
  rw [(hL.smul γ).zeroTerm_eq_mixedValue_zero T W hθ (γ • P)
      (by rw [CompleteSplitting.lagrangian_smul, lagrangian_chosenSplitting])
      (Measure.addHaarMeasure ⊤),
    P.mixedValue_zero_smul_pairWeilRep T W h₄ h₇ hθ γ a b, zeroTerm_def]

end Matrix.IsLagrangian

end LagrangianEquiv
