/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Zero terms along Lagrangians

Let `V` be a framed hermitian space of signs `s` on `n` over a CM field `E` and `T` a framed
hermitian space of signs `s′` on `n′`. A complete splitting `P` of the Gram matrix of `V`
(`Matrix.CompleteSplitting`) is a splitting of `V` over the standard space of rank zero, so the
matrix slices `f ↦ f[X]` of `Hom(V, T)` (`TauCeti.IsotropicSplitting.homSlice`) take values in the
data of the rank-zero space `Hom(0, T)`, functions on a point. Evaluating there gives the value
`f[X](0)` of `f` at `X` in the Schrödinger model of `P`. For a finite measure `μ` and a form `θ`
invariant under the rational vectors of `Hom(V, T)`, the value at `X = 0` is the mean
`∫ θ(ϱ(x⁻¹ k b) f) dμ(b)` along the frame `k` of the induced splitting of `Hom(V, T)`.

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
  translate `ϱ(X kCoord x) f`.
* `Matrix.CompleteSplitting.isThetaFunctional_evalCLM_zero`: in rank zero, evaluation at the
  point is a theta functional of `Hom(0, T)`.
* `Matrix.CompleteSplitting.mixedValue_zero_apply`: the value at `0` is the mean along `k`.
* `Matrix.CompleteSplitting.mixedValue_zero_eq_of_lagrangian_eq`: complete splittings with the
  same Lagrangian have the same value at `0`.
* `Matrix.IsLagrangian.zeroTerm_eq_mixedValue_zero`: the zero term along `L` is the value at `0`
  of every complete splitting whose Lagrangian is `L`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`, declarations
`New.SiegelWeil.mixedValue`, `New.SiegelWeil.Lagrangian.zeroTerm` and
`New.SiegelWeil.zeroTerm_lagrangian_eq_theta`. There the theta functionals and measures are the
canonical ones; here the form `θ` on `Hom(V, T)` and the measure of `mixedValue` are parameters,
`Hom(0, T)` is read through evaluation at its point, and the adelic matrix `X` is given by its
archimedean and finite components.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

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

/-- The value at `X` is the value at `0` of the translate `ϱ(X kCoord x) f`. -/
theorem mixedValue_apply (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    P.mixedValue T W μ θ X f = P.mixedValue T W μ θ 0 (W.dataHeisenbergRep (pairSigns s' s)
      (adelicUncurry E n' n (X.1 * (P.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        X.2 * (P.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _)))) f) := by
  rw [mixedValue_def, mixedValue_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, IsotropicSplitting.homSlice_apply,
    IsotropicSplitting.homSlice_zero, IsotropicSplitting.copy_kCoord]

omit P in
/-- In rank zero, evaluation at the point is a theta functional of `Hom(0, T)` for every
probability measure. -/
theorem isThetaFunctional_evalCLM_zero
    (ν : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
      ((standard E Empty).hom T).rationalVectors.range)) [IsProbabilityMeasure ν] :
    IsThetaFunctional ((standard E Empty).hom T).rationalVectors ν
      (evalCLM 0 : W.spaceOfData (pairSigns s' (1 : Empty → ℤˣ)) →L[ℂ] ℂ) where
  isLatticeInvariant := isLatticeInvariant_iff.2 fun γ v ↦ by
    rw [Subsingleton.elim (((standard E Empty).hom T).rationalVectors γ) 0,
      HeisenbergDatum.Representation.zero_apply]
  integral_norm_sq_eq_one := by
    simp only [Subsingleton.elim (Quotient.out _) (0 : (n' × Empty → InfiniteAdeleRing E) ×
      (n' × Empty → 𝔸ᶠ[E])), HeisenbergDatum.Representation.zero_apply, evalCLM_apply,
      vacuum_apply, (W.isVacuum_adelicVacuum (1 : n' × Empty → ℤˣ)).apply_zero, norm_one,
      one_pow, integral_const, probReal_univ, one_smul]

variable [IsFiniteMeasure μ] {θ} (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)

include hθ in
/-- In rank zero the zero term exists: `f ↦ ℓ(f) · vac`, for the mean `ℓ` along `k`, has its theta
values for the evaluation at the point. -/
private theorem exists_hasZeroTermValues :
    ∃ L, ((P.copy rfl gram_standard).homSource T).HasZeroTermValues W μ θ (evalCLM 0) L := by
  refine ⟨(((P.copy rfl gram_standard).homSource T).kMean W μ hθ).smulRight vacuum,
    (IsotropicSplitting.hasZeroTermValues_iff _ _ _).2 fun f y ↦ ?_⟩
  simp only [Subsingleton.elim y 0, map_zero, zero_add, HeisenbergDatum.Representation.zero_apply,
    ContinuousLinearMap.smulRight_apply, map_smul, evalCLM_apply, vacuum_apply,
    (W.isVacuum_adelicVacuum (1 : n' × Empty → ℤˣ)).apply_zero, smul_eq_mul, mul_one,
    IsotropicSplitting.kMean_apply]

include hθ in
/-- **The value at `0` is the mean along `k`**: for a finite measure `μ` and a form `θ` invariant
under the rational vectors of `Hom(V, T)`, the value of `f` at `0` is `∫ θ(ϱ(x⁻¹ k b) f) dμ(b)`,
the integral running over `b ∈ 𝔸^{n′ × p} / E^{n′ × p}` and `k` being the frame of the induced
splitting of `Hom(V, T)`. -/
theorem mixedValue_zero_apply (f : W.spaceOfData (pairSigns s' s)) :
    P.mixedValue T W μ θ 0 f = ∫ r, θ (W.dataHeisenbergRep (pairSigns s' s)
      (((P.copy rfl gram_standard).homSource T).kVec (Quotient.out r)) f) ∂μ := by
  have h := ((P.copy rfl gram_standard).homSource T).apply_dataHeisenbergRep_zeroTerm_of_exists
    W μ (P.exists_hasZeroTermValues T W μ hθ) f 0
  simp only [HeisenbergDatum.Representation.zero_apply, map_zero, zero_add] at h
  rwa [← IsotropicSplitting.homSlice_zero, ← ContinuousLinearMap.comp_apply, ← mixedValue_def] at h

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
  -- The frame `k` of `P` spans the Lagrangian of `P'`, the orthogonal of its frame `k`.
  have hk : P'.lCoord * P.k = 0 := by
    rw [mul_eq_zero_iff_range_mulVecLin_le_ker, IsotropicSplitting.lCoord_def,
      ← orthogonalBilin_range_mulVecLin, ← P.lagrangian_def, ← P'.lagrangian_def, h]
    exact (isLagrangian_def.1 P'.isLagrangian_lagrangian).ge
  ext1 f
  rw [P.mixedValue_zero_apply T W μ hθ, P'.mixedValue_zero_apply T W μ' hθ]
  -- The induced frames are `1 ⊗ kᵀ` and `J_T⁻¹ ⊗ lCoord′ᵀ`, orthogonal by `hk`.
  simpa using (((P.copy rfl gram_standard).homSource T)
    |>.integral_apply_dataHeisenbergRep_coreVec_add_kVec_eq_of_ι_eq W μ μ' hθ f 0
      (D' := (P'.copy rfl gram_standard).homSource T) (Subsingleton.elim _ _) (by
        rw [← IsotropicSplitting.lCoord_def, IsotropicSplitting.homSource_lCoord,
          IsotropicSplitting.homSource_k, IsotropicSplitting.copy_k,
          IsotropicSplitting.copy_lCoord, ← mul_kronecker_mul, ← transpose_mul, hk,
          transpose_zero, kronecker_zero])).symm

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
