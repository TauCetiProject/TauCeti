/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.Analysis.HeisenbergModel.OrthogonalSum
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor

/-!
# The finite restriction and tensor factorization of a datum

For a Weil datum `W` and a sign vector `s`, the space of data `𝒮(V) = W.spaceOfData s`
splits, through the orthogonal-sum decomposition of the adelic Heisenberg datum, as a
tensor product of the Fock model at the real places and the reproducing model of the
finite datum. This file records the tensor-factorization (reproducing-model)
identities that splitting gives on the *real* side:

* the finite restriction `W.finiteRestriction s : 𝒮(V) →L[ℂ] 𝒮_f`, the second tensor
  factor of a datum, characterized by
  `W.realIntegrated s v f = v ⊗ₜ W.finiteRestriction s f`;
* the pairing formulas for the real insertion `v ⊗ f = W.realIntegrated s v f` and its
  vacuum projection `pr_∞ f = W.projReal s f` that follow from the tensor factorization.

## Attribution

This file is the reproducing-model form of the splitting layer of the Weil
representation, following the source formalization ShortProof (lsernau/grh-lean at
commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
`src/Lib/Weil/MixedModel/RealTheta.lean`): the finite restriction of a datum, the
tensor factorization of the integrated real representation, and the pairing formulas
for it.
-/

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open NumberField.InfinitePlace.Completion MeasureTheory Measure Matrix
open TauCeti.GlobalNumberFields
open TauCeti.HeisenbergDatum TauCeti.Fock
open scoped NumberField NumberField.AdeleRing Real ComplexConjugate

public section

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq (InfinitePlace E)]

/-- The finite restriction of a datum: the second tensor factor of `f : 𝒮(V)` in the
orthogonal-sum splitting of the space of data, i.e. the element `r f` of the finite
reproducing model characterized by `v ⊗ f = v ⊗ₜ r f` for every Fock vector `v`, where
`v ⊗ f` is the real insertion and `⊗ₜ` is the tensor product of the splitting. -/
noncomputable def finiteRestriction (s : n → ℤˣ) :
    W.spaceOfData s →L[ℂ]
      ReproducingModel (W.finiteDatum n) (finiteVectorMeasure (𝓞 E) E n)
        (W.finiteVacuum n) :=
  (W.adelicOrthogonalSum s).restriction (μ := W.vacuumMeasure n)
    (μ₁ := Fock.measure (InfinitePlace E × n))
    (μ₂ := finiteVectorMeasure (𝓞 E) E n)

/-- The finite restriction of a datum, evaluated at a finite adelic vector `z`, is the
value of the datum at the adelic vector with real coordinate `0` and finite coordinate
`z`: `(r f)(z) = f(0, z)` in the real and finite coordinates. -/
@[simp]
theorem finiteRestriction_apply (s : n → ℤˣ) (f : W.spaceOfData s)
    (z : n → 𝔸ᶠ[E]) : W.finiteRestriction s f z = f (W.coordEquiv (0, z)) := by
  have h := (W.adelicOrthogonalSum s).restriction_apply (μ := W.vacuumMeasure n)
    (μ₁ := Fock.measure (InfinitePlace E × n))
    (μ₂ := finiteVectorMeasure (𝓞 E) E n) f z
  rw [adelicOrthogonalSum_equiv] at h
  exact h

/-- Restricting the Heisenberg representation of the space of data to the real summand
of the orthogonal-sum splitting acts along the real vectors: the restriction at a real
coordinate `y` is the Heisenberg operator at `realVec y`. -/
@[simp]
theorem restrictLeft_adelicOrthogonalSum_apply (s : n → ℤˣ)
    (y : InfinitePlace E × n → ℂ) (f : W.spaceOfData s) :
    ((W.dataHeisenbergRep s).restrictLeft (W.adelicOrthogonalSum s)) y f =
      W.dataHeisenbergRep s (W.realVec y) f := by
  rw [HeisenbergDatum.Representation.restrictLeft_apply, adelicOrthogonalSum_equiv,
    coordEquiv_apply, finCoord_apply, smul_zero, ← realVec_apply]

/-- Restricting the Heisenberg representation of the reproducing model of the space of
data to the real summand of the orthogonal-sum splitting acts along the real vectors:
the restriction at a real coordinate `y` is the Heisenberg operator at `realVec y`. This
is the form of `TauCeti.WeilData.restrictLeft_adelicOrthogonalSum_apply` for the
reproducing model's own Heisenberg representation, the representation the orthogonal
sum's restriction API is stated for. -/
theorem heisenbergRep_restrictLeft_adelicOrthogonalSum_apply (s : n → ℤˣ)
    (y : InfinitePlace E × n → ℂ) (f : W.spaceOfData s) :
    (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)) y f =
      W.dataHeisenbergRep s (W.realVec y) f := by
  ext x
  rw [HeisenbergDatum.Representation.restrictLeft_apply, W.dataHeisenbergRep_apply,
    ReproducingModel.heisenbergRep_apply, adelicOrthogonalSum_equiv, coordEquiv_apply,
    finCoord_apply, smul_zero, ← realVec_apply]

/-- The real insertion is the integrated action, along the real summand of the
orthogonal-sum splitting, of the reproducing model's Heisenberg representation:
`v ⊗ f = ∫ v(y) · ϱ (φ (y, 0)) f dμ_∞(y)`. -/
theorem realIntegrated_eq_restrictLeft_integrated (s : n → ℤˣ)
    (v : FockSpace (blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    W.realIntegrated s v f =
      (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)).integrated
        (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)) v f := by
  rw [W.realIntegrated_apply, HeisenbergDatum.Representation.integrated_apply]
  exact integral_congr_ae (.of_forall fun y ↦ by
    simp only [W.heisenbergRep_restrictLeft_adelicOrthogonalSum_apply])

/-- The integrated real representation of a datum is the tensor product of the Fock
vector with the finite restriction of the datum. -/
theorem realIntegrated_eq_tmul (s : n → ℤˣ)
    (v : FockSpace (blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    W.realIntegrated s v f =
      (W.adelicOrthogonalSum s).tmul (W.vacuumMeasure n) v (W.finiteRestriction s f) := by
  have h : (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)).integrated
        (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)) v f =
      (W.adelicOrthogonalSum s).tmul (W.vacuumMeasure n) v (W.finiteRestriction s f) :=
    (W.adelicOrthogonalSum s).integrated_eq_tmul_restriction (μ := W.vacuumMeasure n)
      (μ₁ := Fock.measure (InfinitePlace E × n))
      (μ₂ := finiteVectorMeasure (𝓞 E) E n) v f
  exact (W.realIntegrated_eq_restrictLeft_integrated s v f).trans h

/-- The vacuum projection of a datum is the tensor product of the Fock vacuum with the
finite restriction of the datum. -/
theorem projReal_eq_tmul (s : n → ℤˣ) (f : W.spaceOfData s) :
    W.projReal s f =
      (W.adelicOrthogonalSum s).tmul (W.vacuumMeasure n)
        (ReproducingModel.vacuum : FockSpace (blockSign (InfinitePlace E) s))
        (W.finiteRestriction s f) := by
  rw [projReal_apply, realIntegrated_eq_tmul]

/-- Applying a bounded operator `T` to the real insertion `v ⊗ f` gives the integral
along the real vectors of the operator applied to the Heisenberg translates of `f`:
`T (v ⊗ f) = ∫ y, v y • T (ϱ (realVec y) f) dμ_∞(y)`, where `ϱ` is the Heisenberg
representation of the space of data. -/
theorem map_realIntegrated_eq_integral_realVec (s : n → ℤˣ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (v : FockSpace (blockSign (InfinitePlace E) s)) (f : W.spaceOfData s)
    (T : W.spaceOfData s →L[ℂ] X) :
    T (W.realIntegrated s v f) =
      ∫ y, v y • T (W.dataHeisenbergRep s (W.realVec y) f)
        ∂(Fock.measure (InfinitePlace E × n)) := by
  have h := (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)).map_integrated
    (μ := Fock.measure (InfinitePlace E × n)) (e := Fock.gaussian (InfinitePlace E × n)) T v f
  simp only [W.heisenbergRep_restrictLeft_adelicOrthogonalSum_apply] at h
  rw [W.realIntegrated_eq_restrictLeft_integrated]
  exact h

/-- The inner product of two integrated data factors through the vacuum projection:
`⟪∫v f, ∫w f'⟫ = ⟪v, w⟫ · ⟪P f, P f'⟫`. -/
theorem innerSL_realIntegrated (s : n → ℤˣ)
    (v w : FockSpace (blockSign (InfinitePlace E) s))
    (f f' : W.spaceOfData s) :
    ReproducingModel.innerSL (W.realIntegrated s v f) (W.realIntegrated s w f') =
      ReproducingModel.innerSL v w *
        ReproducingModel.innerSL (W.projReal s f) (W.projReal s f') := by
  have hvac : ReproducingModel.innerSL (ReproducingModel.vacuum :
      FockSpace (blockSign (InfinitePlace E) s)) ReproducingModel.vacuum = 1 := by
    rw [ReproducingModel.innerSL_vacuum, ReproducingModel.vacuum_apply]
    simp [Fock.gaussian_apply]
  rw [realIntegrated_eq_tmul, realIntegrated_eq_tmul,
    (W.adelicOrthogonalSum s).innerSL_tmul, projReal_eq_tmul, projReal_eq_tmul,
    (W.adelicOrthogonalSum s).innerSL_tmul, hvac, one_mul]

/-- The real insertion detects the Fock factor away from the kernel of the real
projection: if `pr_∞ f ≠ 0` and `v ⊗ f = 0`, then `v = 0`. -/
theorem eq_zero_of_realIntegrated_eq_zero (s : n → ℤˣ)
    {v : FockSpace (blockSign (InfinitePlace E) s)} {f : W.spaceOfData s}
    (hf : W.projReal s f ≠ 0) (h : W.realIntegrated s v f = 0) : v = 0 := by
  have hpf : ReproducingModel.innerSL (W.projReal s f) (W.projReal s f) ≠ 0 :=
    fun hh ↦ hf (ReproducingModel.eq_zero_of_innerSL_self hh)
  have hvv : ReproducingModel.innerSL v v = 0 := by
    have h2 := W.innerSL_realIntegrated s v v f f
    rw [h] at h2
    have h00 : ReproducingModel.innerSL (0 : W.spaceOfData s) (0 : W.spaceOfData s) = 0 := by
      simp
    rw [h00] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_right hpf
  exact ReproducingModel.eq_zero_of_innerSL_self hvv

end TauCeti.WeilData
