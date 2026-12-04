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

/-- The finite vacuum is a vacuum for the finite datum with respect to the finite
vector measure `λ` (the product of the local Haar measures giving `Ôⁿ` mass one).
The same instance for the unfolded product measure is
`TauCeti.WeilData.isVacuum_finiteVacuum_pi`; it does not apply here, since
`finiteVectorMeasure` is not unfolded by instance resolution, so the mass-one
computation is repeated for the folded measure. -/
instance isVacuum_finiteDatum_finiteVectorMeasure :
    (W.finiteDatum n).IsVacuum (finiteVectorMeasure (𝓞 E) E n) (W.finiteVacuum n) :=
  W.isVacuum_finiteVacuum (by
    rw [coe_piIntegralAdeles]
    exact finiteVectorMeasure_integral (𝓞 E) E n)

/-- The finite restriction of a datum: the second tensor factor of `f : 𝒮(V)` in the
orthogonal-sum splitting of the space of data, i.e. the element `r f` of the finite
reproducing model characterized by `v ⊗ f = v ⊗ₜ r f` for every Fock vector `v`, where
`v ⊗ f` is the real insertion and `⊗ₜ` is the tensor product of the splitting. -/
noncomputable def finiteRestriction (s : n → ℤˣ) :
    W.spaceOfData s →L[ℂ]
      ReproducingModel (W.finiteDatum n) (finiteVectorMeasure (𝓞 E) E n)
        (W.finiteVacuum n) :=
  ((W.adelicOrthogonalSum s).exists_restriction (μ := W.vacuumMeasure n)
    (μ₁ := Fock.measure (InfinitePlace E × n))
    (μ₂ := finiteVectorMeasure (𝓞 E) E n)).choose

/-- The finite restriction of a datum, evaluated at a finite adelic vector `z`, is the
value of the datum at the adelic vector with real coordinate `0` and finite coordinate
`z`: `(r f)(z) = f(0, z)` in the real and finite coordinates. -/
@[simp]
theorem finiteRestriction_apply (s : n → ℤˣ) (f : W.spaceOfData s)
    (z : n → 𝔸ᶠ[E]) : W.finiteRestriction s f z = f (W.coordEquiv (0, z)) := by
  have h := ((W.adelicOrthogonalSum s).exists_restriction (μ := W.vacuumMeasure n)
    (μ₁ := Fock.measure (InfinitePlace E × n))
    (μ₂ := finiteVectorMeasure (𝓞 E) E n)).choose_spec.1 f z
  have he : (W.adelicOrthogonalSum s).equiv (0, z) = W.coordEquiv (0, z) := by
    rw [adelicOrthogonalSum_equiv]
  rw [he] at h
  exact h

/-- Restricting the Heisenberg representation of the space of data to the real summand
of the orthogonal-sum splitting acts along the real vectors: the restriction at a real
coordinate `y` is the Heisenberg operator at `realVec y`. -/
theorem restrictLeft_adelicOrthogonalSum_apply (s : n → ℤˣ)
    (y : InfinitePlace E × n → ℂ) (f : W.spaceOfData s) :
    ((W.dataHeisenbergRep s).restrictLeft (W.adelicOrthogonalSum s)) y f =
      W.dataHeisenbergRep s (W.realVec y) f := by
  rw [HeisenbergDatum.Representation.restrictLeft_apply, adelicOrthogonalSum_equiv,
    coordEquiv_apply, finCoord_apply, smul_zero, ← realVec_apply]

/-- The integrated real representation of a datum is the tensor product of the Fock
vector with the finite restriction of the datum. -/
theorem realIntegrated_eq_tmul (s : n → ℤˣ)
    (v : FockSpace (blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    W.realIntegrated s v f =
      (W.adelicOrthogonalSum s).tmul (W.vacuumMeasure n) v (W.finiteRestriction s f) := by
  have hpt : ∀ y, (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)) y f =
      W.dataHeisenbergRep s (W.realVec y) f := by
    intro y
    ext x
    rw [HeisenbergDatum.Representation.restrictLeft_apply, W.dataHeisenbergRep_apply,
      ReproducingModel.heisenbergRep_apply, adelicOrthogonalSum_equiv, coordEquiv_apply,
      finCoord_apply, smul_zero, ← realVec_apply]
  have h : (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)).integrated
        (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)) v f =
      (W.adelicOrthogonalSum s).tmul (W.vacuumMeasure n) v (W.finiteRestriction s f) :=
    (W.adelicOrthogonalSum s).exists_restriction.choose_spec.2 v f
  rw [← h, W.realIntegrated_apply, HeisenbergDatum.Representation.integrated_apply]
  exact integral_congr_ae (.of_forall fun y ↦ by simp only [hpt])

/-- The vacuum projection of a datum is the tensor product of the Fock vacuum with the
finite restriction of the datum. -/
theorem projReal_eq_tmul (s : n → ℤˣ) (f : W.spaceOfData s) :
    W.projReal s f =
      (W.adelicOrthogonalSum s).tmul (W.vacuumMeasure n)
        (ReproducingModel.vacuum : FockSpace (blockSign (InfinitePlace E) s))
        (W.finiteRestriction s f) := by
  rw [projReal_apply, realIntegrated_eq_tmul]

/-- Bounded operators commute with the integrated real representation, at the cost of
replacing the real embedding by the integrated action along real vectors. -/
theorem map_realIntegrated_eq_integral_realVec (s : n → ℤˣ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (v : FockSpace (blockSign (InfinitePlace E) s)) (f : W.spaceOfData s)
    (T : W.spaceOfData s →L[ℂ] X) :
    T (W.realIntegrated s v f) =
      ∫ y, v y • T (W.dataHeisenbergRep s (W.realVec y) f)
        ∂(Fock.measure (InfinitePlace E × n)) := by
  have hpt : ∀ y, ((W.dataHeisenbergRep s).restrictLeft (W.adelicOrthogonalSum s)) y f =
      W.dataHeisenbergRep s (W.realVec y) f :=
    fun y ↦ W.restrictLeft_adelicOrthogonalSum_apply s y f
  have h := ((W.dataHeisenbergRep s).restrictLeft (W.adelicOrthogonalSum s)).map_integrated
    (μ := Fock.measure (InfinitePlace E × n)) (e := Fock.gaussian (InfinitePlace E × n)) T v f
  simp only [hpt] at h
  rw [← h]
  congr 1
  rw [W.realIntegrated_apply, HeisenbergDatum.Representation.integrated_apply]
  exact integral_congr_ae (.of_forall fun y ↦ by simp only [hpt])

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
