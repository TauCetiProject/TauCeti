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
* the pairing formulas for the integrated representation and its vacuum projection
  `W.projReal s` that follow from the tensor factorization.

These are model identities for the space of data `𝒮(V)` of §3.4: they are not theta
functions. The theta objects of the source layer (the theta value and the entire
theta function of a datum) are deliberately not part of this file: in the source
they are defined through the theta functional of §3.6 and its quasi-periodicity law,
which are not yet available in this library, and defining them through evaluation at
the origin instead would make them degenerate (every positive-degree integrated
monomial coefficient would vanish). They belong with the layer that follows §3.6.

## Attribution

This file is the reproducing-model form of the splitting layer of the Weil
representation, following the source formalization ShortProof (lsernau/grh-lean at
commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
`src/Lib/Weil/MixedModel/RealTheta.lean`): the finite restriction of a datum, the
tensor factorization of the integrated real representation, and the pairing formulas
for it. In ShortProof the same file also carries the theta value and the entire theta
function of a datum, stated for functions on the space of data equipped with its
theta functional `θ(f) = θ(ϱ(·) f)` and its quasi-periodicity law; those inputs — the
theta functional on `𝒮(V)` and the quasi-periodicity of data — belong to an earlier
layer (§3.6) that is not yet available here, so the theta objects and the statements
that depend on them are not part of this file. What is proved here is exactly the
part of the layer that the reproducing-model reading supports on its own: the
tensor-factorization identities of the splitting.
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
vector measure `λ` (the product of the local Haar measures giving `Ôⁿ` mass one). -/
instance isVacuum_finiteDatum_finiteVectorMeasure :
    (W.finiteDatum n).IsVacuum (finiteVectorMeasure (𝓞 E) E n) (W.finiteVacuum n) :=
  W.isVacuum_finiteVacuum (by
    rw [coe_piIntegralAdeles]
    exact finiteVectorMeasure_integral (𝓞 E) E n)

/-- The finite restriction of a datum: the second tensor factor of `f : 𝒮(V)` in the
orthogonal-sum splitting of the space of data, i.e. the element `r f` of the finite
reproducing model characterized by `ϱ.integrated v f = v ⊗ₜ r f` for the integrated
real representation. -/
noncomputable def finiteRestriction (s : n → ℤˣ) :
    W.spaceOfData s →L[ℂ]
      ReproducingModel (W.finiteDatum n) (finiteVectorMeasure (𝓞 E) E n)
        (W.finiteVacuum n) :=
  ((W.adelicOrthogonalSum s).exists_restriction (μ := W.vacuumMeasure n)
    (μ₁ := Fock.measure (InfinitePlace E × n))
    (μ₂ := finiteVectorMeasure (𝓞 E) E n)).choose

theorem finiteRestriction_apply (s : n → ℤˣ) (f : W.spaceOfData s)
    (z : n → 𝔸ᶠ[E]) : W.finiteRestriction s f z = f (W.coordEquiv (0, z)) := by
  have h := ((W.adelicOrthogonalSum s).exists_restriction (μ := W.vacuumMeasure n)
    (μ₁ := Fock.measure (InfinitePlace E × n))
    (μ₂ := finiteVectorMeasure (𝓞 E) E n)).choose_spec.1 f z
  have he : (W.adelicOrthogonalSum s).equiv (0, z) = W.coordEquiv (0, z) := by
    rw [adelicOrthogonalSum_equiv]
  rw [he] at h
  exact h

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
      W.dataHeisenbergRep s (W.realVec y) f := by
    intro y
    rw [HeisenbergDatum.Representation.restrictLeft_apply, adelicOrthogonalSum_equiv,
      coordEquiv_apply, finCoord_apply, smul_zero, ← realVec_apply]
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

/-- An integrated datum that vanishes for every Fock vector has vanishing vacuum
projection: if `∫ v f = 0` for all `v`, then `P f = 0`. -/
theorem eq_zero_of_realIntegrated_eq_zero (s : n → ℤˣ) {f : W.spaceOfData s}
    (hf : ∀ v : FockSpace (blockSign (InfinitePlace E) s), W.realIntegrated s v f = 0) :
    W.projReal s f = 0 := by
  have h := innerSL_realIntegrated W s ReproducingModel.vacuum ReproducingModel.vacuum f f
  have h0 : ReproducingModel.innerSL (0 : W.spaceOfData s) 0 = 0 := by
    simp
  have hvac : ReproducingModel.innerSL (ReproducingModel.vacuum :
      FockSpace (blockSign (InfinitePlace E) s)) ReproducingModel.vacuum = 1 := by
    rw [ReproducingModel.innerSL_vacuum, ReproducingModel.vacuum_apply]
    simp [Fock.gaussian_apply]
  rw [hf, h0, hvac, one_mul] at h
  exact ReproducingModel.eq_zero_of_innerSL_self h.symm

end TauCeti.WeilData
