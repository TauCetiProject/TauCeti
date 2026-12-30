/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.RealSpectralPVM
public import TauCeti.Analysis.VonNeumannAlgebra.Lattice
public import TauCeti.Analysis.VonNeumannAlgebra.NormalState
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Orthomodular
public import TauCeti.Order.Orthomodular.Probability
import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.InnerProductSpace.Projection.Diagonal
import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional.CompletelyAdditive
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Questions in the Hilbert-space quantum model

For a bounded self-adjoint operator `Q` on a complex Hilbert space `H`, pairing its real spectral
projection-valued measure `Q.realSpectralPVM hQ` with a unit vector `ξ` gives the vector outcome
law `Q.vectorOutcomeLaw hQ ξ`, and pairing its induced orthomodular Borel measure
`TauCeti.ProjValMeasure.toOrthomodularBorelMeasure` with a normal state
`ω : (⊤ : VonNeumannAlgebra H).NormalState` gives the normal outcome law `Q.normalOutcomeLaw hQ ω`.

More generally, every normal state `ω : M.NormalState` on a concrete von Neumann algebra `M`
induces an `OrthomodularProbability M.Projection` via
`VonNeumannAlgebra.NormalState.toOrthomodularProbability`.

The main results characterize orthogonal projections as precisely those self-adjoint operators
whose outcome law is supported on `{0, 1}` in every unit-vector state
(`ContinuousLinearMap.isStarProjection_iff_forall_vectorOutcomeLaw_pair_zero_one`), or
equivalently in every normal state
(`ContinuousLinearMap.isStarProjection_iff_forall_normalOutcomeLaw_pair_zero_one`), using the
forward support lemma `ContinuousLinearMap.normalOutcomeLaw_pair_zero_one_of_isStarProjection`.

We also record the two counterexamples showing that the logically incomparable predicate "every
Borel set has probability `0` or `1` in every normal state" is not the projection criterion:

* on `EuclideanSpace ℂ ι`, the projection onto any subspace `U` assigns probability
  `finrank ℂ U / card ι` to `{1}` in `VonNeumannAlgebra.NormalState.maximallyMixed ⊤`
  (`Submodule.normalOutcomeLaw_starProjection_maximallyMixed`), specializing on `ℂ²` to a
  coordinate rank-one projection with probability `1 / 2`
  (`TauCeti.normalOutcomeLaw_starProjection_span_single_fin2_maximallyMixed`,
  giving `TauCeti.exists_isStarProjection_normalOutcomeLaw_not_mem_zero_one`);
* on any nontrivial Hilbert space, `2 • 1` is not a projection yet assigns probability `0` or `1`
  to every Borel set in every normal state
  (`TauCeti.exists_two_smul_one_not_isStarProjection_and_normalOutcomeLaw_mem_zero_one`),
  derived from the general scalar law `ContinuousLinearMap.normalOutcomeLaw_smul_one`.

## References

* G. W. Mackey, *Mathematical Foundations of Quantum Mechanics*, W. A. Benjamin, 1963.
* V. S. Varadarajan, *Geometry of Quantum Theory*, 2nd ed., Springer, 1985.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexOrder

universe u

namespace VonNeumannAlgebra.NormalState

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- Bundle evaluation of a normal state `ω` on projections of a concrete von Neumann algebra `M`
as a countably additive probability on `M.Projection`. -/
noncomputable def toOrthomodularProbability (ω : M.NormalState) :
    TauCeti.OrthomodularProbability M.Projection where
  toFun p := ENNReal.ofReal (ω p.toNonneg).re
  map_bot' := by
    rw [VonNeumannAlgebra.Projection.toNonneg_bot, Nonneg.coe_zero, map_zero]
    simp
  map_top' := by
    rw [VonNeumannAlgebra.Projection.toNonneg_top, Nonneg.coe_one, ω.map_one]
    simp
  hasSum_of_pairwise_isOrtho' q hq s hs := by
    have hortho : Pairwise fun i j ↦ ((q i : H →L[ℂ] H) * q j) = 0 := fun _ _ hij ↦
      VonNeumannAlgebra.Projection.le_compl_iff_mul_eq_zero.1 (TauCeti.isOrtho_def.1 (hq hij))
    have hs_eq : s = ⨆ n, q n := hs.unique isLUB_iSup
    subst hs_eq
    have hre : HasSum (fun n ↦ (ω (q n).toNonneg).re)
        (ω (⨆ n, q n : M.Projection).toNonneg).re := by
      simpa only [VonNeumannAlgebra.Projection.coe_toNonneg_val,
        NormalState.toLinearMap_apply] using
        Complex.hasSum_re (ω.isNormal_toLinearMap.hasSum_iSup hortho)
    have hnn (n : ℕ) : 0 ≤ (ω (q n).toNonneg).re :=
      ω.map_re_nonneg (q n).toNonneg.val_nonneg
    refine CompleteLattice.summable.hasSum_iff.2 ?_
    rw [← hre.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hre.summable]

@[simp]
theorem toOrthomodularProbability_apply (ω : M.NormalState) (p : M.Projection) :
    ω.toOrthomodularProbability p = ENNReal.ofReal (ω p.toNonneg).re :=
  (rfl)

end VonNeumannAlgebra.NormalState

namespace TauCeti.ProjValMeasure

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def projOfMeasurable (P : ProjValMeasure ℝ H)
    (E : Set ℝ) (hE : MeasurableSet E) : (⊤ : VonNeumannAlgebra H).Projection :=
  ⟨P.proj E hE, P.isStarProjection_proj E hE, VonNeumannAlgebra.mem_top⟩

private theorem coe_projOfMeasurable (P : ProjValMeasure ℝ H)
    (E : Set ℝ) (hE : MeasurableSet E) :
    ((projOfMeasurable P E hE : (⊤ : VonNeumannAlgebra H).Projection) : H →L[ℂ] H) =
      P.proj E hE :=
  (rfl)

private theorem projOfMeasurable_iUnion (P : ProjValMeasure ℝ H)
    (E : ℕ → Set ℝ) (hE : ∀ n, MeasurableSet (E n))
    (hdisj : Pairwise (Function.onFun Disjoint E)) :
    projOfMeasurable P (⋃ n, E n) (MeasurableSet.iUnion hE) =
      ⨆ n, projOfMeasurable P (E n) (hE n) := by
  have hortho : Pairwise fun i j ↦
      ((projOfMeasurable P (E i) (hE i) : H →L[ℂ] H) *
        projOfMeasurable P (E j) (hE j)) = 0 := fun i j hij ↦ by
    simp only [coe_projOfMeasurable]
    exact P.proj_mul_eq_zero_of_disjoint (hE i) (hE j) (hdisj hij)
  refine VonNeumannAlgebra.Projection.ext (ContinuousLinearMap.ext fun ξ ↦
    ext_inner_left ℂ fun η ↦ ?_)
  have h1 := (P.hasSum_proj_of_pairwise_disjoint hE hdisj ξ).mapL (innerSL ℂ η)
  have h2 := (VonNeumannAlgebra.isNormalFunctional_innerLinearMap ⊤ η ξ).hasSum_iSup hortho
  simp only [innerSL_apply_apply] at h1
  simp only [VonNeumannAlgebra.innerLinearMap_apply, coe_projOfMeasurable] at h2
  rw [coe_projOfMeasurable]
  exact h1.unique h2

/-- Convert a real projection-valued measure into an orthomodular Borel measure valued in the
projection lattice `(⊤ : VonNeumannAlgebra H).Projection`. -/
noncomputable def toOrthomodularBorelMeasure (P : ProjValMeasure ℝ H) :
    OrthomodularBorelMeasure (⊤ : VonNeumannAlgebra H).Projection where
  apply := projOfMeasurable P
  apply_empty' := VonNeumannAlgebra.Projection.ext
    (P.proj_empty.trans VonNeumannAlgebra.Projection.coe_bot.symm)
  apply_univ' := VonNeumannAlgebra.Projection.ext
    (P.proj_univ.trans VonNeumannAlgebra.Projection.coe_top.symm)
  isOrtho_of_disjoint' hE hF hEF :=
    isOrtho_def.2 (VonNeumannAlgebra.Projection.le_compl_iff_mul_eq_zero.2
      (P.proj_mul_eq_zero_of_disjoint hE hF hEF))
  isLUB_iUnion' E hE hdisj := by
    rw [projOfMeasurable_iUnion P E hE hdisj]
    exact isLUB_iSup

@[simp]
theorem coe_toOrthomodularBorelMeasure_apply (P : ProjValMeasure ℝ H)
    (E : Set ℝ) (hE : MeasurableSet E) :
    ((P.toOrthomodularBorelMeasure.apply E hE : (⊤ : VonNeumannAlgebra H).Projection) :
      H →L[ℂ] H) = P.proj E hE :=
  (rfl)

end TauCeti.ProjValMeasure

namespace ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral outcome law of a bounded self-adjoint operator `Q` in a vector `ξ`. -/
noncomputable def vectorOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ξ : H) : Measure ℝ :=
  (Q.realSpectralPVM hQ).diag ξ

theorem vectorOutcomeLaw_eq_diag (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ξ : H) :
    Q.vectorOutcomeLaw hQ ξ = (Q.realSpectralPVM hQ).diag ξ :=
  (rfl)

instance isFiniteMeasure_vectorOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ξ : H) :
    IsFiniteMeasure (Q.vectorOutcomeLaw hQ ξ) :=
  (Q.realSpectralPVM hQ).diag_finite ξ

theorem vectorOutcomeLaw_apply (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ξ : H)
    {E : Set ℝ} (hE : MeasurableSet E) :
    Q.vectorOutcomeLaw hQ ξ E =
      ENNReal.ofReal (⟪ξ, (Q.realSpectralPVM hQ).proj E hE ξ⟫_ℂ).re := by
  have hinner := (Q.realSpectralPVM hQ).inner_proj E hE ξ
  have hre := congrArg Complex.re hinner
  simp only [Complex.ofReal_re] at hre
  rw [vectorOutcomeLaw_eq_diag, hre, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem isProbabilityMeasure_vectorOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    {ξ : H} (hξ : ‖ξ‖ = 1) : IsProbabilityMeasure (Q.vectorOutcomeLaw hQ ξ) :=
  ⟨by
    rw [vectorOutcomeLaw_eq_diag, (Q.realSpectralPVM hQ).diag_univ ξ]
    have h : ‖ξ‖ₑ = 1 := by
      rw [eNorm_eq_nnNorm]
      exact_mod_cast (NNReal.eq (by simpa using hξ : (‖ξ‖₊ : ℝ) = (1 : NNReal)))
    simp [h]⟩

/-- The spectral outcome law of a bounded self-adjoint operator `Q` in a normal state `ω`. -/
noncomputable def normalOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : (⊤ : VonNeumannAlgebra H).NormalState) : Measure ℝ :=
  ω.toOrthomodularProbability.toMeasure (Q.realSpectralPVM hQ).toOrthomodularBorelMeasure

theorem normalOutcomeLaw_eq_toMeasure (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : (⊤ : VonNeumannAlgebra H).NormalState) :
    Q.normalOutcomeLaw hQ ω =
      ω.toOrthomodularProbability.toMeasure (Q.realSpectralPVM hQ).toOrthomodularBorelMeasure :=
  (rfl)

theorem normalOutcomeLaw_apply (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : (⊤ : VonNeumannAlgebra H).NormalState) {E : Set ℝ} (hE : MeasurableSet E) :
    Q.normalOutcomeLaw hQ ω E =
      ENNReal.ofReal (ω ⟨(Q.realSpectralPVM hQ).proj E hE, VonNeumannAlgebra.mem_top⟩).re := by
  rw [normalOutcomeLaw_eq_toMeasure,
    ω.toOrthomodularProbability.toMeasure_apply _ hE,
    VonNeumannAlgebra.NormalState.toOrthomodularProbability_apply,
    VonNeumannAlgebra.Projection.coe_toNonneg_val]
  have heq : (⟨((Q.realSpectralPVM hQ).toOrthomodularBorelMeasure.apply E hE : H →L[ℂ] H),
      ((Q.realSpectralPVM hQ).toOrthomodularBorelMeasure.apply E hE).coe_mem⟩ :
      (⊤ : VonNeumannAlgebra H).toStarSubalgebra) =
      ⟨(Q.realSpectralPVM hQ).proj E hE, VonNeumannAlgebra.mem_top⟩ :=
    Subtype.ext ((Q.realSpectralPVM hQ).coe_toOrthomodularBorelMeasure_apply E hE)
  rw [heq]

instance isProbabilityMeasure_normalOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : (⊤ : VonNeumannAlgebra H).NormalState) : IsProbabilityMeasure (Q.normalOutcomeLaw hQ ω) :=
  inferInstanceAs (IsProbabilityMeasure
    (ω.toOrthomodularProbability.toMeasure (Q.realSpectralPVM hQ).toOrthomodularBorelMeasure))

theorem normalOutcomeLaw_ofUnitVector (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    Q.normalOutcomeLaw hQ (VonNeumannAlgebra.NormalState.ofUnitVector ⊤ ξ hξ) =
      Q.vectorOutcomeLaw hQ ξ := by
  ext E hE
  rw [Q.normalOutcomeLaw_apply hQ _ hE, VonNeumannAlgebra.NormalState.ofUnitVector_apply,
    Q.vectorOutcomeLaw_apply hQ ξ hE]

/-- Any measurable set containing the real part of the spectrum of `Q` has normal outcome
probability `1` in every normal state. -/
theorem normalOutcomeLaw_eq_one_of_spectrum_subset (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : (⊤ : VonNeumannAlgebra H).NormalState) {E : Set ℝ} (hE : MeasurableSet E)
    (hsub : Complex.re '' spectrum ℂ Q ⊆ E) :
    Q.normalOutcomeLaw hQ ω E = 1 := by
  rw [Q.normalOutcomeLaw_apply hQ ω hE]
  have hone : (⟨(Q.realSpectralPVM hQ).proj E hE, VonNeumannAlgebra.mem_top⟩ :
      (⊤ : VonNeumannAlgebra H).toStarSubalgebra) = 1 :=
    Subtype.ext (Q.realSpectralPVM_proj_eq_one_of_spectrum_subset hQ hE hsub)
  rw [hone, ω.map_one]
  simp

/-- The normal outcome law of a real scalar operator `c • 1` is the Dirac mass at `c`. -/
theorem normalOutcomeLaw_smul_one (c : ℝ)
    (hQ : IsSelfAdjoint ((c : ℂ) • (1 : H →L[ℂ] H)))
    (ω : (⊤ : VonNeumannAlgebra H).NormalState) :
    ((c : ℂ) • (1 : H →L[ℂ] H)).normalOutcomeLaw hQ ω = Measure.dirac c := by
  have : Nontrivial (H →L[ℂ] H) := ⟨⟨1, 0, fun h ↦ by
    have h1 : ω 1 = ω 0 := congrArg (fun T : H →L[ℂ] H ↦
      ω ⟨T, VonNeumannAlgebra.mem_top⟩) h
    simp at h1⟩⟩
  have hspec : spectrum ℂ ((c : ℂ) • (1 : H →L[ℂ] H)) = {(c : ℂ)} := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact spectrum.scalar_eq (A := H →L[ℂ] H) (c : ℂ)
  refine Measure.eq_dirac_of_measure_singleton_eq_one ?_
  refine ((c : ℂ) • (1 : H →L[ℂ] H)).normalOutcomeLaw_eq_one_of_spectrum_subset hQ ω
    (measurableSet_singleton c) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [hspec, mem_singleton_iff] at hz
  simp [hz]

/-! ### The projection criterion -/

/-- The normal outcome law of an orthogonal projection is supported on `{0, 1}` in every normal
state. -/
theorem normalOutcomeLaw_pair_zero_one_of_isStarProjection (Q : H →L[ℂ] H)
    (hQ : IsStarProjection Q) (ω : (⊤ : VonNeumannAlgebra H).NormalState) :
    Q.normalOutcomeLaw hQ.isSelfAdjoint ω {0, 1} = 1 := by
  have hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  refine Q.normalOutcomeLaw_eq_one_of_spectrum_subset hQ.isSelfAdjoint ω hm ?_
  rintro _ ⟨z, hz, rfl⟩
  rcases hQ.isIdempotentElem.spectrum_subset ℂ hz with h0 | h1
  · exact .inl (by simp [h0])
  · exact .inr (by simp [Set.mem_singleton_iff.1 h1])

private theorem mul_self_apply_eq_of_vectorOutcomeLaw_pair_zero_one
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (h : ∀ ξ : H, ‖ξ‖ = 1 → Q.vectorOutcomeLaw hQ ξ {0, 1} = 1) (ξ : H) :
    (Q * Q) ξ = Q ξ := by
  let := hQ.isStarNormal
  have hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  let u : H := NormedSpace.normalize ξ
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hξ
  have h1 : Q.vectorOutcomeLaw hQ u {0, 1} = 1 := h u hu
  have hprob : IsProbabilityMeasure (Q.vectorOutcomeLaw hQ u) :=
    Q.isProbabilityMeasure_vectorOutcomeLaw hQ hu
  have hae_map : ∀ᵐ y : ℝ ∂(Q.diagMeasure u).map (fun z : spectrum ℂ Q ↦ (z : ℂ).re),
      y ∈ ({0, 1} : Set ℝ) := by
    rw [← Q.realSpectralPVM_diag hQ u, ← Q.vectorOutcomeLaw_eq_diag hQ u]
    exact (mem_ae_iff_prob_eq_one hm).2 h1
  have hae : ∀ᵐ z : spectrum ℂ Q ∂(Q.diagMeasure u), (z : ℂ) * (z : ℂ) - (z : ℂ) = 0 := by
    filter_upwards [ae_of_ae_map (Complex.continuous_re.comp continuous_subtypeVal).aemeasurable
      hae_map] with z hz
    rw [hQ.mem_spectrum_eq_re z.property]
    simp only [Function.comp_apply, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with h0 | h0 <;> simp [h0]
  let f : TauCeti.BoundedBorelFunction (spectrum ℂ Q) := Q.spectrumId * Q.spectrumId - Q.spectrumId
  have hf0 : Q.borelCalculus f u = 0 := by
    rw [← Q.integral_spectralPVM, TauCeti.ProjValMeasure.integral_apply_eq_zero_iff,
      Q.spectralPVM_diag]
    filter_upwards [hae] with z hz
    simp [f, ContinuousLinearMap.spectrumId_apply, hz]
  have hsub : (Q * Q) u = Q u := sub_eq_zero.1 (by
    simpa [f, map_sub, map_mul, Q.borelCalculus_spectrumId] using hf0)
  rw [← NormedSpace.norm_smul_normalize ξ, ContinuousLinearMap.map_smul_of_tower (Q * Q),
    ContinuousLinearMap.map_smul_of_tower Q, hsub]

/-- A bounded self-adjoint operator is an orthogonal projection if and only if its outcome law
is supported on `{0, 1}` in every unit-vector state. -/
theorem isStarProjection_iff_forall_vectorOutcomeLaw_pair_zero_one
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    IsStarProjection Q ↔ ∀ ξ : H, ‖ξ‖ = 1 → Q.vectorOutcomeLaw hQ ξ {0, 1} = 1 := by
  constructor
  · intro hproj ξ hξ
    rw [← Q.normalOutcomeLaw_ofUnitVector hQ ξ hξ]
    exact Q.normalOutcomeLaw_pair_zero_one_of_isStarProjection hproj _
  · intro h
    exact ⟨ContinuousLinearMap.ext (mul_self_apply_eq_of_vectorOutcomeLaw_pair_zero_one Q hQ h),
      hQ⟩

/-- A bounded self-adjoint operator is an orthogonal projection if and only if its outcome law
is supported on `{0, 1}` in every normal state. -/
theorem isStarProjection_iff_forall_normalOutcomeLaw_pair_zero_one
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    IsStarProjection Q ↔
      ∀ ω : (⊤ : VonNeumannAlgebra H).NormalState, Q.normalOutcomeLaw hQ ω {0, 1} = 1 := by
  constructor
  · exact Q.normalOutcomeLaw_pair_zero_one_of_isStarProjection
  · intro h
    refine (Q.isStarProjection_iff_forall_vectorOutcomeLaw_pair_zero_one hQ).2 fun ξ hξ ↦ ?_
    rw [← Q.normalOutcomeLaw_ofUnitVector hQ ξ hξ]
    exact h (VonNeumannAlgebra.NormalState.ofUnitVector ⊤ ξ hξ)

/-- For an orthogonal projection `Q` and a normal state `ω`, the probability of outcome `{1}` is
the expectation `(ω Q).re`. -/
theorem normalOutcomeLaw_singleton_one_of_isStarProjection (Q : H →L[ℂ] H) (hQ : IsStarProjection Q)
    (ω : (⊤ : VonNeumannAlgebra H).NormalState) :
    Q.normalOutcomeLaw hQ.isSelfAdjoint ω {1} =
      ENNReal.ofReal (ω ⟨Q, VonNeumannAlgebra.mem_top⟩).re := by
  rw [Q.normalOutcomeLaw_apply hQ.isSelfAdjoint ω (measurableSet_singleton 1),
    Q.realSpectralPVM_proj_singleton_one hQ]

end ContinuousLinearMap

namespace Submodule

/-- On `EuclideanSpace ℂ ι`, the orthogonal projection onto any subspace `U` assigns probability
`finrank ℂ U / card ι` to `{1}` in the maximally mixed normal state. -/
theorem normalOutcomeLaw_starProjection_maximallyMixed
    {ι : Type*} [Fintype ι] [Nonempty ι] (U : Submodule ℂ (EuclideanSpace ℂ ι)) :
    U.starProjection.normalOutcomeLaw
      isStarProjection_starProjection.isSelfAdjoint
      (VonNeumannAlgebra.NormalState.maximallyMixed ⊤) {1} =
      (Module.finrank ℂ U : ℝ≥0∞) / Fintype.card ι := by
  classical
  let Q : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := U.starProjection
  rw [Q.normalOutcomeLaw_singleton_one_of_isStarProjection isStarProjection_starProjection
    (VonNeumannAlgebra.NormalState.maximallyMixed ⊤),
    VonNeumannAlgebra.NormalState.maximallyMixed_apply]
  have hsum :
      (∑ j : ι, ⟪EuclideanSpace.single j (1 : ℂ), Q (EuclideanSpace.single j (1 : ℂ))⟫_ℂ) =
        (Module.finrank ℂ U : ℂ) := by
    have hdiag (j : ι) :
        ⟪EuclideanSpace.single j (1 : ℂ), Q (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
          (U.projectorDiagonal j : ℂ) := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      exact (U.ofReal_projectorDiagonal j).symm
    simp_rw [hdiag, ← Complex.ofReal_sum, U.sum_projectorDiagonal]
    norm_cast
  rw [hsum]
  have hre : ((Fintype.card ι : ℂ)⁻¹ * (Module.finrank ℂ U : ℂ)).re =
      (Module.finrank ℂ U : ℝ) / Fintype.card ι := by
    have hcast : (Fintype.card ι : ℂ)⁻¹ * (Module.finrank ℂ U : ℂ) =
        (((Module.finrank ℂ U : ℝ) / Fintype.card ι : ℝ) : ℂ) := by
      rw [div_eq_inv_mul]
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rw [hre, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end Submodule

namespace TauCeti

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Counterexamples to the all-events `{0, 1}` predicate -/

/-- On `EuclideanSpace ℂ ι`, the coordinate rank-one projection onto `span {eᵢ}` assigns
probability `(Fintype.card ι)⁻¹` to `{1}` in the maximally mixed normal state. -/
theorem normalOutcomeLaw_starProjection_span_single_maximallyMixed
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (i : ι) :
    (Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)}).starProjection.normalOutcomeLaw
      isStarProjection_starProjection.isSelfAdjoint
      (VonNeumannAlgebra.NormalState.maximallyMixed ⊤) {1} = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  rw [Submodule.normalOutcomeLaw_starProjection_maximallyMixed,
    finrank_span_singleton (EuclideanSpace.orthonormal_single.ne_zero i), Nat.cast_one, one_div]

/-- On `ℂ²`, the coordinate rank-one projection onto `span {eᵢ}` assigns probability `1 / 2` to
`{1}` in the maximally mixed normal state. -/
theorem normalOutcomeLaw_starProjection_span_single_fin2_maximallyMixed (i : Fin 2) :
    (Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)}).starProjection.normalOutcomeLaw
      isStarProjection_starProjection.isSelfAdjoint
      (VonNeumannAlgebra.NormalState.maximallyMixed ⊤) {1} = 1 / 2 := by
  simpa [one_div] using normalOutcomeLaw_starProjection_span_single_maximallyMixed i

/-- On `ℂ²`, there exist an orthogonal projection `Q` and a normal state `ω` for which the
probability of `{1}` is not in `{0, 1}`, obtained from the coordinate projection and
`VonNeumannAlgebra.NormalState.maximallyMixed ⊤` (probability `1 / 2`). -/
theorem exists_isStarProjection_normalOutcomeLaw_not_mem_zero_one :
    ∃ (Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (hQ : IsSelfAdjoint Q)
      (ω : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).NormalState),
      IsStarProjection Q ∧ Q.normalOutcomeLaw hQ ω {1} ∉ ({0, 1} : Set ℝ≥0∞) := by
  refine ⟨(Submodule.span ℂ {EuclideanSpace.single (0 : Fin 2) (1 : ℂ)}).starProjection,
    isStarProjection_starProjection.isSelfAdjoint,
    VonNeumannAlgebra.NormalState.maximallyMixed ⊤,
    isStarProjection_starProjection, ?_⟩
  rw [normalOutcomeLaw_starProjection_span_single_fin2_maximallyMixed 0]
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨fun h ↦ by have := congrArg ENNReal.toReal h; norm_num at this,
    fun h ↦ by have := congrArg ENNReal.toReal h; norm_num at this⟩

/-- On any nontrivial complex Hilbert space `H`, the self-adjoint operator `Q = 2 • 1` is not a
projection, yet its outcome law takes values only in `{0, 1}` on every Borel set in every normal
state. -/
theorem exists_two_smul_one_not_isStarProjection_and_normalOutcomeLaw_mem_zero_one
    [Nontrivial H] :
    ∃ hQ : IsSelfAdjoint ((2 : ℂ) • (1 : H →L[ℂ] H)),
      ¬ IsStarProjection ((2 : ℂ) • (1 : H →L[ℂ] H)) ∧
      ∀ (ω : (⊤ : VonNeumannAlgebra H).NormalState) {E : Set ℝ}, MeasurableSet E →
        ((2 : ℂ) • (1 : H →L[ℂ] H)).normalOutcomeLaw hQ ω E ∈ ({0, 1} : Set ℝ≥0∞) := by
  have hQ : IsSelfAdjoint ((2 : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [IsSelfAdjoint, star_smul, star_one]; norm_num
  have hspec : spectrum ℂ ((2 : ℂ) • (1 : H →L[ℂ] H)) = {2} := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact spectrum.scalar_eq (A := H →L[ℂ] H) 2
  refine ⟨hQ, ?_, ?_⟩
  · intro hproj
    have hmem : (2 : ℂ) ∈ spectrum ℂ ((2 : ℂ) • (1 : H →L[ℂ] H)) := by simp [hspec]
    have h01 := hproj.isIdempotentElem.spectrum_subset ℂ hmem
    norm_num at h01
  · intro ω E hE
    have hlaw : ((2 : ℂ) • (1 : H →L[ℂ] H)).normalOutcomeLaw hQ ω = Measure.dirac (2 : ℝ) :=
      ContinuousLinearMap.normalOutcomeLaw_smul_one 2 hQ ω
    rw [hlaw, Measure.dirac_apply' _ hE]
    by_cases h2 : (2 : ℝ) ∈ E <;> simp [h2]

end TauCeti
