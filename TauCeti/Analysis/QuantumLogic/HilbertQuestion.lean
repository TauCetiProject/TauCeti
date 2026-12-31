/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.RealSpectralPVM
public import TauCeti.Analysis.InnerProductSpace.Positive.VectorFunctional
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Orthomodular
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Probability
public import TauCeti.Probability.FreeProbability.Law.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.InnerProductSpace.Projection.Diagonal
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.FreeProbability.Law.GNS

/-!
# Questions in the Hilbert-space quantum model

For a bounded self-adjoint operator `Q` on a complex Hilbert space `H`, its outcome law in a unit
vector `ξ` is the existing C⋆-algebraic law
`(ContinuousLinearMap.innerPositiveLinearMap ℂ ξ).law Q`, identified with the diagonal measure of
`Q.realSpectralPVM hQ` via
`ContinuousLinearMap.law_innerPositiveLinearMap_eq_realSpectralPVM_diag`. Pairing the induced
orthomodular Borel measure `TauCeti.ProjValMeasure.toOrthomodularBorelMeasure` with a normal state
`ω : (⊤ : VonNeumannAlgebra H).NormalState` gives the normal outcome law `Q.normalOutcomeLaw hQ ω`.

More generally, every normal state `ω : M.NormalState` on a concrete von Neumann algebra `M`
induces an `OrthomodularProbability M.Projection` via
`VonNeumannAlgebra.NormalState.toOrthomodularProbability`.

The main results characterize orthogonal projections as precisely those operators whose outcome law
is supported on `{0, 1}` in every unit-vector state
(`ContinuousLinearMap.isStarProjection_iff_forall_law_innerPositiveLinearMap_pair_zero_one`), or
equivalently (for self-adjoint operators) in every normal state
(`ContinuousLinearMap.isStarProjection_iff_forall_normalOutcomeLaw_pair_zero_one`), using the
forward support lemma `ContinuousLinearMap.normalOutcomeLaw_pair_zero_one_of_isStarProjection`.

We also record the two counterexamples showing that the logically incomparable predicate "every
Borel set has probability `0` or `1` in every normal state" is not the projection criterion:

* on `EuclideanSpace ℂ ι`, the projection onto any subspace `U` assigns probability
  `finrank ℂ U / card ι` to `{1}` in `VonNeumannAlgebra.NormalState.maximallyMixed ⊤`
  (`Submodule.normalOutcomeLaw_starProjection_maximallyMixed`), specializing on `ℂ²` to a
  coordinate rank-one projection with probability `1 / 2`
  (`Fin.normalOutcomeLaw_starProjection_span_single_fin2_maximallyMixed`,
  giving `TauCeti.exists_isStarProjection_normalOutcomeLaw_not_mem_zero_one`);
* on any nontrivial Hilbert space, `2 • 1` is not a projection yet assigns probability `0` or `1`
  to every Borel set in every normal state
  (`TauCeti.exists_two_smul_one_not_isStarProjection_and_normalOutcomeLaw_mem_zero_one`),
  derived from the general scalar law `VonNeumannAlgebra.NormalState.normalOutcomeLaw_smul_one`.

## References

* G. W. Mackey, *Mathematical Foundations of Quantum Mechanics*, W. A. Benjamin, 1963.
* V. S. Varadarajan, *Geometry of Quantum Theory*, 2nd ed., Springer, 1985.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexOrder

universe u

namespace ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a bounded self-adjoint operator `Q` and a vector `ξ`, the law of `Q` under the vector
functional `innerPositiveLinearMap ℂ ξ` coincides with the diagonal measure of
`Q.realSpectralPVM hQ` at `ξ`. -/
theorem law_innerPositiveLinearMap_eq_realSpectralPVM_diag (Q : H →L[ℂ] H)
    (hQ : IsSelfAdjoint Q) (ξ : H) :
    (innerPositiveLinearMap ℂ ξ).law Q = (Q.realSpectralPVM hQ).diag ξ := by
  let := hQ.isStarNormal
  rw [(innerPositiveLinearMap ℂ ξ).law_eq_map_diagMeasure (StarAlgHom.id ℂ (H →L[ℂ] H)) ξ
      (fun _ ↦ by simp) hQ]
  exact (Q.realSpectralPVM_diag hQ ξ).symm

theorem law_innerPositiveLinearMap_apply (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ξ : H)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (innerPositiveLinearMap ℂ ξ).law Q E =
      ENNReal.ofReal (⟪ξ, (Q.realSpectralPVM hQ).proj E hE ξ⟫_ℂ).re := by
  have hinner := (Q.realSpectralPVM hQ).inner_proj E hE ξ
  have hre := congrArg Complex.re hinner
  simp only [Complex.ofReal_re] at hre
  rw [Q.law_innerPositiveLinearMap_eq_realSpectralPVM_diag hQ ξ, hre,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The spectral outcome law of a bounded self-adjoint operator `Q` in a normal state `ω`. -/
noncomputable def normalOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : (⊤ : VonNeumannAlgebra H).NormalState) : Measure ℝ :=
  ω.toOrthomodularProbability.toMeasure
    ((Q.realSpectralPVM hQ).toOrthomodularBorelMeasure fun _ _ ↦ VonNeumannAlgebra.mem_top)

theorem normalOutcomeLaw_eq_toMeasure (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : (⊤ : VonNeumannAlgebra H).NormalState) :
    Q.normalOutcomeLaw hQ ω =
      ω.toOrthomodularProbability.toMeasure
        ((Q.realSpectralPVM hQ).toOrthomodularBorelMeasure fun _ _ ↦ VonNeumannAlgebra.mem_top) :=
  (rfl)

theorem normalOutcomeLaw_apply (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : (⊤ : VonNeumannAlgebra H).NormalState) {E : Set ℝ} (hE : MeasurableSet E) :
    Q.normalOutcomeLaw hQ ω E =
      ENNReal.ofReal (ω ⟨(Q.realSpectralPVM hQ).proj E hE, VonNeumannAlgebra.mem_top⟩).re := by
  let hP : ∀ F hF, (Q.realSpectralPVM hQ).proj F hF ∈ (⊤ : VonNeumannAlgebra H) :=
    fun _ _ ↦ VonNeumannAlgebra.mem_top
  rw [normalOutcomeLaw_eq_toMeasure,
    ω.toOrthomodularProbability.toMeasure_apply _ hE,
    VonNeumannAlgebra.NormalState.toOrthomodularProbability_apply,
    VonNeumannAlgebra.Projection.coe_toNonneg_val]
  have heq : (⟨(((Q.realSpectralPVM hQ).toOrthomodularBorelMeasure hP).apply E hE : H →L[ℂ] H),
      (((Q.realSpectralPVM hQ).toOrthomodularBorelMeasure hP).apply E hE).coe_mem⟩ :
      (⊤ : VonNeumannAlgebra H).toStarSubalgebra) =
      ⟨(Q.realSpectralPVM hQ).proj E hE, VonNeumannAlgebra.mem_top⟩ :=
    Subtype.ext ((Q.realSpectralPVM hQ).coe_toOrthomodularBorelMeasure_apply hP E hE)
  rw [heq]

instance isProbabilityMeasure_normalOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : (⊤ : VonNeumannAlgebra H).NormalState) : IsProbabilityMeasure (Q.normalOutcomeLaw hQ ω) :=
  inferInstanceAs (IsProbabilityMeasure (ω.toOrthomodularProbability.toMeasure
    ((Q.realSpectralPVM hQ).toOrthomodularBorelMeasure fun _ _ ↦ VonNeumannAlgebra.mem_top)))

theorem normalOutcomeLaw_ofUnitVector (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    Q.normalOutcomeLaw hQ (VonNeumannAlgebra.NormalState.ofUnitVector ⊤ ξ hξ) =
      (innerPositiveLinearMap ℂ ξ).law Q := by
  ext E hE
  rw [Q.normalOutcomeLaw_apply hQ _ hE, VonNeumannAlgebra.NormalState.ofUnitVector_apply,
    Q.law_innerPositiveLinearMap_apply hQ ξ hE]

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

private theorem mul_self_apply_eq_of_law_innerPositiveLinearMap_pair_zero_one
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (h : ∀ ξ : H, ‖ξ‖ = 1 → (innerPositiveLinearMap ℂ ξ).law Q {0, 1} = 1) (ξ : H) :
    (Q * Q) ξ = Q ξ := by
  let := hQ.isStarNormal
  have hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  let u : H := NormedSpace.normalize ξ
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hξ
  have h1 : (innerPositiveLinearMap ℂ u).law Q {0, 1} = 1 := h u hu
  have hprob : IsProbabilityMeasure ((innerPositiveLinearMap ℂ u).law Q) :=
    (innerPositiveLinearMap ℂ u).isProbabilityMeasure_law
      (by rw [innerPositiveLinearMap_one, hu]; norm_num) hQ
  have hae_map : ∀ᵐ y : ℝ ∂(Q.diagMeasure u).map (fun z : spectrum ℂ Q ↦ (z : ℂ).re),
      y ∈ ({0, 1} : Set ℝ) := by
    rw [← Q.realSpectralPVM_diag hQ u, ← Q.law_innerPositiveLinearMap_eq_realSpectralPVM_diag hQ u]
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

/-- A bounded operator is an orthogonal projection if and only if its law under every unit-vector
functional `innerPositiveLinearMap ℂ ξ` is supported on `{0, 1}`. -/
theorem isStarProjection_iff_forall_law_innerPositiveLinearMap_pair_zero_one
    (Q : H →L[ℂ] H) :
    IsStarProjection Q ↔
      ∀ ξ : H, ‖ξ‖ = 1 → (innerPositiveLinearMap ℂ ξ).law Q {0, 1} = 1 := by
  constructor
  · intro hproj ξ hξ
    rw [← Q.normalOutcomeLaw_ofUnitVector hproj.isSelfAdjoint ξ hξ]
    exact Q.normalOutcomeLaw_pair_zero_one_of_isStarProjection hproj _
  · intro h
    rcases subsingleton_or_nontrivial H with _ | _
    · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · obtain ⟨x, hx⟩ := exists_ne (0 : H)
      have hQ : IsSelfAdjoint Q := by
        by_contra hnot
        have h1 := h (NormedSpace.normalize x) (NormedSpace.norm_normalize hx)
        rw [PositiveLinearMap.law_of_not_isSelfAdjoint _ hnot] at h1
        simp at h1
      exact ⟨ContinuousLinearMap.ext
        (mul_self_apply_eq_of_law_innerPositiveLinearMap_pair_zero_one Q hQ h), hQ⟩

/-- A bounded self-adjoint operator is an orthogonal projection if and only if its outcome law
is supported on `{0, 1}` in every normal state. -/
theorem isStarProjection_iff_forall_normalOutcomeLaw_pair_zero_one
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    IsStarProjection Q ↔
      ∀ ω : (⊤ : VonNeumannAlgebra H).NormalState, Q.normalOutcomeLaw hQ ω {0, 1} = 1 := by
  constructor
  · exact Q.normalOutcomeLaw_pair_zero_one_of_isStarProjection
  · intro h
    refine Q.isStarProjection_iff_forall_law_innerPositiveLinearMap_pair_zero_one.2 fun ξ hξ ↦ ?_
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

namespace VonNeumannAlgebra.NormalState

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The normal outcome law of a real scalar operator `c • 1` is the Dirac mass at `c`. -/
theorem normalOutcomeLaw_smul_one (ω : (⊤ : VonNeumannAlgebra H).NormalState) (c : ℝ) :
    ((c : ℂ) • (1 : H →L[ℂ] H)).normalOutcomeLaw
      (((Complex.im_eq_zero_iff_isSelfAdjoint (c : ℂ)).1 (Complex.ofReal_im c)).smul
        (IsSelfAdjoint.one _)) ω = Measure.dirac c := by
  refine Measure.eq_dirac_of_measure_singleton_eq_one ?_
  refine ((c : ℂ) • (1 : H →L[ℂ] H)).normalOutcomeLaw_eq_one_of_spectrum_subset _ ω
    (measurableSet_singleton c) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← Algebra.algebraMap_eq_smul_one] at hz
  simp [Set.mem_singleton_iff.1 (CFC.spectrum_algebraMap_subset (A := H →L[ℂ] H) (c : ℂ) hz)]

end VonNeumannAlgebra.NormalState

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
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    letI : Nonempty ι := ⟨i⟩
    (Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)}).starProjection.normalOutcomeLaw
      isStarProjection_starProjection.isSelfAdjoint
      (VonNeumannAlgebra.NormalState.maximallyMixed ⊤) {1} = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  let : Nonempty ι := ⟨i⟩
  rw [Submodule.normalOutcomeLaw_starProjection_maximallyMixed,
    finrank_span_singleton (EuclideanSpace.orthonormal_single.ne_zero i), Nat.cast_one, one_div]

end TauCeti

/-- On `ℂ²`, the coordinate rank-one projection onto `span {eᵢ}` assigns probability `1 / 2` to
`{1}` in the maximally mixed normal state. -/
theorem Fin.normalOutcomeLaw_starProjection_span_single_fin2_maximallyMixed (i : Fin 2) :
    (Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)}).starProjection.normalOutcomeLaw
      isStarProjection_starProjection.isSelfAdjoint
      (VonNeumannAlgebra.NormalState.maximallyMixed ⊤) {1} = 1 / 2 := by
  simpa [one_div] using TauCeti.normalOutcomeLaw_starProjection_span_single_maximallyMixed i

namespace TauCeti

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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
  rw [Fin.normalOutcomeLaw_starProjection_span_single_fin2_maximallyMixed 0]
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
  have hQ : IsSelfAdjoint ((2 : ℂ) • (1 : H →L[ℂ] H)) :=
    ((Complex.im_eq_zero_iff_isSelfAdjoint ((2 : ℝ) : ℂ)).1 (Complex.ofReal_im 2)).smul
      (IsSelfAdjoint.one _)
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
      ω.normalOutcomeLaw_smul_one 2
    rw [hlaw, Measure.dirac_apply' _ hE]
    by_cases h2 : (2 : ℝ) ∈ E <;> simp [h2]

end TauCeti
