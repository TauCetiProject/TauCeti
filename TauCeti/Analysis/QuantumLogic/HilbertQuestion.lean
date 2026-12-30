/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional.CompletelyAdditive
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Orthomodular
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Projection.StrongConvergence

/-!
# Questions in the Hilbert-space quantum model

For a bounded self-adjoint operator `Q` on a complex Hilbert space `H`, pushing its spectral
projection-valued measure forward along `Complex.re` yields a real projection-valued measure
`TauCeti.realSpectralPVM Q hQ`. Pairing it with a unit vector `ξ` gives the vector outcome law
`TauCeti.vectorOutcomeLaw Q hQ ξ`, and pairing it with a normal state `ω : TauCeti.NormalState H`
gives the normal outcome law `TauCeti.normalOutcomeLaw Q hQ ω`.

The main results characterize orthogonal projections as precisely those self-adjoint operators
whose outcome law is supported on `{0, 1}` in every unit-vector state
(`TauCeti.isStarProjection_iff_forall_vectorOutcomeLaw_pair_zero_one`), or equivalently in every
normal state (`TauCeti.isStarProjection_iff_forall_normalOutcomeLaw_pair_zero_one`).

We also record the two counterexamples showing that the stronger predicate "every Borel set has
probability `0` or `1` in every normal state" is not the projection criterion:

* on `ℂ²`, a rank-one projection assigns probability `1 / 2` to `{1}` in the maximally mixed
  normal state (`TauCeti.exists_isStarProjection_normalOutcomeLaw_not_mem_zero_one`);
* on any nontrivial Hilbert space, `2 • 1` is not a projection yet assigns probability `0` or `1`
  to every Borel set in every normal state (`TauCeti.normalOutcomeLaw_two_smul_one_mem_zero_one`).

## References

* G. W. Mackey, *Mathematical Foundations of Quantum Mechanics*, W. A. Benjamin, 1963.
* V. S. Varadarajan, *Geometry of Quantum Theory*, 2nd ed., Springer, 1985.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexOrder

universe u

namespace TauCeti

section NormalState

/-- A normal state on the bounded operators `B(H)`: a positive, normalized, normal complex-linear
functional on `(⊤ : VonNeumannAlgebra H).toStarSubalgebra`. -/
structure NormalState (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The underlying linear functional on `B(H)`. -/
  toLinearMap : (⊤ : VonNeumannAlgebra H).toStarSubalgebra →ₗ[ℂ] ℂ
  /-- Nonnegative operators have nonnegative real expectation. -/
  map_nonneg : ∀ x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra,
    0 ≤ (x : H →L[ℂ] H) → 0 ≤ (toLinearMap x).re ∧ (toLinearMap x).im = 0
  /-- Normalization: the identity operator has expectation `1`. -/
  map_one' : toLinearMap 1 = 1
  /-- Normality: preserves limits of strongly convergent monotone nets. -/
  isNormal : (⊤ : VonNeumannAlgebra H).IsNormalFunctional toLinearMap

namespace NormalState

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance : FunLike (NormalState H) (⊤ : VonNeumannAlgebra H).toStarSubalgebra ℂ where
  coe ω := ω.toLinearMap
  coe_injective ω₁ ω₂ h := by
    cases ω₁
    cases ω₂
    congr
    exact LinearMap.ext (congrFun h)

@[ext]
theorem ext {ω₁ ω₂ : NormalState H}
    (h : ∀ x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra, ω₁ x = ω₂ x) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

@[simp]
theorem map_one (ω : NormalState H) : ω 1 = 1 :=
  ω.map_one'

@[simp]
theorem map_zero (ω : NormalState H) : ω 0 = 0 :=
  ω.toLinearMap.map_zero

theorem map_re_nonneg (ω : NormalState H) {x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra}
    (hx : 0 ≤ (x : H →L[ℂ] H)) : 0 ≤ (ω x).re :=
  (ω.map_nonneg x hx).1

theorem map_im_eq_zero (ω : NormalState H) {x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra}
    (hx : 0 ≤ (x : H →L[ℂ] H)) : (ω x).im = 0 :=
  (ω.map_nonneg x hx).2

/-- The vector normal state `x ↦ ⟪ξ, x ξ⟫_ℂ` associated with a unit vector `ξ`. -/
noncomputable def ofUnitVector (ξ : H) (hξ : ‖ξ‖ = 1) : NormalState H where
  toLinearMap := (⊤ : VonNeumannAlgebra H).innerLinearMap ξ ξ
  map_nonneg x hx := by
    rw [VonNeumannAlgebra.innerLinearMap_apply]
    have hnn : (0 : ℂ) ≤ ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.1 hx).inner_nonneg_right ξ
    exact ⟨(Complex.le_def.1 hnn).1, (Complex.le_def.1 hnn).2.symm⟩
  map_one' := by
    rw [VonNeumannAlgebra.innerLinearMap_apply]
    change ⟪ξ, (1 : H →L[ℂ] H) ξ⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K, hξ]
  isNormal := VonNeumannAlgebra.isNormalFunctional_innerLinearMap ⊤ ξ ξ

@[simp]
theorem ofUnitVector_apply (ξ : H) (hξ : ‖ξ‖ = 1)
    (x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra) :
    ofUnitVector ξ hξ x = ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ := by
  exact VonNeumannAlgebra.innerLinearMap_apply ⊤ ξ ξ x

end NormalState

end NormalState

section SpectralOutcomeLaws

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real spectral projection-valued measure of a bounded self-adjoint operator `Q`, obtained
by pushing `Q.spectralPVM` forward along `Complex.re`. -/
noncomputable def realSpectralPVM (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    ProjValMeasure ℝ H :=
  letI := hQ.isStarNormal
  Q.spectralPVM.map (fun z : spectrum ℂ Q ↦ (z : ℂ).re)
    (Complex.continuous_re.comp continuous_subtypeVal).measurable

/-- The spectral outcome law of a bounded self-adjoint operator `Q` in a vector `ξ`. -/
noncomputable def vectorOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ξ : H) : Measure ℝ :=
  (realSpectralPVM Q hQ).diag ξ

theorem vectorOutcomeLaw_apply (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ξ : H)
    {E : Set ℝ} (hE : MeasurableSet E) :
    vectorOutcomeLaw Q hQ ξ E =
      ENNReal.ofReal (⟪ξ, (realSpectralPVM Q hQ).proj E hE ξ⟫_ℂ).re := by
  have hinner := (realSpectralPVM Q hQ).inner_proj E hE ξ
  have hre := congrArg Complex.re hinner
  simp only [Complex.ofReal_re] at hre
  rw [vectorOutcomeLaw, hre, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem isProbabilityMeasure_vectorOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    {ξ : H} (hξ : ‖ξ‖ = 1) : IsProbabilityMeasure (vectorOutcomeLaw Q hQ ξ) :=
  ⟨by
    rw [vectorOutcomeLaw, (realSpectralPVM Q hQ).diag_univ ξ]
    have h : ‖ξ‖ₑ = 1 := by
      rw [eNorm_eq_nnNorm]
      exact_mod_cast (NNReal.eq (by simpa using hξ : (‖ξ‖₊ : ℝ) = (1 : NNReal)))
    simp [h]⟩

private noncomputable def projOfMeasurable (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (E : Set ℝ) (hE : MeasurableSet E) : (⊤ : VonNeumannAlgebra H).Projection :=
  ⟨(realSpectralPVM Q hQ).proj E hE, (realSpectralPVM Q hQ).isStarProjection_proj E hE,
    VonNeumannAlgebra.mem_top⟩

private theorem projOfMeasurable_iUnion (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (E : ℕ → Set ℝ) (hE : ∀ n, MeasurableSet (E n))
    (hdisj : Pairwise (Function.onFun Disjoint E)) :
    projOfMeasurable Q hQ (⋃ n, E n) (MeasurableSet.iUnion hE) =
      ⨆ n, projOfMeasurable Q hQ (E n) (hE n) := by
  have hortho : Pairwise fun i j ↦
      ((projOfMeasurable Q hQ (E i) (hE i) : H →L[ℂ] H) *
        projOfMeasurable Q hQ (E j) (hE j)) = 0 := fun i j hij ↦
    (realSpectralPVM Q hQ).proj_mul_eq_zero_of_disjoint (hE i) (hE j) (hdisj hij)
  let p : ℕ → (⊤ : VonNeumannAlgebra H).Projection :=
    fun n ↦ (Finset.range n).sup fun k ↦ projOfMeasurable Q hQ (E k) (hE k)
  have hp_mono : Monotone p := fun _ _ hmn ↦ Finset.sup_mono (Finset.range_mono hmn)
  have hp_sup : (⨆ n, p n) = ⨆ n, projOfMeasurable Q hQ (E n) (hE n) :=
    le_antisymm
      (iSup_le fun _ ↦ Finset.sup_le fun k _ ↦
        le_iSup (fun j ↦ projOfMeasurable Q hQ (E j) (hE j)) k)
      (iSup_le fun k ↦ (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_self k))).trans
        (le_iSup p (k + 1)))
  refine VonNeumannAlgebra.Projection.ext (ContinuousLinearMap.ext fun ξ ↦ ?_)
  have h1 : Tendsto (fun n ↦ (p n : H →L[ℂ] H) ξ) atTop
      (𝓝 (((⨆ n, projOfMeasurable Q hQ (E n) (hE n) : (⊤ : VonNeumannAlgebra H).Projection) :
        H →L[ℂ] H) ξ)) := by
    rw [← hp_sup]
    exact VonNeumannAlgebra.Projection.tendsto_iSup_of_monotone hp_mono ξ
  have h2 : Tendsto (fun n ↦ (p n : H →L[ℂ] H) ξ) atTop
      (𝓝 (((realSpectralPVM Q hQ).proj (⋃ n, E n) (MeasurableSet.iUnion hE)) ξ)) := by
    have hsum :=
      ((realSpectralPVM Q hQ).hasSum_proj_of_pairwise_disjoint hE hdisj ξ).tendsto_sum_nat
    have heq (n : ℕ) : (p n : H →L[ℂ] H) ξ =
        ∑ k ∈ Finset.range n, (realSpectralPVM Q hQ).proj (E k) (hE k) ξ := by
      have hc := VonNeumannAlgebra.Projection.coe_finset_sup_of_pairwise
        (p := fun k ↦ projOfMeasurable Q hQ (E k) (hE k)) (t := Finset.range n)
        (fun i _ j _ hij ↦ hortho hij)
      simpa only [p, projOfMeasurable, FunLike.coe_sum, Finset.sum_apply] using
        congrArg (fun T : H →L[ℂ] H ↦ T ξ) hc
    simpa only [heq] using hsum
  exact tendsto_nhds_unique h2 h1

private theorem normalOutcomeLaw_tsum_eq (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : NormalState H) (E : ℕ → Set ℝ) (hE : ∀ n, MeasurableSet (E n))
    (hdisj : Pairwise (Function.onFun Disjoint E)) :
    ENNReal.ofReal (ω ⟨(realSpectralPVM Q hQ).proj (⋃ n, E n) (MeasurableSet.iUnion hE),
        VonNeumannAlgebra.mem_top⟩).re =
      ∑' n, ENNReal.ofReal (ω ⟨(realSpectralPVM Q hQ).proj (E n) (hE n),
        VonNeumannAlgebra.mem_top⟩).re := by
  have hortho : Pairwise fun i j ↦
      ((projOfMeasurable Q hQ (E i) (hE i) : H →L[ℂ] H) *
        projOfMeasurable Q hQ (E j) (hE j)) = 0 := fun i j hij ↦
    (realSpectralPVM Q hQ).proj_mul_eq_zero_of_disjoint (hE i) (hE j) (hdisj hij)
  have hsum := ω.isNormal.hasSum_iSup hortho
  rw [← projOfMeasurable_iUnion Q hQ E hE hdisj] at hsum
  have hre : HasSum
      (fun n ↦ (ω ⟨(realSpectralPVM Q hQ).proj (E n) (hE n), VonNeumannAlgebra.mem_top⟩).re)
      (ω ⟨(realSpectralPVM Q hQ).proj (⋃ n, E n) (MeasurableSet.iUnion hE),
        VonNeumannAlgebra.mem_top⟩).re :=
    Complex.hasSum_re hsum
  have hnn (n : ℕ) :
      0 ≤ (ω ⟨(realSpectralPVM Q hQ).proj (E n) (hE n), VonNeumannAlgebra.mem_top⟩).re :=
    ω.map_re_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2
      ((realSpectralPVM Q hQ).isPositive_proj (E n) (hE n)))
  rw [← hre.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hre.summable]

/-- The spectral outcome law of a bounded self-adjoint operator `Q` in a normal state `ω`. -/
noncomputable def normalOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : NormalState H) : Measure ℝ :=
  Measure.ofMeasurable
    (fun E hE ↦ ENNReal.ofReal
      (ω ⟨(realSpectralPVM Q hQ).proj E hE, VonNeumannAlgebra.mem_top⟩).re)
    (by
      have h0 : (⟨(realSpectralPVM Q hQ).proj ∅ MeasurableSet.empty,
          VonNeumannAlgebra.mem_top⟩ : (⊤ : VonNeumannAlgebra H).toStarSubalgebra) = 0 :=
        Subtype.ext (realSpectralPVM Q hQ).proj_empty
      rw [h0, ω.map_zero]
      simp)
    (normalOutcomeLaw_tsum_eq Q hQ ω)

theorem normalOutcomeLaw_apply (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ω : NormalState H)
    {E : Set ℝ} (hE : MeasurableSet E) :
    normalOutcomeLaw Q hQ ω E =
      ENNReal.ofReal (ω ⟨(realSpectralPVM Q hQ).proj E hE, VonNeumannAlgebra.mem_top⟩).re :=
  Measure.ofMeasurable_apply E hE

instance isProbabilityMeasure_normalOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : NormalState H) : IsProbabilityMeasure (normalOutcomeLaw Q hQ ω) :=
  ⟨by
    rw [normalOutcomeLaw_apply Q hQ ω MeasurableSet.univ]
    have h1 : (⟨(realSpectralPVM Q hQ).proj Set.univ MeasurableSet.univ,
        VonNeumannAlgebra.mem_top⟩ : (⊤ : VonNeumannAlgebra H).toStarSubalgebra) = 1 :=
      Subtype.ext (realSpectralPVM Q hQ).proj_univ
    rw [h1, ω.map_one]
    simp⟩

theorem normalOutcomeLaw_ofUnitVector (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    normalOutcomeLaw Q hQ (NormalState.ofUnitVector ξ hξ) = vectorOutcomeLaw Q hQ ξ := by
  ext E hE
  rw [normalOutcomeLaw_apply Q hQ _ hE, NormalState.ofUnitVector_apply,
    vectorOutcomeLaw_apply Q hQ ξ hE]

/-! ### The projection criterion -/

private theorem mul_self_apply_eq_of_vectorOutcomeLaw_pair_zero_one
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (h : ∀ ξ : H, ‖ξ‖ = 1 → vectorOutcomeLaw Q hQ ξ {0, 1} = 1) (ξ : H) :
    (Q * Q) ξ = Q ξ := by
  let := hQ.isStarNormal
  have hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  let u : H := ‖ξ‖⁻¹ • ξ
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
  have h1 : vectorOutcomeLaw Q hQ u {0, 1} = 1 := h u hu
  have hprob : IsProbabilityMeasure (vectorOutcomeLaw Q hQ u) :=
    isProbabilityMeasure_vectorOutcomeLaw Q hQ hu
  have hnull : (Q.diagMeasure u) ((fun z : spectrum ℂ Q ↦ (z : ℂ).re) ⁻¹' {0, 1})ᶜ = 0 := by
    have hmap := Measure.map_apply
      (μ := Q.diagMeasure u) (f := fun z : spectrum ℂ Q ↦ (z : ℂ).re)
      (Complex.continuous_re.comp continuous_subtypeVal).measurable hm.compl
    rw [← Set.preimage_compl, ← hmap, ← Q.spectralPVM_diag, ← ProjValMeasure.map_diag]
    exact (prob_compl_eq_zero_iff (μ := vectorOutcomeLaw Q hQ u) hm).2 h1
  have hae : ∀ᵐ z : spectrum ℂ Q ∂(Q.diagMeasure u), (z : ℂ) * (z : ℂ) - (z : ℂ) = 0 := by
    have hae' : ∀ᵐ z : spectrum ℂ Q ∂(Q.diagMeasure u),
        z ∉ ((fun w : spectrum ℂ Q ↦ (w : ℂ).re) ⁻¹' {0, 1})ᶜ :=
      measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [hae'] with z hz
    simp only [mem_compl_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, not_not] at hz
    rw [hQ.mem_spectrum_eq_re z.property]
    rcases hz with h0 | h0 <;> simp [h0]
  let f : BoundedBorelFunction (spectrum ℂ Q) := Q.spectrumId * Q.spectrumId - Q.spectrumId
  have hnorm : ‖Q.borelCalculus f u‖ ^ 2 = 0 := by
    rw [Q.norm_sq_borelCalculus_apply f u]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [hae] with z hz
    simp [f, ContinuousLinearMap.spectrumId_apply, hz]
  have hsub : (Q * Q) u = Q u := sub_eq_zero.1 (by
    simpa [f, map_sub, map_mul, Q.borelCalculus_spectrumId] using
      norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm))
  have hscale : ξ = (‖ξ‖ : ℝ) • u := by
    simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hξ)]
  calc (Q * Q) ξ
      = (Q * Q) ((‖ξ‖ : ℝ) • u) := by conv_lhs => rw [hscale]
    _ = (‖ξ‖ : ℝ) • (Q * Q) u := ContinuousLinearMap.map_smul_of_tower (Q * Q) _ _
    _ = (‖ξ‖ : ℝ) • Q u := by rw [hsub]
    _ = Q ((‖ξ‖ : ℝ) • u) := (ContinuousLinearMap.map_smul_of_tower Q _ _).symm
    _ = Q ξ := by conv_rhs => rw [hscale]

/-- A bounded self-adjoint operator is an orthogonal projection if and only if its outcome law
is supported on `{0, 1}` in every unit-vector state. -/
theorem isStarProjection_iff_forall_vectorOutcomeLaw_pair_zero_one
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    IsStarProjection Q ↔ ∀ ξ : H, ‖ξ‖ = 1 → vectorOutcomeLaw Q hQ ξ {0, 1} = 1 := by
  let := hQ.isStarNormal
  have hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  constructor
  · intro hproj ξ hξ
    have hsub : spectrum ℂ Q ⊆ {0, 1} := hproj.isIdempotentElem.spectrum_subset ℂ
    have hpre : (fun z : spectrum ℂ Q ↦ (z : ℂ).re) ⁻¹' {0, 1} = Set.univ := by
      ext z
      simp only [mem_preimage, mem_univ, iff_true, mem_insert_iff, mem_singleton_iff]
      rcases hsub z.property with h0 | h1
      · exact .inl (by simp [h0])
      · exact .inr (by simp [Set.mem_singleton_iff.1 h1])
    rw [vectorOutcomeLaw, realSpectralPVM, ProjValMeasure.map_diag,
      Measure.map_apply (f := fun z : spectrum ℂ Q ↦ (z : ℂ).re)
        (Complex.continuous_re.comp continuous_subtypeVal).measurable hm,
      hpre, Q.spectralPVM.diag_univ ξ]
    have h : ‖ξ‖ₑ = 1 := by
      rw [eNorm_eq_nnNorm]
      exact_mod_cast (NNReal.eq (by simpa using hξ : (‖ξ‖₊ : ℝ) = (1 : NNReal)))
    simp [h]
  · intro h
    exact ⟨ContinuousLinearMap.ext (mul_self_apply_eq_of_vectorOutcomeLaw_pair_zero_one Q hQ h),
      hQ⟩

/-- A bounded self-adjoint operator is an orthogonal projection if and only if its outcome law
is supported on `{0, 1}` in every normal state. -/
theorem isStarProjection_iff_forall_normalOutcomeLaw_pair_zero_one
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    IsStarProjection Q ↔ ∀ ω : NormalState H, normalOutcomeLaw Q hQ ω {0, 1} = 1 := by
  let := hQ.isStarNormal
  have hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  constructor
  · intro hproj ω
    have hsub : spectrum ℂ Q ⊆ {0, 1} := hproj.isIdempotentElem.spectrum_subset ℂ
    have hpre : (fun z : spectrum ℂ Q ↦ (z : ℂ).re) ⁻¹' {0, 1} = Set.univ := by
      ext z
      simp only [mem_preimage, mem_univ, iff_true, mem_insert_iff, mem_singleton_iff]
      rcases hsub z.property with h0 | h1
      · exact .inl (by simp [h0])
      · exact .inr (by simp [Set.mem_singleton_iff.1 h1])
    rw [normalOutcomeLaw_apply Q hQ ω hm]
    have hproj1 : (realSpectralPVM Q hQ).proj {0, 1} hm = 1 := by
      rw [realSpectralPVM, ProjValMeasure.map_proj]
      exact (Q.spectralPVM.proj_congr hpre _ MeasurableSet.univ).trans Q.spectralPVM.proj_univ
    have hone : (⟨(realSpectralPVM Q hQ).proj {0, 1} hm, VonNeumannAlgebra.mem_top⟩ :
        (⊤ : VonNeumannAlgebra H).toStarSubalgebra) = 1 := Subtype.ext hproj1
    rw [hone, ω.map_one]
    simp
  · intro h
    refine (isStarProjection_iff_forall_vectorOutcomeLaw_pair_zero_one Q hQ).2 fun ξ hξ ↦ ?_
    rw [← normalOutcomeLaw_ofUnitVector Q hQ ξ hξ]
    exact h (NormalState.ofUnitVector ξ hξ)

/-! ### Counterexamples to the all-events `{0, 1}` predicate -/

private noncomputable def maximallyMixedStateFin2 :
    NormalState (EuclideanSpace ℂ (Fin 2)) where
  toLinearMap :=
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    (2⁻¹ : ℂ) • ((⊤ : VonNeumannAlgebra _).innerLinearMap e₀ e₀ +
      (⊤ : VonNeumannAlgebra _).innerLinearMap e₁ e₁)
  map_nonneg x hx := by
    dsimp only
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have h0 : 0 ≤ ((⊤ : VonNeumannAlgebra _).innerLinearMap e₀ e₀ x).re ∧
        ((⊤ : VonNeumannAlgebra _).innerLinearMap e₀ e₀ x).im = 0 :=
      (NormalState.ofUnitVector e₀ (by simp [e₀])).map_nonneg x hx
    have h1 : 0 ≤ ((⊤ : VonNeumannAlgebra _).innerLinearMap e₁ e₁ x).re ∧
        ((⊤ : VonNeumannAlgebra _).innerLinearMap e₁ e₁ x).im = 0 :=
      (NormalState.ofUnitVector e₁ (by simp [e₁])).map_nonneg x hx
    rw [VonNeumannAlgebra.innerLinearMap_apply] at h0 h1
    simp only [LinearMap.smul_apply, LinearMap.add_apply, VonNeumannAlgebra.innerLinearMap_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    norm_num
    exact ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩
  map_one' := by
    dsimp only
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    simp only [LinearMap.smul_apply, LinearMap.add_apply, VonNeumannAlgebra.innerLinearMap_apply,
      smul_eq_mul]
    change (2⁻¹ : ℂ) * (⟪e₀, (1 : _ →L[ℂ] _) e₀⟫_ℂ + ⟪e₁, (1 : _ →L[ℂ] _) e₁⟫_ℂ) = 1
    simp [inner_self_eq_norm_sq_to_K, e₀, e₁]
    norm_num
  isNormal := by
    rw [VonNeumannAlgebra.isNormalFunctional_def]
    intro ι _ _ _ x y hmono hlim
    dsimp only
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have h0 := (VonNeumannAlgebra.isNormalFunctional_innerLinearMap ⊤ e₀ e₀).tendsto hmono hlim
    have h1 := (VonNeumannAlgebra.isNormalFunctional_innerLinearMap ⊤ e₁ e₁).tendsto hmono hlim
    simpa only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul] using
      (h0.add h1).const_mul (2⁻¹ : ℂ)

private theorem maximallyMixedStateFin2_apply
    (x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).toStarSubalgebra) :
    maximallyMixedStateFin2 x =
      (2⁻¹ : ℂ) * (⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
          (x : _ →L[ℂ] _) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))⟫_ℂ +
        ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ),
          (x : _ →L[ℂ] _) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))⟫_ℂ) := by
  change ((2⁻¹ : ℂ) • ((⊤ : VonNeumannAlgebra _).innerLinearMap
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) +
    (⊤ : VonNeumannAlgebra _).innerLinearMap
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))) x = _
  simp only [LinearMap.smul_apply, LinearMap.add_apply, VonNeumannAlgebra.innerLinearMap_apply,
    smul_eq_mul]

private theorem realSpectralPVM_proj_one_eq_of_eigenvectors {Q : EuclideanSpace ℂ (Fin 2) →L[ℂ]
    EuclideanSpace ℂ (Fin 2)} (hQ : IsSelfAdjoint Q)
    (hQe₀ : Q (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1)
    (hQe₁ : Q (EuclideanSpace.single 1 1) = 0) :
    (realSpectralPVM Q hQ).proj {1} (measurableSet_singleton 1) = Q := by
  let := hQ.isStarNormal
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hpre : (fun z : spectrum ℂ Q ↦ (z : ℂ).re) ⁻¹' {1} =
      ((↑) : spectrum ℂ Q → ℂ) ⁻¹' {(1 : ℂ)} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun hre ↦ by rw [hQ.mem_spectrum_eq_re z.property, hre]; simp, fun hz ↦ by simp [hz]⟩
  have hpe₀ : (realSpectralPVM Q hQ).proj {1} (measurableSet_singleton 1) e₀ = e₀ := by
    have hmem := (Q.spectralPVM_proj_preimage_singleton_apply_eq_self_iff (1 : ℂ) e₀).2
      (by simpa [e₀] using hQe₀)
    rw [realSpectralPVM, ProjValMeasure.map_proj]
    have hcong := Q.spectralPVM.proj_congr hpre
      ((Complex.continuous_re.comp continuous_subtypeVal).measurable (measurableSet_singleton 1))
      (by measurability)
    exact (congrArg (fun T : _ →L[ℂ] _ ↦ T e₀) hcong).trans hmem
  have hpe₁ : (realSpectralPVM Q hQ).proj {1} (measurableSet_singleton 1) e₁ = 0 := by
    have horth_eq := Q.spectralPVM.proj_mul_eq_zero_of_disjoint
      (B := ((↑) : spectrum ℂ Q → ℂ) ⁻¹' {(1 : ℂ)})
      (C := ((↑) : spectrum ℂ Q → ℂ) ⁻¹' {(0 : ℂ)})
      (by measurability) (by measurability)
      (disjoint_left.2 fun _ h1 h0 ↦ by
        have : (1 : ℂ) = 0 := h1.symm.trans h0
        norm_num at this)
    have hmem₀ := (Q.spectralPVM_proj_preimage_singleton_apply_eq_self_iff (0 : ℂ) e₁).2
      (by simpa [e₁] using hQe₁)
    rw [realSpectralPVM, ProjValMeasure.map_proj]
    have hcong := Q.spectralPVM.proj_congr hpre
      ((Complex.continuous_re.comp continuous_subtypeVal).measurable (measurableSet_singleton 1))
      (by measurability)
    rw [congrArg (fun T : _ →L[ℂ] _ ↦ T e₁) hcong, ← hmem₀,
      ← ContinuousLinearMap.comp_apply,
      show (Q.spectralPVM.proj _ _).comp (Q.spectralPVM.proj _ _) =
        Q.spectralPVM.proj _ _ * Q.spectralPVM.proj _ _ from rfl,
      horth_eq]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = (v 0) • e₀ + (v 1) • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
  rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hpe₀, hpe₁, hQe₀, hQe₁]

/-- On `ℂ²`, there exist an orthogonal projection `Q` and a normal state `ω` (the maximally mixed
state `I / 2`) for which the probability of `{1}` is `1 / 2`, hence not in `{0, 1}`. -/
theorem exists_isStarProjection_normalOutcomeLaw_not_mem_zero_one :
    ∃ (Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (hQ : IsSelfAdjoint Q)
      (ω : NormalState (EuclideanSpace ℂ (Fin 2))),
      IsStarProjection Q ∧ normalOutcomeLaw Q hQ ω {1} ∉ ({0, 1} : Set ℝ≥0∞) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  let Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := U.starProjection
  have hQproj : IsStarProjection Q := isStarProjection_starProjection
  have hQ : IsSelfAdjoint Q := hQproj.isSelfAdjoint
  have hQe₀ : Q e₀ = e₀ := Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span (by simp))
  have hQe₁ : Q e₁ = 0 := (Submodule.starProjection_apply_eq_zero_iff U).2 <|
    (Submodule.mem_orthogonal U e₁).2 fun _ hu ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      simp [inner_smul_left, horth]
  have hval : normalOutcomeLaw Q hQ maximallyMixedStateFin2 {1} = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [normalOutcomeLaw_apply Q hQ _ (measurableSet_singleton 1)]
    have hproj1 := realSpectralPVM_proj_one_eq_of_eigenvectors hQ hQe₀ hQe₁
    have heval : maximallyMixedStateFin2
        ⟨(realSpectralPVM Q hQ).proj {1} (measurableSet_singleton 1),
          VonNeumannAlgebra.mem_top⟩ =
        (2⁻¹ : ℂ) * (⟪e₀, Q e₀⟫_ℂ + ⟪e₁, Q e₁⟫_ℂ) := by
      rw [maximallyMixedStateFin2_apply, hproj1]
    rw [heval, hQe₀, hQe₁, inner_zero_right, add_zero, inner_self_eq_norm_sq_to_K]
    simp [e₀]
  refine ⟨Q, hQ, maximallyMixedStateFin2, hQproj, ?_⟩
  rw [hval]
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨(ENNReal.ofReal_pos.2 (by norm_num)).ne', fun h ↦ by
    have := congrArg ENNReal.toReal h; norm_num at this⟩

omit [CompleteSpace H] in
private theorem eq_two_of_mem_spectrum_two_smul_one
    (z : spectrum ℂ ((2 : ℂ) • (1 : H →L[ℂ] H))) : (z : ℂ) = 2 := by
  by_contra hne
  apply spectrum.mem_iff.1 z.property
  have hsub : (algebraMap ℂ (H →L[ℂ] H)) (z : ℂ) - (2 : ℂ) • (1 : H →L[ℂ] H) =
      algebraMap ℂ (H →L[ℂ] H) ((z : ℂ) - 2) := by
    simp only [map_sub, Algebra.algebraMap_eq_smul_one]
  rw [hsub]
  exact (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne)).map (algebraMap ℂ (H →L[ℂ] H))

/-- On any nontrivial complex Hilbert space `H`, the self-adjoint operator `Q = 2 • 1` is not a
projection, yet its outcome law takes values only in `{0, 1}` on every Borel set in every normal
state. -/
theorem normalOutcomeLaw_two_smul_one_mem_zero_one [Nontrivial H] :
    ∃ hQ : IsSelfAdjoint ((2 : ℂ) • (1 : H →L[ℂ] H)),
      ¬ IsStarProjection ((2 : ℂ) • (1 : H →L[ℂ] H)) ∧
      ∀ (ω : NormalState H) {E : Set ℝ}, MeasurableSet E →
        normalOutcomeLaw ((2 : ℂ) • (1 : H →L[ℂ] H)) hQ ω E ∈ ({0, 1} : Set ℝ≥0∞) := by
  have hQ : IsSelfAdjoint ((2 : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [IsSelfAdjoint, star_smul, star_one]; norm_num
  refine ⟨hQ, ?_, ?_⟩
  · intro hproj
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have heq := congrArg (fun T : H →L[ℂ] H ↦ T v) hproj.isIdempotentElem
    have h42 : (4 : ℂ) • v = (2 : ℂ) • v := by
      have : ((2 : ℂ) • (1 : H →L[ℂ] H) * (2 : ℂ) • (1 : H →L[ℂ] H)) =
          (4 : ℂ) • (1 : H →L[ℂ] H) := by
        rw [smul_mul_smul_comm, mul_one]; norm_num
      rw [this] at heq
      simpa using heq
    have h2 : (2 : ℂ) • v = 0 := by
      simpa only [← sub_smul, show (4 : ℂ) - 2 = 2 by norm_num, sub_self] using
        congrArg (· - (2 : ℂ) • v) h42
    exact hv ((smul_eq_zero.1 h2).resolve_left (by norm_num))
  · intro ω E hE
    let := hQ.isStarNormal
    rw [normalOutcomeLaw_apply _ hQ ω hE]
    by_cases h2 : (2 : ℝ) ∈ E
    · have hpre : (fun z : spectrum ℂ ((2 : ℂ) • (1 : H →L[ℂ] H)) ↦ (z : ℂ).re) ⁻¹' E =
          Set.univ := by ext z; simp [eq_two_of_mem_spectrum_two_smul_one z, h2]
      have h1 : (⟨(realSpectralPVM _ hQ).proj E hE, VonNeumannAlgebra.mem_top⟩ :
          (⊤ : VonNeumannAlgebra H).toStarSubalgebra) = 1 :=
        Subtype.ext (by
          rw [realSpectralPVM, ProjValMeasure.map_proj]
          exact (((2 : ℂ) • (1 : H →L[ℂ] H)).spectralPVM.proj_congr hpre _
            MeasurableSet.univ).trans ((2 : ℂ) • (1 : H →L[ℂ] H)).spectralPVM.proj_univ)
      rw [h1, ω.map_one]; simp
    · have hpre : (fun z : spectrum ℂ ((2 : ℂ) • (1 : H →L[ℂ] H)) ↦ (z : ℂ).re) ⁻¹' E =
          ∅ := by ext z; simp [eq_two_of_mem_spectrum_two_smul_one z, h2]
      have h0 : (⟨(realSpectralPVM _ hQ).proj E hE, VonNeumannAlgebra.mem_top⟩ :
          (⊤ : VonNeumannAlgebra H).toStarSubalgebra) = 0 :=
        Subtype.ext (by
          rw [realSpectralPVM, ProjValMeasure.map_proj]
          exact (((2 : ℂ) • (1 : H →L[ℂ] H)).spectralPVM.proj_congr hpre _
            MeasurableSet.empty).trans ((2 : ℂ) • (1 : H →L[ℂ] H)).spectralPVM.proj_empty)
      rw [h0, ω.map_zero]; simp

end SpectralOutcomeLaws

end TauCeti
