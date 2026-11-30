/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.PDE.FullyNonlinear.AdmissiblePair.Operator
public import TauCeti.Analysis.Calculus.Hadamard.Convex
public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.Matrix
import TauCeti.Analysis.Convex.SpectralFunction
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.SpectralGradient
import Mathlib.Topology.Algebra.Affine

/-!
# Linearization of admissible spectral functions

Along a segment of Hermitian matrices with admissible spectrum, the difference of an admissible
spectral function is given by integrating its derivative along the segment. The resulting linear
functional depends continuously on the endpoints. Its strict rank-one positivity uses
`Matrix.fderiv_spectralFunction_selfAdjoint_apply_eq_re_trace`, Lewis's derivative formula.

For eigenvalues relative to a positive definite metric `G`, the same linearization is taken
between the matrices normalized by the inverse square root of `G`
(`Matrix.relativeHermitianMatrix`) and precomposed with this normalization
(`TauCeti.relativeSpectralLinearization`). It again evaluates on `B - A` as a difference of
admissible values, is strictly positive on rank-one directions, and depends continuously on
`(G, A, B)`. This is the coefficient of the linear equation satisfied by the difference of two
solutions of a fully nonlinear equation in eigenvalues relative to a varying metric.

## References

* A. S. Lewis, *Derivatives of spectral functions*, Math. Oper. Res. **21** (1996), 576–588,
  Theorem 1.1.
-/

public section

noncomputable section

open AffineMap MeasureTheory Set
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder Topology

namespace TauCeti

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  {Γ : Set (Fin (Fintype.card ι) → ℝ)} {f : (Fin (Fintype.card ι) → ℝ) → ℝ}

local notation "Hermitian" => selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)

/-- The average derivative of an admissible spectral function along the segment from `A` to
`B`, defined using the zero extension of the scalar function outside its admissible cone. -/
def admissibleSpectralLinearization
    (Γ : Set (Fin (Fintype.card ι) → ℝ)) (f : (Fin (Fintype.card ι) → ℝ) → ℝ)
    (A B : Hermitian) : Hermitian →L[ℝ] ℝ :=
  hadamardFactor (fun C : Hermitian ↦ (Γ.indicator f) C.property.isHermitian.eigenvalues₀) A B

/-- The spectral linearization is the Hadamard factor for the zero-extended spectral function. -/
theorem admissibleSpectralLinearization_def
    (Γ : Set (Fin (Fintype.card ι) → ℝ)) (f : (Fin (Fintype.card ι) → ℝ) → ℝ)
    (A B : Hermitian) :
    admissibleSpectralLinearization Γ f A B =
      hadamardFactor (fun C : Hermitian ↦ Γ.indicator f C.property.isHermitian.eigenvalues₀)
        A B := by
  unfold admissibleSpectralLinearization
  rfl

private theorem contDiffOn_admissibleSpectralFunction (hf : IsAdmissiblePair Γ f) :
    ContDiffOn ℝ 1 (fun C : Hermitian ↦ Γ.indicator f C.property.isHermitian.eigenvalues₀)
      {C : Hermitian | C.property.isHermitian.eigenvalues₀ ∈ Γ} :=
  (hf.contDiffOn_spectralFunction (𝕜 := 𝕜)).congr fun C hC ↦ by
    have hμ : C.property.isHermitian.eigenvalues₀ ∈ Γ := hC
    exact Set.indicator_of_mem hμ f

/-- The linearization on an arbitrary direction is the segment average of the spectral
derivative applied to that direction. -/
theorem IsAdmissiblePair.admissibleSpectralLinearization_apply
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ) {A B : Hermitian}
    (hA : A.property.isHermitian.eigenvalues₀ ∈ Γ)
    (hB : B.property.isHermitian.eigenvalues₀ ∈ Γ) (H : Hermitian) :
    admissibleSpectralLinearization Γ f A B H =
      ∫ t in (0 : ℝ)..1, fderiv ℝ
        (fun C : Hermitian ↦ Γ.indicator f C.property.isHermitian.eigenvalues₀)
        (lineMap A B t) H := by
  rw [admissibleSpectralLinearization_def]
  let S : Set Hermitian := {C | C.property.isHermitian.eigenvalues₀ ∈ Γ}
  have ho : IsOpen S := Matrix.isOpen_setOf_eigenvalues₀_mem hf.isAdmissibleCone.isOpen
  have hc : Convex ℝ S := Matrix.convex_setOf_eigenvalues₀_mem hconv
    (fun σ _ ↦ hf.isAdmissibleCone.comp_perm_mem σ)
  exact hadamardFactor_apply_eq_intervalIntegral
    (continuousOn_fderiv_lineMap ho hc (contDiffOn_admissibleSpectralFunction hf) hA hB)

/-- The linearization evaluates on the difference of the two matrices as the difference of their
admissible spectral values. -/
theorem IsAdmissiblePair.admissibleSpectralLinearization_sub
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ) {A B : Hermitian}
    (hA : A.property.isHermitian.eigenvalues₀ ∈ Γ)
    (hB : B.property.isHermitian.eigenvalues₀ ∈ Γ) :
    admissibleSpectralLinearization Γ f A B (B - A) =
      f B.property.isHermitian.eigenvalues₀ - f A.property.isHermitian.eigenvalues₀ := by
  let S : Set Hermitian := {C | C.property.isHermitian.eigenvalues₀ ∈ Γ}
  have ho : IsOpen S := Matrix.isOpen_setOf_eigenvalues₀_mem hf.isAdmissibleCone.isOpen
  have hc : Convex ℝ S := Matrix.convex_setOf_eigenvalues₀_mem hconv
    (fun σ _ ↦ hf.isAdmissibleCone.comp_perm_mem σ)
  have h := hadamardFactor_sub_on ho hc (contDiffOn_admissibleSpectralFunction hf) hA hB
  simp only [Set.indicator_of_mem hA, Set.indicator_of_mem hB] at h
  rw [admissibleSpectralLinearization_def]
  exact h

/-- The average linearization is continuous as a function of the two admissible endpoints. -/
theorem IsAdmissiblePair.continuousOn_admissibleSpectralLinearization
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ) :
    ContinuousOn (fun p : Hermitian × Hermitian ↦ admissibleSpectralLinearization Γ f p.1 p.2)
      ({C : Hermitian | C.property.isHermitian.eigenvalues₀ ∈ Γ} ×ˢ
        {C : Hermitian | C.property.isHermitian.eigenvalues₀ ∈ Γ}) := by
  let S : Set Hermitian := {C | C.property.isHermitian.eigenvalues₀ ∈ Γ}
  have hc : Convex ℝ S := Matrix.convex_setOf_eigenvalues₀_mem hconv
    (fun σ _ ↦ hf.isAdmissibleCone.comp_perm_mem σ)
  exact continuousOn_hadamardFactor_on
    (Matrix.isOpen_setOf_eigenvalues₀_mem hf.isAdmissibleCone.isOpen) hc
    (contDiffOn_admissibleSpectralFunction hf)

private theorem fderiv_admissibleSpectralFunction_rankOne_pos
    (hf : IsAdmissiblePair Γ f) {A : Hermitian}
    (hA : A.property.isHermitian.eigenvalues₀ ∈ Γ) {v : ι → 𝕜} (hv : v ≠ 0) :
    0 < fderiv ℝ (fun C : Hermitian ↦ (Γ.indicator f) C.property.isHermitian.eigenvalues₀) A
      ⟨Matrix.vecMulVec v (star v),
      (Matrix.posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩ := by
  let hHerm : (A : Matrix ι ι 𝕜).IsHermitian := A.property.isHermitian
  have hlocal : Γ.indicator f =ᶠ[𝓝 hHerm.eigenvalues₀] f := by
    filter_upwards [hf.isAdmissibleCone.isOpen.mem_nhds hA] with μ hμ
    exact Set.indicator_of_mem hμ f
  have hd := (hf.differentiableAt hA).congr_of_eventuallyEq hlocal
  have hpos : (hHerm.spectralGradient (Γ.indicator f)).PosDef :=
    hHerm.posDef_spectralGradient (fun i ↦ by
      rw [hlocal.fderiv_eq]
      exact hf.fderiv_single_pos hA i)
  rw [Matrix.fderiv_spectralFunction_selfAdjoint_apply_eq_re_trace
    hf.indicator_apply_comp_perm A hd]
  simp only [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  rw [dotProduct_comm]
  exact hpos.re_dotProduct_pos hv

/-- The averaged spectral derivative is strictly positive on nonzero rank-one
positive semidefinite directions. -/
theorem IsAdmissiblePair.admissibleSpectralLinearization_rankOne_pos
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ) {A B : Hermitian}
    (hA : A.property.isHermitian.eigenvalues₀ ∈ Γ)
    (hB : B.property.isHermitian.eigenvalues₀ ∈ Γ) {v : ι → 𝕜} (hv : v ≠ 0) :
    0 < admissibleSpectralLinearization Γ f A B
      ⟨Matrix.vecMulVec v (star v),
      (Matrix.posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩ := by
  let S : Set Hermitian := {C | C.property.isHermitian.eigenvalues₀ ∈ Γ}
  let g : Hermitian → ℝ := fun C ↦ (Γ.indicator f) C.property.isHermitian.eigenvalues₀
  let H : Hermitian :=
    ⟨Matrix.vecMulVec v (star v),
      (Matrix.posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩
  have hc : Convex ℝ S := Matrix.convex_setOf_eigenvalues₀_mem hconv
    (fun σ _ ↦ hf.isAdmissibleCone.comp_perm_mem σ)
  have hseg : MapsTo (lineMap A B) (Icc (0 : ℝ) 1) S :=
    fun _ ht ↦ hc.segment_subset hA hB (lineMap_mem_segment ℝ A B ht)
  have hd : ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (lineMap A B t)) (Icc 0 1) :=
    continuousOn_fderiv_lineMap
      (Matrix.isOpen_setOf_eigenvalues₀_mem hf.isAdmissibleCone.isOpen) hc
      (contDiffOn_admissibleSpectralFunction hf) hA hB
  unfold admissibleSpectralLinearization
  -- Evaluate the operator integral on the fixed rank-one direction.
  change 0 < hadamardFactor g A B H
  rw [hadamardFactor_apply_eq_intervalIntegral hd]
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < fderiv ℝ g (lineMap A B t) H :=
    fderiv_admissibleSpectralFunction_rankOne_pos hf (hseg ht) hv
  exact intervalIntegral.integral_pos zero_lt_one
    (hd.clm_apply continuousOn_const)
    (fun t ht ↦ (hp t (Ioc_subset_Icc_self ht)).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hp 0 ⟨le_rfl, zero_le_one⟩⟩

/-! ### Linearization relative to a metric -/

/-- The average derivative of an admissible function of the eigenvalues relative to the metric
with Gram matrix `G`, along the segment from `A` to `B`: the linearization between the normalized
matrices `Matrix.relativeHermitianMatrix G A` and `Matrix.relativeHermitianMatrix G B`, applied
after normalizing the direction in the same way. -/
def relativeSpectralLinearization
    (Γ : Set (Fin (Fintype.card ι) → ℝ)) (f : (Fin (Fintype.card ι) → ℝ) → ℝ)
    (G : Matrix ι ι 𝕜) (A B : Hermitian) : Hermitian →L[ℝ] ℝ :=
  (admissibleSpectralLinearization Γ f (Matrix.relativeHermitianMatrix G A)
    (Matrix.relativeHermitianMatrix G B)).comp
    (LinearMap.toContinuousLinearMap (Matrix.selfAdjointConjugate ℝ ((CFC.sqrt G)⁻¹)ᴴ))

/-- The normalizing congruence, as a continuous linear map, is `Matrix.relativeHermitianMatrix`. -/
private theorem toContinuousLinearMap_selfAdjointConjugate_apply (G : Matrix ι ι 𝕜)
    (H : Hermitian) :
    LinearMap.toContinuousLinearMap (Matrix.selfAdjointConjugate ℝ ((CFC.sqrt G)⁻¹)ᴴ) H =
      Matrix.relativeHermitianMatrix G H := by
  ext1
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.coe_selfAdjointConjugate_apply,
    Matrix.coe_relativeHermitianMatrix, Matrix.conjTranspose_conjTranspose]

/-- The relative linearization applies the linearization between the normalized endpoints to the
normalized direction. -/
theorem relativeSpectralLinearization_apply
    (Γ : Set (Fin (Fintype.card ι) → ℝ)) (f : (Fin (Fintype.card ι) → ℝ) → ℝ)
    (G : Matrix ι ι 𝕜) (A B H : Hermitian) :
    relativeSpectralLinearization Γ f G A B H =
      admissibleSpectralLinearization Γ f (Matrix.relativeHermitianMatrix G A)
        (Matrix.relativeHermitianMatrix G B) (Matrix.relativeHermitianMatrix G H) := by
  rw [relativeSpectralLinearization, ContinuousLinearMap.comp_apply,
    toContinuousLinearMap_selfAdjointConjugate_apply]

/-- The relative linearization evaluates on `B - A` as the difference of the admissible values of
the relative spectra of `B` and `A`. -/
theorem IsAdmissiblePair.relativeSpectralLinearization_sub
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ) {G : Matrix ι ι 𝕜} {A B : Hermitian}
    (hA : (Matrix.relativeHermitianMatrix G A).property.isHermitian.eigenvalues₀ ∈ Γ)
    (hB : (Matrix.relativeHermitianMatrix G B).property.isHermitian.eigenvalues₀ ∈ Γ) :
    relativeSpectralLinearization Γ f G A B (B - A) =
      f (Matrix.relativeHermitianMatrix G B).property.isHermitian.eigenvalues₀ -
        f (Matrix.relativeHermitianMatrix G A).property.isHermitian.eigenvalues₀ := by
  rw [relativeSpectralLinearization_apply, Matrix.relativeHermitianMatrix_sub]
  exact hf.admissibleSpectralLinearization_sub hconv hA hB

/-- For a positive definite metric, the relative linearization is strictly positive on nonzero
rank-one positive semidefinite directions. -/
theorem IsAdmissiblePair.relativeSpectralLinearization_rankOne_pos
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ) {G : Matrix ι ι 𝕜} (hG : G.PosDef)
    {A B : Hermitian}
    (hA : (Matrix.relativeHermitianMatrix G A).property.isHermitian.eigenvalues₀ ∈ Γ)
    (hB : (Matrix.relativeHermitianMatrix G B).property.isHermitian.eigenvalues₀ ∈ Γ)
    {v : ι → 𝕜} (hv : v ≠ 0) :
    0 < relativeSpectralLinearization Γ f G A B
      ⟨Matrix.vecMulVec v (star v),
      (Matrix.posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩ := by
  let N : Matrix ι ι 𝕜 := ((CFC.sqrt G)⁻¹)ᴴ
  have hN : IsUnit N := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose, isUnit_star,
      Matrix.isUnit_nonsing_inv_det_iff]
    exact hG.isUnit_det_sqrt
  have hw : N *ᵥ v ≠ 0 := fun h ↦
    hv (Matrix.mulVec_injective_iff_isUnit.mpr hN (h.trans (Matrix.mulVec_zero N).symm))
  have hH : Matrix.relativeHermitianMatrix G
      ⟨Matrix.vecMulVec v (star v),
        (Matrix.posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩ =
      ⟨Matrix.vecMulVec (N *ᵥ v) (star (N *ᵥ v)),
        (Matrix.posSemidef_vecMulVec_self_star _).isHermitian.isSelfAdjoint⟩ :=
    Subtype.ext (Matrix.coe_relativeHermitianMatrix_vecMulVec G v)
  rw [relativeSpectralLinearization_apply, hH]
  exact hf.admissibleSpectralLinearization_rankOne_pos hconv hA hB hw

/-- The relative linearization depends continuously on the metric and the two endpoints, where
the metric is positive definite and both relative spectra are admissible. -/
theorem IsAdmissiblePair.continuousOn_relativeSpectralLinearization
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ) :
    ContinuousOn
      (fun p : Matrix ι ι 𝕜 × Hermitian × Hermitian ↦
        relativeSpectralLinearization Γ f p.1 p.2.1 p.2.2)
      {p | p.1.PosDef ∧
        (Matrix.relativeHermitianMatrix p.1 p.2.1).property.isHermitian.eigenvalues₀ ∈ Γ ∧
        (Matrix.relativeHermitianMatrix p.1 p.2.2).property.isHermitian.eigenvalues₀ ∈ Γ} := by
  set S := {p : Matrix ι ι 𝕜 × Hermitian × Hermitian | p.1.PosDef ∧
    (Matrix.relativeHermitianMatrix p.1 p.2.1).property.isHermitian.eigenvalues₀ ∈ Γ ∧
    (Matrix.relativeHermitianMatrix p.1 p.2.2).property.isHermitian.eigenvalues₀ ∈ Γ}
  have hrel (g : Matrix ι ι 𝕜 × Hermitian × Hermitian → Hermitian) (hg : Continuous g) :
      ContinuousOn (fun p ↦ Matrix.relativeHermitianMatrix p.1 (g p)) S :=
    Matrix.continuousOn_relativeHermitianMatrix.comp (continuous_fst.prodMk hg).continuousOn
      fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩
  have hlin : ContinuousOn (fun p : Matrix ι ι 𝕜 × Hermitian × Hermitian ↦
      admissibleSpectralLinearization Γ f (Matrix.relativeHermitianMatrix p.1 p.2.1)
        (Matrix.relativeHermitianMatrix p.1 p.2.2)) S :=
    (hf.continuousOn_admissibleSpectralLinearization hconv).comp
      ((hrel _ (continuous_fst.comp continuous_snd)).prodMk
        (hrel _ (continuous_snd.comp continuous_snd))) fun _ hp ↦ ⟨hp.2.1, hp.2.2⟩
  have hnorm : ContinuousOn (fun p : Matrix ι ι 𝕜 × Hermitian × Hermitian ↦
      LinearMap.toContinuousLinearMap (Matrix.selfAdjointConjugate ℝ ((CFC.sqrt p.1)⁻¹)ᴴ)) S := by
    refine continuousOn_clm_apply.mpr fun H ↦ (hrel (fun _ ↦ H) continuous_const).congr ?_
    exact fun p _ ↦ toContinuousLinearMap_selfAdjointConjugate_apply p.1 H
  exact hlin.clm_comp hnorm

end TauCeti
