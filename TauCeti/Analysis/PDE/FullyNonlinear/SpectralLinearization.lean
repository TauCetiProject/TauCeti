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
import TauCeti.Analysis.Convex.SpectralFunction
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.DotProduct
import Mathlib.Topology.Algebra.Affine

/-!
# Linearization of admissible spectral functions

Along a segment of Hermitian matrices with admissible spectrum, the difference of an admissible
spectral function is given by integrating its derivative along the segment. The resulting linear
functional depends continuously on the endpoints. Its strict rank-one positivity uses
`Matrix.fderiv_spectralFunction_selfAdjoint_apply`, Lewis's derivative formula.

## References

* A. S. Lewis, *Derivatives of spectral functions*, Math. Oper. Res. **21** (1996), 576–588,
  Theorem 1.1.
-/

public section

noncomputable section

open AffineMap MeasureTheory Set
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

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
  -- The normed submodule topology and its inherited entrywise topology coincide.
  with_unfolding_all exact h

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
  obtain ⟨u, hu⟩ := A.property.isHermitian.exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  have hlocal : Γ.indicator f =ᶠ[𝓝 A.property.isHermitian.eigenvalues₀] f := by
    filter_upwards [hf.isAdmissibleCone.isOpen.mem_nhds hA] with μ hμ
    exact Set.indicator_of_mem hμ f
  have hd := (hf.differentiableAt hA).congr_of_eventuallyEq hlocal
  rw [Matrix.fderiv_spectralFunction_selfAdjoint_apply hf.indicator_apply_comp_perm A hd u hu,
    hlocal.fderiv_eq]
  have hq (i : Fin (Fintype.card ι)) :
      RCLike.re (star ⇑(u i) ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ ⇑(u i))) =
        ‖⟪u i, WithLp.toLp 2 v⟫_𝕜‖ ^ 2 := by
    rw [Matrix.re_star_dotProduct_vecMulVec_mulVec_self, dotProduct_comm]
    exact congrArg (fun z : 𝕜 ↦ ‖z‖ ^ 2)
      (EuclideanSpace.inner_eq_star_dotProduct (u i) (WithLp.toLp 2 v)).symm
  simp_rw [hq]
  have hv' : WithLp.toLp 2 v ≠ 0 := fun h ↦ hv (WithLp.toLp_injective 2 h)
  have hpos : 0 < ∑ i, ‖⟪u i, WithLp.toLp 2 v⟫_𝕜‖ ^ 2 := by
    rw [u.sum_sq_norm_inner_right]
    exact pow_pos (norm_pos_iff.mpr hv') _
  obtain ⟨i, -, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hpos
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hf.fderiv_single_pos hA j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (hf.fderiv_single_pos hA i) hi⟩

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
    (continuousOn_fderiv_lineMap_apply hd)
    (fun t ht ↦ (hp t (Ioc_subset_Icc_self ht)).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hp 0 ⟨le_rfl, zero_le_one⟩⟩

end TauCeti
