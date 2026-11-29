/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.PDE.FullyNonlinear.AdmissiblePair
public import TauCeti.Analysis.Matrix.Eigenvalues.SpectralFunction.ContDiff
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Segment
import TauCeti.Analysis.Convex.SpectralFunction
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Affine

/-!
# Linearization of admissible spectral functions

Along a segment of Hermitian matrices with admissible spectrum, the difference of an admissible
spectral function is given by integrating its derivative along the segment. The resulting linear
functional depends continuously on the endpoints.
-/

public section

noncomputable section

open AffineMap MeasureTheory Set
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace TauCeti

private theorem hadamardFactor_eq_intervalIntegral_lineMap {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : V → ℝ) (A B : V) :
    hadamardFactor g A B = ∫ t in (0 : ℝ)..1, fderiv ℝ g (lineMap A B t) := by
  have h := congrFun (hadamardFactor_eq_integral_Icc g A) B
  rw [h, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp only [lineMap_apply_module', add_comm A]

private theorem continuousOn_fderiv_lineMap {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V} {g : V → ℝ}
    (ho : IsOpen S) (hc : Convex ℝ S) (hd : ContDiffOn ℝ 1 g S) {A B : V}
    (hA : A ∈ S) (hB : B ∈ S) :
    ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (lineMap A B t)) (Icc 0 1) :=
  (hd.continuousOn_fderiv_of_isOpen ho le_rfl).comp lineMap_continuous.continuousOn
    fun _ ht ↦ hc.segment_subset hA hB (lineMap_mem_segment ℝ A B ht)

private theorem hadamardFactor_sub_on {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {g : V → ℝ} (ho : IsOpen S) (hc : Convex ℝ S)
    (hd : ContDiffOn ℝ 1 g S) {A B : V} (hA : A ∈ S) (hB : B ∈ S) :
    hadamardFactor g A B (B - A) = g B - g A := by
  have hdc := hd.continuousOn_fderiv_of_isOpen ho le_rfl
  have hi := (continuousOn_fderiv_lineMap ho hc hd hA hB).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  rw [hadamardFactor_eq_intervalIntegral_lineMap, ContinuousLinearMap.intervalIntegral_apply hi]
  exact ((hc.starConvex hA).sub_eq_intervalIntegral_lineMap_apply hdc (fun C hC ↦
    (((hd.contDiffAt (ho.mem_nhds hC)).differentiableAt one_ne_zero).hasFDerivAt).hasFDerivWithinAt)
    hB).symm

private theorem continuousOn_hadamardFactor_on {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V} {g : V → ℝ}
    (ho : IsOpen S) (hc : Convex ℝ S) (hd : ContDiffOn ℝ 1 g S) :
    ContinuousOn (fun p : V × V ↦ hadamardFactor g p.1 p.2) (S ×ˢ S) := by
  simp only [hadamardFactor_eq_intervalIntegral_lineMap]
  apply continuousOn_parametric_intervalIntegral_of_continuousOn
  have hprod : Continuous (fun p : (V × V) × ℝ ↦ (p.1.1, p.1.2, p.2)) := by fun_prop
  have hcont : Continuous (fun p : (V × V) × ℝ ↦ lineMap p.1.1 p.1.2 p.2) :=
    lineMap_continuous_uncurry.comp hprod
  refine (hd.continuousOn_fderiv_of_isOpen ho le_rfl).comp hcont.continuousOn
    fun p hp ↦ hc.segment_subset hp.1.1 hp.1.2 ?_
  exact lineMap_mem_segment ℝ _ _ (by simpa only [uIcc_of_le zero_le_one] using hp.2)

private theorem hadamardFactor_apply_eq_intervalIntegral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → ℝ} {A B H : V}
    (hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (lineMap A B t)) (Icc 0 1)) :
    hadamardFactor g A B H = ∫ t in (0 : ℝ)..1, fderiv ℝ g (lineMap A B t) H := by
  rw [hadamardFactor_eq_intervalIntegral_lineMap]
  exact ContinuousLinearMap.intervalIntegral_apply
    (hcont.intervalIntegrable_of_Icc zero_le_one) H

private theorem continuousOn_fderiv_lineMap_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → ℝ} {A B H : V}
    (hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (lineMap A B t)) (Icc 0 1)) :
    ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (lineMap A B t) H) (Icc 0 1) :=
  (ContinuousLinearMap.apply ℝ ℝ H).continuous.comp_continuousOn hcont

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  {Γ : Set (Fin (Fintype.card ι) → ℝ)} {f : (Fin (Fintype.card ι) → ℝ) → ℝ}

local notation "Hermitian" => selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)

omit [DecidableEq ι] in
private theorem indicator_comp_perm (hf : IsAdmissiblePair Γ f)
    (σ : Equiv.Perm (Fin (Fintype.card ι))) (μ : Fin (Fintype.card ι) → ℝ) :
    (Γ.indicator f) (μ ∘ σ) = (Γ.indicator f) μ := by
  classical
  have hmem : μ ∘ σ ∈ Γ ↔ μ ∈ Γ := by
    refine ⟨fun h ↦ ?_, hf.isAdmissibleCone.comp_perm_mem σ⟩
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
      hf.isAdmissibleCone.comp_perm_mem σ.symm h
  by_cases h : μ ∈ Γ
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), hf.apply_comp_perm σ h]
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' ↦ h (hmem.mp h'))]

omit [DecidableEq ι] in
private theorem contDiffOn_indicator (hf : IsAdmissiblePair Γ f) :
    ContDiffOn ℝ 1 ((Γ.indicator f)) Γ :=
  (hf.contDiffOn.of_le (by decide)).congr fun _ hμ ↦ by simp only [Set.indicator_of_mem hμ]

/-- The average derivative of an admissible spectral function along the segment from `A` to
`B`, defined using the zero extension of the scalar function outside its admissible cone. -/
def admissibleSpectralLinearization
    (Γ : Set (Fin (Fintype.card ι) → ℝ)) (f : (Fin (Fintype.card ι) → ℝ) → ℝ)
    (A B : Hermitian) : Hermitian →L[ℝ] ℝ :=
  hadamardFactor (fun C : Hermitian ↦ (Γ.indicator f) C.property.isHermitian.eigenvalues₀) A B

private theorem contDiffOn_admissibleSpectralFunction (hf : IsAdmissiblePair Γ f) :
    ContDiffOn ℝ 1 (fun C : Hermitian ↦ (Γ.indicator f) C.property.isHermitian.eigenvalues₀)
      {C | C.property.isHermitian.eigenvalues₀ ∈ Γ} :=
  (Matrix.contDiffOn_spectralFunction_iff (indicator_comp_perm hf) hf.isAdmissibleCone.isOpen
    (fun σ _ ↦ hf.isAdmissibleCone.comp_perm_mem σ)).2 (contDiffOn_indicator hf)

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

omit [DecidableEq ι] in
private theorem fderiv_indicator_eq (hf : IsAdmissiblePair Γ f)
    {μ : Fin (Fintype.card ι) → ℝ} (hμ : μ ∈ Γ) :
    fderiv ℝ ((Γ.indicator f)) μ = fderiv ℝ f μ := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hf.isAdmissibleCone.isOpen.mem_nhds hμ] with x hx
  simp only [Set.indicator_of_mem hx]

private theorem fderiv_admissibleSpectralFunction_rankOne_pos
    (hf : IsAdmissiblePair Γ f) {A : Hermitian}
    (hA : A.property.isHermitian.eigenvalues₀ ∈ Γ) {v : ι → 𝕜} (hv : v ≠ 0) :
    0 < fderiv ℝ (fun C : Hermitian ↦ (Γ.indicator f) C.property.isHermitian.eigenvalues₀) A
      ⟨Matrix.vecMulVec v (star v),
      (Matrix.posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩ := by
  obtain ⟨u, hu⟩ := A.property.isHermitian.exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  have hd := ((contDiffOn_indicator hf).contDiffAt
    (hf.isAdmissibleCone.isOpen.mem_nhds hA)).differentiableAt one_ne_zero
  rw [Matrix.fderiv_spectralFunction_selfAdjoint_apply (indicator_comp_perm hf) A hd u hu,
    fderiv_indicator_eq hf hA]
  have hq (i : Fin (Fintype.card ι)) :
      RCLike.re (star ⇑(u i) ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ ⇑(u i))) =
        ‖⟪u i, WithLp.toLp 2 v⟫_𝕜‖ ^ 2 := by
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
      Matrix.star_dotProduct v ⇑(u i), RCLike.star_def, smul_eq_mul, RCLike.conj_mul,
      RCLike.re_ofReal_pow, EuclideanSpace.inner_eq_star_dotProduct]
    rw [dotProduct_comm]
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
