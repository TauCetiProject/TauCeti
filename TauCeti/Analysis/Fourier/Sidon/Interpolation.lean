/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Dual

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Sidon bounds and interpolation by measures

A continuous scalar family has a Sidon bound when the sum of the absolute values of its
coefficients is controlled by the uniform norm of each finite linear combination.
On a compact Hausdorff space this is equivalent to interpolating every family of values in
the closed unit disk by the moments of a regular complex measure with bounded total variation.
The interpolation criterion applies in particular to the integer characters of the circle.

This is the harmonic-analysis notion of a Sidon family, distinct from the additive-combinatorial
Sidon property. Coefficients are finitely supported on the selected index set, which may be
uncountable. The bound and the interpolation statement include the empty family and bound zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Definition 6.5.2 and the interpolation argument in the proof of Theorem 6.5.5.

The representation of continuous functionals by measures is supplied by
`MeasureTheory.VectorMeasure.regularSubmodule.dualEquiv`. The descent of the coefficient
functional through synthesis follows the quotient construction in
`TauCeti.exists_norm_lt_and_forall_apply_eq_iff`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti

variable {K ι : Type*} [TopologicalSpace K] [CompactSpace K]

/-- A Sidon bound for a continuous family on the index set `Λ`: the coefficient `ℓ¹` norm
of every finite linear combination is at most `C` times its uniform norm. -/
def FamilySidonBound (φ : ι → C(K, ℂ)) (Λ : Set ι) (C : ℝ≥0) : Prop :=
  ∀ a : Λ →₀ ℂ, a.sum (fun _ z ↦ ‖z‖) ≤
    (C : ℝ) * ‖Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i) a‖

/-- Equivalently, a Sidon bound can be tested on arbitrary finite subsets of the selected
indices, without specifying the support of the coefficients. -/
theorem familySidonBound_iff_forall_finset (φ : ι → C(K, ℂ)) (Λ : Set ι) (C : ℝ≥0) :
    FamilySidonBound φ Λ C ↔ ∀ (s : Finset Λ) (a : Λ → ℂ),
      ∑ i ∈ s, ‖a i‖ ≤ (C : ℝ) * ‖∑ i ∈ s, a i • φ i‖ := by
  classical
  constructor
  · intro h s a
    let b := Finsupp.onFinset s (fun i ↦ if i ∈ s then a i else 0) (by
      intro i hi
      by_contra hs
      simp [hs] at hi)
    simpa [b, Finsupp.linearCombination_apply, Finsupp.sum_onFinset, apply_ite] using h b
  · intro h a
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using h a.support a

/-- Restricting the index set preserves any Sidon bound. -/
theorem FamilySidonBound.mono {φ : ι → C(K, ℂ)} {Λ Γ : Set ι} {C : ℝ≥0}
    (h : FamilySidonBound φ Γ C) (hΛ : Λ ⊆ Γ) : FamilySidonBound φ Λ C := by
  classical
  intro a
  let e : Λ ↪ Γ := ⟨fun i ↦ ⟨i, hΛ i.property⟩, fun i j hij ↦
    Subtype.ext (congrArg (fun x : Γ ↦ (x : ι)) hij)⟩
  have he (i : Λ) : ((e i : Γ) : ι) = i := rfl
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum_embDomain, he] using h (a.embDomain e)

/-- The harmonic Sidon bound for the integer characters of the period-one circle. -/
abbrev SidonBound (Λ : Set ℤ) (C : ℝ≥0) : Prop :=
  FamilySidonBound (AddCircle.fourier (T := 1)) Λ C

variable [T2Space K] [MeasurableSpace K] [BorelSpace K]

/-- A Sidon family interpolates every closed-unit-disk-valued family by a regular complex
measure whose total variation is at most the Sidon bound. -/
theorem FamilySidonBound.exists_interpolating_measure {φ : ι → C(K, ℂ)} {Λ : Set ι}
    {C : ℝ≥0} (h : FamilySidonBound φ Λ C) (u : Λ → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∃ μ : VectorMeasure K ℂ, μ.variation.Regular ∧ μ.variation Set.univ ≤ C ∧
      ∀ i : Λ, (∫ᵛ t, φ i t ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = u i := by
  classical
  let L := Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i)
  let l := Finsupp.linearCombination ℂ u
  have hl (a : Λ →₀ ℂ) : ‖l a‖ ≤ (C : ℝ) * ‖L a‖ := by
    calc
      ‖l a‖ ≤ a.sum (fun _ z ↦ ‖z‖) := by
        simp only [l, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hu i))
      _ ≤ (C : ℝ) * ‖L a‖ := h a
  have hker : LinearMap.ker L ≤ LinearMap.ker l := by
    intro a ha
    apply LinearMap.mem_ker.2
    apply norm_le_zero_iff.1
    simpa [LinearMap.mem_ker.1 ha] using hl a
  let ψ : LinearMap.range L →ₗ[ℂ] ℂ :=
    (LinearMap.ker L).liftQ l hker ∘ₗ L.quotKerEquivRange.symm.toLinearMap
  have hψ (a : Λ →₀ ℂ) : ψ ⟨L a, LinearMap.mem_range_self L a⟩ = l a := by
    simp [ψ, LinearMap.quotKerEquivRange_symm_apply_image]
  have hψC : ∀ w, ‖ψ w‖ ≤ (C : ℝ) * ‖w‖ := by
    rintro ⟨_, a, rfl⟩
    rw [hψ]
    exact hl a
  obtain ⟨f, hf, hfn⟩ := exists_extension_norm_eq (LinearMap.range L) (ψ.mkContinuous C hψC)
  have hfC : ‖f‖ ≤ C := hfn.trans_le
    (ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg hψC)
  let μ := (VectorMeasure.regularSubmodule.dualEquiv K ℂ).symm f
  refine ⟨μ, (VectorMeasure.mem_regularSubmodule.1 μ.property), ?_, fun i ↦ ?_⟩
  · have hμ : μ.val.variation.real Set.univ ≤ C := by
      rw [← VectorMeasure.regularSubmodule.norm_def,
        (VectorMeasure.regularSubmodule.dualEquiv K ℂ).symm.norm_map]
      exact hfC
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).1 hμ
  · rw [VectorMeasure.regularSubmodule.integral_dualEquiv_symm]
    have hi := hf ⟨L (Finsupp.single i 1), LinearMap.mem_range_self L _⟩
    rw [LinearMap.mkContinuous_apply, hψ] at hi
    simpa only [L, l, Finsupp.linearCombination_single, one_smul] using hi

/-- On a compact Hausdorff space, a Sidon bound is equivalent to interpolation of all values
in the closed unit disk by regular complex measures of total variation at most that bound. -/
theorem familySidon_iff_interpolates (φ : ι → C(K, ℂ)) (Λ : Set ι) (C : ℝ≥0) :
    FamilySidonBound φ Λ C ↔ ∀ u : Λ → ℂ, (∀ i, ‖u i‖ ≤ 1) →
      ∃ μ : VectorMeasure K ℂ, μ.variation.Regular ∧ μ.variation Set.univ ≤ C ∧
        ∀ i : Λ, (∫ᵛ t, φ i t ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = u i := by
  classical
  refine ⟨fun h ↦ h.exists_interpolating_measure, fun h a ↦ ?_⟩
  choose u hu hau using fun i : Λ ↦ Complex.exists_norm_eq_mul_self (a i)
  obtain ⟨μ, -, hμ, hi⟩ := h u (fun i ↦ (hu i).le)
  have hsum : μ.integralContinuousMap (Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i) a) =
      ((a.sum (fun _ z ↦ ‖z‖) : ℝ) : ℂ) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_smul, VectorMeasure.integralContinuousMap_apply, hi, smul_eq_mul]
    simp_rw [mul_comm (a _) (u _), ← hau]
    simp [Finsupp.sum]
  have hnorm : ‖μ.integralContinuousMap‖ ≤ C :=
    μ.norm_integralContinuousMap_le.trans
      ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).2 hμ)
  calc
    a.sum (fun _ z ↦ ‖z‖) = ‖μ.integralContinuousMap
        (Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i) a)‖ := by
      rw [hsum, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ (C : ℝ) * ‖Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i) a‖ :=
      (μ.integralContinuousMap.le_opNorm _).trans (by gcongr)

/-- A set of integer frequencies has Sidon bound `C` exactly when every closed-disk datum
on it is interpolated by the character moments of a regular complex measure of variation at
most `C`. -/
theorem sidon_iff_interpolates (Λ : Set ℤ) (C : ℝ≥0) :
    SidonBound Λ C ↔ ∀ u : Λ → ℂ, (∀ i, ‖u i‖ ≤ 1) →
      ∃ μ : VectorMeasure (AddCircle (1 : ℝ)) ℂ,
        μ.variation.Regular ∧ μ.variation Set.univ ≤ C ∧ ∀ i : Λ,
          (∫ᵛ t, AddCircle.fourier i.val t ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = u i :=
  familySidon_iff_interpolates (AddCircle.fourier (T := 1)) Λ C

end TauCeti
