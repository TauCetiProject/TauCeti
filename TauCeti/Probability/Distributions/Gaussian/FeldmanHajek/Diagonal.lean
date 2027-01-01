/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.FeldmanHajek.Basic
import TauCeti.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal

/-!
# Feldman–Hájek for covariances diagonal in a common basis

Let `μ` and `ν` be Gaussian measures on a separable real Hilbert space whose covariance operators
are diagonal in one Hilbert basis `b`, with positive eigenvalues: `C_μ bᵢ = a₁ᵢ bᵢ` and
`C_ν bᵢ = a₂ᵢ bᵢ`. Then `μ` and `ν` are equivalent exactly when

* `∑ (a₂ᵢ / a₁ᵢ - 1)² < ∞`, and
* `∑ ⟪m₁ - m₂, bᵢ⟫² / a₁ᵢ < ∞`, where `m₁` and `m₂` are the means.

In the Feldman–Hájek criterion, the square roots of the covariances are diagonal with entries
`√a₁ᵢ` and `√a₂ᵢ`, the factor of the second through the first is diagonal with entries
`√(a₂ᵢ / a₁ᵢ)`, and the Hilbert–Schmidt operator of the criterion is diagonal with entries
`a₂ᵢ / a₁ᵢ - 1`. The second condition is membership of `m₁ - m₂` in the range of the square root of
`C_μ`. The first condition forces the ratios `a₂ᵢ / a₁ᵢ` to tend to `1`, so they are bounded above
and away from `0`, which makes the ranges of the two square roots equal.

## Main results

* `ProbabilityTheory.IsGaussian.equivalent_iff_of_diagonal`: the criterion for covariances
  diagonal in a common basis.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Theorem 6.13, p. 531, and Example 6.17, p. 532.
-/

public section

open MeasureTheory TauCeti ContinuousLinearMap Filter
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory.IsGaussian

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Let `R₁` and `R₂` be operators with `R₁ (b i) = √(a₁ i) • b i` and
`R₂ (b i) = √(a₂ i) • b i` in a Hilbert basis `b`, with `a₁ i, a₂ i > 0`. For every `S` with
`R₂ = R₁ S`, the operator `S S† - P` of the Feldman–Hájek criterion, `P` the orthogonal projection
onto `(ker R₁)ᗮ`, multiplies `b i` by `a₂ i / a₁ i - 1`, so it is Hilbert–Schmidt exactly when
`∑ (a₂ i / a₁ i - 1)² < ∞`. -/
private theorem hilbertSchmidtEnergy_ne_top_iff_of_apply_self_eq_smul (b : HilbertBasis ι ℝ H)
    {a₁ a₂ : ι → ℝ} (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i) {R₁ R₂ S : H →L[ℝ] H}
    (hR₁ : ∀ i, R₁ (b i) = √(a₁ i) • b i)
    (hR₂ : ∀ i, R₂ (b i) = √(a₂ i) • b i) (hS : R₂ = R₁ ∘L S) :
    (S ∘L adjoint S - R₁.kerᗮ.starProjection).hilbertSchmidtEnergy b ≠ ∞ ↔
      Summable fun i ↦ (a₂ i / a₁ i - 1) ^ 2 := by
  have hR₁sa : IsSelfAdjoint R₁ := b.isSelfAdjoint_of_apply_self_eq_smul hR₁
  -- `R₁` is injective, since its eigenvalues `√(a₁ i)` are positive.
  have hinj (x : H) (hx : R₁ x = 0) : x = 0 := by
    refine b.eq_zero_of_forall_inner_eq_zero fun i ↦ ?_
    have h : √(a₁ i) * ⟪x, b i⟫ = 0 := by
      rw [← real_inner_smul_right, ← hR₁, ← adjoint_inner_left, hR₁sa.adjoint_eq, hx,
        inner_zero_left]
    exact (mul_eq_zero.1 h).resolve_left (Real.sqrt_ne_zero'.2 (ha₁ i))
  have hq (i : ι) : 0 ≤ a₂ i / a₁ i := (div_pos (ha₂ i) (ha₁ i)).le
  have hSb (i : ι) : S (b i) = √(a₂ i / a₁ i) • b i := by
    refine sub_eq_zero.1 (hinj _ ?_)
    rw [map_sub, ← comp_apply, ← hS, hR₂, map_smul, hR₁, smul_smul, ← Real.sqrt_mul (hq i),
      div_mul_cancel₀ _ (ha₁ i).ne', sub_self]
  have hP (i : ι) : R₁.kerᗮ.starProjection (b i) = b i :=
    Submodule.starProjection_eq_self_iff.2 fun u hu ↦ by rw [hinj u hu, inner_zero_left]
  have hT (i : ι) : (S ∘L adjoint S - R₁.kerᗮ.starProjection) (b i) =
      (a₂ i / a₁ i - 1) • b i := by
    rw [sub_apply, comp_apply, b.adjoint_apply_self_of_apply_self_eq_smul hSb, hP]
    simp [hSb, smul_smul, Real.mul_self_sqrt (hq i), sub_smul]
  have hnorm (i : ι) :
      ‖(a₂ i / a₁ i - 1) • b i‖ₑ ^ 2 = ENNReal.ofReal ((a₂ i / a₁ i - 1) ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp [norm_smul, b.orthonormal.1 i]
  simp_rw [hilbertSchmidtEnergy_def, hT, hnorm]
  refine ⟨fun h ↦ ?_, fun h ↦ h.tsum_ofReal_ne_top⟩
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h

variable [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Feldman–Hájek for covariances diagonal in a common basis.** Let `μ` and `ν` be Gaussian
measures on a separable real Hilbert space whose covariance operators are diagonal in the Hilbert
basis `b`, with positive eigenvalues `a₁ i` and `a₂ i`. They are equivalent exactly when
`∑ (a₂ i / a₁ i - 1)² < ∞` and `∑ ⟪m₁ - m₂, b i⟫² / a₁ i < ∞`, where `m₁` and `m₂` are their
means. -/
theorem equivalent_iff_of_diagonal (μ ν : Measure H) [IsGaussian μ] [IsGaussian ν]
    (b : HilbertBasis ι ℝ H) {a₁ a₂ : ι → ℝ} (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 < a₂ i)
    (h₁ : ∀ i, centeredCovariance μ id (b i) = a₁ i • b i)
    (h₂ : ∀ i, centeredCovariance ν id (b i) = a₂ i • b i) :
    (μ ≪ ν ∧ ν ≪ μ) ↔ Summable (fun i ↦ (a₂ i / a₁ i - 1) ^ 2) ∧
      Summable (fun i ↦ ⟪∫ x, x ∂μ - ∫ x, x ∂ν, b i⟫ ^ 2 / a₁ i) := by
  set C₁ := centeredCovariance μ id
  set C₂ := centeredCovariance ν id
  have hC₁ : C₁.IsPositive := isPositive_centeredCovariance μ id
  have hC₂ : C₂.IsPositive := isPositive_centeredCovariance ν id
  have key (S : H →L[ℝ] H) (hS : cfc Real.sqrt C₂ = cfc Real.sqrt C₁ ∘L S) :=
    hilbertSchmidtEnergy_ne_top_iff_of_apply_self_eq_smul b ha₁ ha₂
      (fun i ↦ hC₁.isSelfAdjoint.cfc_apply_of_apply_eq_smul Real.sqrt (h₁ i))
      (fun i ↦ hC₂.isSelfAdjoint.cfc_apply_of_apply_eq_smul Real.sqrt (h₂ i)) hS
  have hmem {y : H} : y ∈ C₁.sqrtRange ↔ Summable fun i ↦ ⟪y, b i⟫ ^ 2 / a₁ i := by
    rw [mem_sqrtRange_iff_summable_of_apply_self_eq_smul b ha₁ h₁]
    simp_rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  rw [equivalent_iff_feldmanHajek μ ν b]
  refine ⟨fun ⟨_, hm, S, hS, _, hHS⟩ ↦ ⟨(key S hS).1 hHS, hmem.1 hm⟩, fun ⟨hs, hm⟩ ↦ ?_⟩
  -- The ratios `a₂ i / a₁ i` tend to `1`, so they are bounded above and away from `0`, and the
  -- ranges agree.
  have hev : ∀ᶠ i in cofinite, (a₂ i / a₁ i - 1) ^ 2 < 1 / 4 :=
    hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num))
  have hbdd : IsBoundedUnder (· ≤ ·) cofinite fun i ↦ a₂ i / a₁ i :=
    isBoundedUnder_of_eventually_le (a := 2) (hev.mono fun i h ↦ by nlinarith)
  have hbdd' : IsBoundedUnder (· ≤ ·) cofinite fun i ↦ (a₂ i / a₁ i)⁻¹ :=
    isBoundedUnder_of_eventually_le (a := 2)
      (hev.mono fun i h ↦ inv_le_of_inv_le₀ two_pos (by nlinarith))
  obtain ⟨K, hK⟩ := hbdd.bddAbove_range_of_cofinite
  obtain ⟨K', hK'⟩ := hbdd'.bddAbove_range_of_cofinite
  have hrange : C₁.sqrtRange = C₂.sqrtRange := by
    refine le_antisymm ((hC₁.sqrtRange_le_sqrtRange_iff_of_apply_self_eq_smul b hC₂ h₁ h₂).2
      ⟨K', fun i ↦ ?_⟩) ((hC₂.sqrtRange_le_sqrtRange_iff_of_apply_self_eq_smul b hC₁ h₂ h₁).2
      ⟨K, fun i ↦ ?_⟩)
    · have : (a₂ i / a₁ i)⁻¹ ≤ K' := hK' ⟨i, rfl⟩
      rwa [inv_div, div_le_iff₀ (ha₂ i)] at this
    · have : a₂ i / a₁ i ≤ K := hK ⟨i, rfl⟩
      rwa [div_le_iff₀ (ha₁ i)] at this
  obtain ⟨S, ⟨hS, hSK⟩, -⟩ := existsUnique_eq_comp_of_range_le_range
    (by simpa only [sqrtRange_def] using hrange.ge)
  exact ⟨hrange, hmem.2 hm, S, hS, hSK, (key S hS).2 hs⟩

end ProbabilityTheory.IsGaussian
