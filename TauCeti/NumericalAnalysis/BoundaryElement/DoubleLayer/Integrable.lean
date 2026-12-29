/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.NormalEstimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# The integral of the double-layer kernel over a `C²` boundary is bounded

Let `Ω ⊆ ℝ × E` be a `C²` domain with compact boundary `Γ`, with surface measure `σ` and outer unit
normal `ν`, and let `n = dim E` be the dimension of `Γ`. The double-layer kernel
`k(z, y) = ⟪ν y, z - y⟫ / (ω |z - y|^(n + 1))` is at most `|z - y|⁻ⁿ / ω`. For `n = 0`, on the line,
it is therefore bounded, and `Γ` has finite measure. For `n ≥ 1` the bound `|z - y|⁻ⁿ` is not
integrable over `Γ` when `z ∈ Γ`, but the kernel is smaller, because `Γ` is close to its tangent
plane: in every dimension the integrals `∫ |k(z, y)| dσ(y)` are finite and bounded uniformly in the
point `z` of the ambient space, on, near and away from `Γ`. This is the estimate behind the jump
relations of the double-layer potential (Kress, the proof of Theorem 6.18).

Let `n ≥ 1`, and let `δ` be the distance from `z` to `Γ`, attained at `x ∈ Γ`. Splitting
`z - y = (z - x) + (x - y)` and using `|⟪ν y, x - y⟫| ≤ L |x - y|²` for `x, y ∈ Γ`, together with
`|x - y| ≤ 2 |z - y|`, gives

`|⟪ν y, z - y⟫| ≤ δ + 4 L |z - y|²`

(`Set.IsC2Domain.exists_abs_inner_outerUnitNormal_sub_le`).

The second term contributes the weakly singular kernel `|z - y|^(1 - n)`. The first contributes
`δ |z - y|^(-n - 1)`, integrated over points `y` at distance at least `δ` from `z`, which is
bounded independently of `δ` because balls of radius `r` have surface measure `O(rⁿ)`.

## Main results

* `Set.IsC2Domain.exists_lintegral_eNorm_doubleLayerKernel_le`: `∫ |k(z, y)| dσ(y)` is bounded
  uniformly in `z`.
* `Set.IsC2Domain.integrable_doubleLayerKernel`, `Set.IsC2Domain.integrable_doubleLayerKernel_mul`:
  the double-layer kernel, and its product with an essentially bounded density, are
  integrable for every `z`.
* `Set.IsC2Domain.integrable_smul_outerUnitNormal`: the product of an integrable density with the
  outer unit normal is integrable.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Theorem 6.18 and its proof.
-/

public section

open MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set (WithLp 2 (ℝ × E))}

variable [MeasurableSpace E] [BorelSpace E]

/-- The size of the double-layer kernel, with the constant factor `1 / ω` split off. -/
private theorem eNorm_doubleLayerKernel (ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
    (z y : WithLp 2 (ℝ × E)) :
    ‖doubleLayerKernel ν z y‖ₑ = ‖(roundSphereVolume (finrank ℝ (WithLp 2 (ℝ × E)) - 1))⁻¹‖ₑ *
      ENNReal.ofReal (|⟪ν y, z - y⟫| * ‖z - y‖ ^ (-((finrank ℝ E : ℝ) + 1))) := by
  have hpow : ‖z - y‖ ^ (-((finrank ℝ E : ℝ) + 1)) =
      (‖z - y‖ ^ finrank ℝ (WithLp 2 (ℝ × E)))⁻¹ := by
    rw [WithLp.finrank_prod, finrank_self, add_comm, Real.rpow_neg (norm_nonneg _),
      ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
  have h : doubleLayerKernel ν z y = (roundSphereVolume (finrank ℝ (WithLp 2 (ℝ × E)) - 1))⁻¹ *
      (⟪ν y, z - y⟫ * ‖z - y‖ ^ (-((finrank ℝ E : ℝ) + 1))) := by
    rw [doubleLayerKernel_eq_inner_div, hpow]
    ring
  rw [h, eNorm_mul, Real.eNorm_eq_ofReal_abs (_ * _), abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (z - y)) _)]

/-- **The pointwise bound of the double-layer kernel** between a boundary point `y` and any point
`z`: it is at most a constant times `dist(z, ∂Ω) |z - y|^(-n - 1) + L |z - y|^(1 - n)`. -/
private theorem exists_eNorm_doubleLayerKernel_le (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) :
    ∃ c L : ℝ≥0, ∀ z : WithLp 2 (ℝ × E), ∀ y ∈ frontier Ω,
      ‖doubleLayerKernel Ω.outerUnitNormal z y‖ₑ ≤ c *
        (ENNReal.ofReal (infDist z (frontier Ω) * ‖z - y‖ ^ (-((finrank ℝ E : ℝ) + 1))) +
          L * ENNReal.ofReal (‖z - y‖ ^ (1 - (finrank ℝ E : ℝ)))) := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_sub_le hc
  refine ⟨‖(roundSphereVolume (finrank ℝ (WithLp 2 (ℝ × E)) - 1))⁻¹‖₊, L, fun z y hy ↦ ?_⟩
  rcases eq_or_ne z y with rfl | hzy
  · simp
  set n : ℝ := (finrank ℝ E : ℝ)
  have hsq : ‖z - y‖ ^ 2 * ‖z - y‖ ^ (-(n + 1)) = ‖z - y‖ ^ (1 - n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.2 (sub_ne_zero.2 hzy))]
    congr 1
    push_cast
    ring
  -- The scalar inequality: the bound of the normal component, times `|z - y|^(-n - 1)`.
  have hreal : |⟪Ω.outerUnitNormal y, z - y⟫| * ‖z - y‖ ^ (-(n + 1)) ≤
      infDist z (frontier Ω) * ‖z - y‖ ^ (-(n + 1)) + L * ‖z - y‖ ^ (1 - n) := by
    rw [← hsq, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hL z y hy) (by positivity)
  rw [eNorm_doubleLayerKernel, ← ENNReal.ofReal_coe_nnreal (p := L),
    ← ENNReal.ofReal_mul L.coe_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg infDist_nonneg (by positivity)) (by positivity)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hreal) _

/-- **The double-layer kernel is integrable over a `C²` boundary, uniformly in the target point.**
On a `C²` domain with compact boundary, with surface measure `σ` and outer unit normal, the
integral of `|k(z, y)|` over the boundary is at most a constant independent of the point `z` of the
ambient space. -/
theorem exists_lintegral_eNorm_doubleLayerKernel_le (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) :
    ∃ C : ℝ≥0, ∀ z : WithLp 2 (ℝ × E),
      ∫⁻ y, ‖doubleLayerKernel Ω.outerUnitNormal z y‖ₑ ∂boundaryMeasure Ω ≤ C := by
  have hae : ∀ᵐ y ∂boundaryMeasure Ω, y ∈ frontier Ω := by
    simpa using measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the line the kernel is bounded.
    have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hc
    refine ⟨‖(roundSphereVolume (finrank ℝ (WithLp 2 (ℝ × E)) - 1))⁻¹‖₊ *
      (boundaryMeasure Ω univ).toNNReal, fun z ↦ ?_⟩
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top _ _), ← lintegral_const]
    refine lintegral_mono_ae (hae.mono fun y hy ↦ ?_)
    have hle : |⟪Ω.outerUnitNormal y, z - y⟫| ≤ ‖z - y‖ := by
      simpa [hΩ.norm_outerUnitNormal hy] using
        abs_real_inner_le_norm (Ω.outerUnitNormal y) (z - y)
    rw [eNorm_doubleLayerKernel]
    refine mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 ?_)
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, zero_add, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hle (norm_nonneg _)
  obtain ⟨c, L, hk⟩ := hΩ.exists_eNorm_doubleLayerKernel_le hc
  have hL := hΩ.isLipschitzDomainWith one_pos
  obtain ⟨C₁, h₁⟩ := hL.exists_forall_lintegral_infDist_mul_rpow_le hc
  obtain ⟨C₂, h₂⟩ := hL.exists_forall_lintegral_rpow_sub_le hc one_pos
    (Nat.one_le_cast.2 finrank_pos)
  refine ⟨c * (C₁ + L * C₂), fun z ↦ (lintegral_mono_ae (hae.mono (hk z))).trans ?_⟩
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_right _ (by fun_prop),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  push_cast
  gcongr
  · exact h₁ z
  · exact h₂ z

/-- On a `C²` domain with compact boundary the double-layer kernel is integrable against the
surface measure, for every target point `z`, also on the boundary. -/
theorem integrable_doubleLayerKernel (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) (z : WithLp 2 (ℝ × E)) :
    Integrable (doubleLayerKernel Ω.outerUnitNormal z) (boundaryMeasure Ω) := by
  obtain ⟨C, hC⟩ := hΩ.exists_lintegral_eNorm_doubleLayerKernel_le hc
  refine ⟨?_, (hC z).trans_lt ENNReal.coe_lt_top⟩
  have hν : AEStronglyMeasurable Ω.outerUnitNormal (boundaryMeasure Ω) := by
    rw [boundaryMeasure_def]
    exact hΩ.continuousOn_outerUnitNormal.aestronglyMeasurable isClosed_frontier.measurableSet
  rw [funext (doubleLayerKernel_def _ z)]
  exact hν.inner ((measurable_divergenceKernel volume).comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable

/-- On a `C²` domain with compact boundary the integrand of the double-layer potential of an
essentially bounded density is integrable, for every target point `z`, also on the boundary. -/
theorem integrable_doubleLayerKernel_mul (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) {φ : WithLp 2 (ℝ × E) → ℝ} (hφ : MemLp φ ∞ (boundaryMeasure Ω))
    (z : WithLp 2 (ℝ × E)) :
    Integrable (fun y ↦ doubleLayerKernel Ω.outerUnitNormal z y * φ y) (boundaryMeasure Ω) :=
  (hΩ.integrable_doubleLayerKernel hc z).mul_of_top_left hφ

/-- On a `C²` domain with compact boundary, the dipole density `φ ν` of an integrable density `φ`
and the outer unit normal `ν` is integrable over the boundary. -/
theorem integrable_smul_outerUnitNormal (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω))
    {φ : WithLp 2 (ℝ × E) → ℝ} (hφ : Integrable φ (boundaryMeasure Ω)) :
    Integrable (fun y ↦ φ y • Ω.outerUnitNormal y) (boundaryMeasure Ω) := by
  refine hφ.smul_of_top_left ?_
  rw [boundaryMeasure_def]
  exact hΩ.continuousOn_outerUnitNormal.memLp_top_restrict_of_subset_isCompact hc
    isClosed_frontier.measurableSet subset_rfl

end Set.IsC2Domain
