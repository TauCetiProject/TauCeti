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
import TauCeti.MeasureTheory.Integral.DistRpow

/-!
# The integral of the double-layer kernel over a `C²` boundary is bounded

Let `Ω ⊆ ℝ × E` be a `C²` domain with compact boundary `Γ`, with surface measure `σ` and outer unit
normal `ν`, and let `n = dim E` be the dimension of `Γ`. The double-layer kernel
`k(z, y) = ⟪ν y, z - y⟫ / (ω |z - y|^(n + 1))` has size `|z - y|⁻ⁿ`, which is not integrable over
`Γ` when `z ∈ Γ`. The curvature of `Γ` compensates for this: the integrals `∫ |k(z, y)| dσ(y)` are
finite and bounded uniformly in the point `z` of the ambient space, on, near and away from `Γ`.
This is the estimate behind the jump relations of the double-layer potential (Kress, the proof of
Theorem 6.18).

Let `δ` be the distance from `z` to `Γ`, attained at `x ∈ Γ`. Splitting `z - y = (z - x) + (x - y)`
and using `|⟪ν y, x - y⟫| ≤ L |x - y|²` for `x, y ∈ Γ`, together with `|x - y| ≤ 2 |z - y|`, gives

`|⟪ν y, z - y⟫| ≤ δ + 4 L |z - y|²`.

The second term contributes the weakly singular kernel `|z - y|^(1 - n)`. The first contributes
`δ |z - y|^(-n - 1)`, integrated over points `y` at distance at least `δ` from `z`, which is
bounded independently of `δ` because balls of radius `r` have surface measure `O(rⁿ)`.

## Main results

* `Set.IsC2Domain.exists_abs_inner_outerUnitNormal_sub_le`: the pointwise bound above.
* `Set.IsC2Domain.exists_lintegral_eNorm_doubleLayerKernel_le`: `∫ |k(z, y)| dσ(y)` is bounded
  uniformly in `z`.
* `Set.IsC2Domain.integrable_doubleLayerKernel`, `Set.IsC2Domain.integrable_doubleLayerKernel_mul`:
  the double-layer kernel, and its product with a density continuous on the boundary, are
  integrable for every `z`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Theorem 6.18 and its proof.
-/

public section

open MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set (WithLp 2 (ℝ × E))}

omit [FiniteDimensional ℝ E] in
/-- **The normal component of `z - y` for a point `z` off the boundary.** On a `C²` domain with
compact boundary there is a constant `L` such that `|⟪ν y, z - y⟫| ≤ dist(z, ∂Ω) + L |z - y|²` for
every boundary point `y` and every point `z` of the space. For `z` on the boundary this is Kress's
estimate `Set.IsC2Domain.exists_abs_inner_outerUnitNormal_le`. -/
theorem exists_abs_inner_outerUnitNormal_sub_le (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω)) :
    ∃ L : ℝ≥0, ∀ (z : WithLp 2 (ℝ × E)), ∀ y ∈ frontier Ω,
      |⟪Ω.outerUnitNormal y, z - y⟫| ≤ infDist z (frontier Ω) + L * ‖z - y‖ ^ 2 := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier hc
  refine ⟨4 * L.toNNReal, fun z y hy ↦ ?_⟩
  -- A compact nonempty boundary forces the dimension to be finite.
  have := (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain
    |>.finiteDimensional_of_isCompact_frontier hc ⟨y, hy⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨x, hx, hzx⟩ := hc.exists_infDist_eq_dist ⟨y, hy⟩ z
  have hδ : infDist z (frontier Ω) ≤ ‖z - y‖ := by
    simpa [dist_eq_norm] using infDist_le_dist_of_mem (x := z) hy
  rw [hzx, dist_eq_norm] at hδ ⊢
  have h1 : |⟪Ω.outerUnitNormal y, z - x⟫| ≤ ‖z - x‖ := by
    simpa [hΩ.norm_outerUnitNormal hy] using abs_real_inner_le_norm (Ω.outerUnitNormal y) (z - x)
  have h2 : |⟪Ω.outerUnitNormal y, x - y⟫| ≤ L * ‖x - y‖ ^ 2 := by
    rw [norm_sub_rev, ← abs_neg, ← inner_neg_right, neg_sub]
    exact (hL y hy x hx).1
  have h3 : ‖x - y‖ ≤ 2 * ‖z - y‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub x z y, norm_sub_rev x z]
  calc |⟪Ω.outerUnitNormal y, z - y⟫|
      = |⟪Ω.outerUnitNormal y, z - x⟫ + ⟪Ω.outerUnitNormal y, x - y⟫| := by
        rw [← inner_add_right, sub_add_sub_cancel]
    _ ≤ ‖z - x‖ + L.toNNReal * ‖x - y‖ ^ 2 := (abs_add_le _ _).trans <| add_le_add h1 <|
        h2.trans (by gcongr; exact Real.le_coe_toNNReal L)
    _ ≤ ‖z - x‖ + L.toNNReal * (2 * ‖z - y‖) ^ 2 := by gcongr
    _ = _ := by push_cast; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- The part `dist(z, ∂Ω) |z - y|^(-n - 1)` of the double-layer kernel has integral bounded
uniformly in `z`: at distance at least `δ` from `z` the integral of `|z - y|^(-n - 1)` is
`O(1 / δ)`. -/
private theorem exists_lintegral_infDist_mul_rpow_le (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) :
    ∃ C : ℝ≥0, ∀ z : WithLp 2 (ℝ × E), ∫⁻ y, ENNReal.ofReal
      (infDist z (frontier Ω) * ‖z - y‖ ^ (-((finrank ℝ E : ℝ) + 1))) ∂boundaryMeasure Ω ≤ C := by
  obtain ⟨A, hA⟩ :=
    (hΩ.isLipschitzDomainWith one_pos).exists_forall_boundaryMeasure_closedBall_le hc
  set n : ℝ := (finrank ℝ E : ℝ)
  set B : ℝ := 2 ^ n / (1 - 2 ^ (n - (n + 1)))
  refine ⟨A * (B * 2).toNNReal, fun z ↦ ?_⟩
  rcases (infDist_nonneg (x := z) (s := frontier Ω)).eq_or_lt with hδ | hδ
  · simp [← hδ]
  set δ := infDist z (frontier Ω)
  -- Every boundary point is at distance more than `δ / 2` from `z`.
  have hσ : boundaryMeasure Ω = (boundaryMeasure Ω).restrict {y | δ / 2 < dist y z} := by
    refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)] with y hy
    have := infDist_le_dist_of_mem (x := z) (notMem_compl_iff.1 hy)
    rw [dist_comm]
    linarith
  have htail := setLIntegral_ofReal_dist_rpow_neg_le (μ := boundaryMeasure Ω) (y := z)
    (R := δ / 2) (n := n) (s := n + 1) (A := A)
    (fun r hr ↦ (measure_mono ball_subset_closedBall).trans (hA z r (by linarith)))
    (lt_add_one n) (half_pos hδ)
  rw [← hσ] at htail
  simp_rw [ENNReal.ofReal_mul hδ.le, ← dist_eq_norm, dist_comm z]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right htail _).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul hδ.le, ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
  have hpow : (δ / 2) ^ (n - (n + 1)) = 2 / δ := by
    rw [sub_add_cancel_left, Real.rpow_neg_one, inv_div]
  have hB : δ * (B * (2 / δ)) = B * 2 := by field_simp
  rw [hpow, hB]

/-- The weakly singular part `|z - y|^(1 - n)` of the double-layer kernel has integral bounded
uniformly in `z`. -/
private theorem exists_lintegral_rpow_one_sub_le [Nontrivial E] (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) :
    ∃ C : ℝ≥0, ∀ z : WithLp 2 (ℝ × E),
      ∫⁻ y, ENNReal.ofReal (‖z - y‖ ^ (1 - (finrank ℝ E : ℝ))) ∂boundaryMeasure Ω ≤ C := by
  have hL := hΩ.isLipschitzDomainWith one_pos
  obtain ⟨A, hA⟩ := hL.exists_lintegral_ball_rpow_le hc one_pos
  have := hL.isFiniteMeasure_boundaryMeasure hc
  refine ⟨A.toNNReal + (boundaryMeasure Ω univ).toNNReal, fun z ↦ ?_⟩
  rw [← lintegral_add_compl _ (measurableSet_ball (x := z) (ε := 1)), ENNReal.coe_add,
    ENNReal.coe_toNNReal (measure_ne_top _ _)]
  refine add_le_add ((hA z 1).trans_eq (by simp [ENNReal.ofReal])) ?_
  -- Off the unit ball about `z` the integrand is at most `1`.
  have hn : (1 : ℝ) ≤ finrank ℝ E := Nat.one_le_cast.2 finrank_pos
  calc _ ≤ ∫⁻ _ in (ball z 1)ᶜ, 1 ∂boundaryMeasure Ω :=
        setLIntegral_mono measurable_const fun y hy ↦ by
          rw [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
          exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith))
    _ ≤ _ := by simpa using measure_mono (subset_univ _)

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
  have hr : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
  have hpow : (‖z - y‖ ^ finrank ℝ (WithLp 2 (ℝ × E)))⁻¹ = ‖z - y‖ ^ (-(n + 1)) := by
    rw [WithLp.finrank_prod, finrank_self, add_comm, Real.rpow_neg hr.le, ← Nat.cast_add_one,
      Real.rpow_natCast]
  have hsq : ‖z - y‖ ^ 2 * ‖z - y‖ ^ (-(n + 1)) = ‖z - y‖ ^ (1 - n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  rw [← ENNReal.ofReal_coe_nnreal (p := L), ← ENNReal.ofReal_mul L.coe_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg infDist_nonneg (by positivity)) (by positivity),
    doubleLayerKernel_eq_inner_div, div_eq_mul_inv, mul_inv, mul_left_comm, eNorm_mul]
  refine mul_le_mul_right ?_ _
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖z - y‖ ^ _)⁻¹),
    hpow, ← hsq, ← mul_assoc, ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hL z y hy) (by positivity))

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
    set c : ℝ := (roundSphereVolume (finrank ℝ (WithLp 2 (ℝ × E)) - 1))⁻¹
    refine ⟨‖c‖₊ * (boundaryMeasure Ω univ).toNNReal, fun z ↦ ?_⟩
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top _ _), ← lintegral_const]
    refine lintegral_mono_ae (hae.mono fun y hy ↦ ?_)
    have hdim : finrank ℝ (WithLp 2 (ℝ × E)) = 1 := by
      simp [finrank_zero_of_subsingleton]
    rw [doubleLayerKernel_eq_inner_div, div_eq_mul_inv, mul_inv, mul_left_comm, eNorm_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one, hdim, pow_one, ← div_eq_mul_inv, abs_div,
      abs_norm]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    simpa [hΩ.norm_outerUnitNormal hy] using
      abs_real_inner_le_norm (Ω.outerUnitNormal y) (z - y)
  obtain ⟨c, L, hk⟩ := hΩ.exists_eNorm_doubleLayerKernel_le hc
  obtain ⟨C₁, h₁⟩ := hΩ.exists_lintegral_infDist_mul_rpow_le hc
  obtain ⟨C₂, h₂⟩ := hΩ.exists_lintegral_rpow_one_sub_le hc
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

/-- On a `C²` domain with compact boundary the integrand of the double-layer potential of a density
continuous on the boundary is integrable, for every target point `z`, also on the boundary. -/
theorem integrable_doubleLayerKernel_mul (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) {φ : WithLp 2 (ℝ × E) → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    (z : WithLp 2 (ℝ × E)) :
    Integrable (fun y ↦ doubleLayerKernel Ω.outerUnitNormal z y * φ y) (boundaryMeasure Ω) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hφ
  have hk := hΩ.integrable_doubleLayerKernel hc z
  have hm := isClosed_frontier (s := Ω).measurableSet
  rw [boundaryMeasure_def] at hk ⊢
  exact hk.mul_bdd (hφ.aestronglyMeasurable hm) ((ae_restrict_iff' hm).2 (.of_forall hM))

end Set.IsC2Domain
