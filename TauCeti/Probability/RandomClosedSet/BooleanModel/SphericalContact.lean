/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.IntrinsicVolume
public import TauCeti.Probability.RandomClosedSet.BooleanModel.Basic

import TauCeti.Geometry.Euclidean.IntegralGeometry.Steiner
import TauCeti.Probability.RandomClosedSet.BooleanModel.Covariance

/-!
# Mean intrinsic volumes and the spherical contact distribution of the Boolean model

Let `Ξ` be a Boolean model in `ℝ^d` with intensity `γ` and grain law `Q`. Its grains have finite
mean parallel volumes `∫⁻ λ_d(K + C) dQ` for every compact `C`, and the intrinsic volumes
`V_j(K)` (`TauCeti.intrinsicVolume`) are fixed linear combinations of the parallel volumes
`λ_d(K + i B^d)`, `i = 0, …, d`. So every mean intrinsic volume `∫ V_j(K) dQ` of the grain is
finite, whatever the shape of the grains. When the grains are almost surely convex, Steiner's
formula `λ_d(K + r B^d) = ∑_{j ≤ d} r ^ (d - j) κ_(d - j) V_j(K)` integrates to the mean Steiner
formula, and the contact distribution of the Boolean model for the unit ball
(`TauCeti.IsBooleanModel.contactDistribution`) becomes the **spherical contact distribution**:
for `r ≥ 0`,
`1 - P(0 ∉ Ξ + r B^d) / P(0 ∉ Ξ) = 1 - exp(-γ ∑_{j < d} r ^ (d - j) κ_(d - j) ∫ V_j(K) dQ)`.
Here `κ_k = TauCeti.unitBallVolume k` is the volume of the unit ball of `ℝ^k`.

## Main results

* `TauCeti.IsBooleanModel.integrable_volume_real_add`,
  `TauCeti.IsBooleanModel.toReal_lintegral_volume_add`: the parallel volume `λ_d(K + C)` of the
  grain by a compact set `C` is integrable, and its lower integral, read as a real number, is its
  Bochner integral.
* `TauCeti.IsBooleanModel.integrable_intrinsicVolume`: every intrinsic volume of the grain is
  integrable.
* `TauCeti.IsBooleanModel.integral_volume_real_add_closedBall`: the mean Steiner formula for
  almost surely convex grains.
* `TauCeti.IsBooleanModel.sphericalContact`: the spherical contact distribution for almost surely
  convex grains.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7, Cambridge
  University Press, 2018, Proposition 17.7, p. 182.
* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, (14.5), p. 600,
  for Steiner's formula.
-/

public section

open MeasureTheory Set TopologicalSpace Metric
open scoped ENNReal Pointwise

attribute [local instance] TauCeti.compactsMeasurableSpace

namespace TauCeti.IsBooleanModel

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
  {Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}

/-- For a Boolean model and a compact set `C`, the parallel volume `λ_d(K + C)` of the grain is
integrable. -/
theorem integrable_volume_real_add (h : IsBooleanModel P κ X G γ Q)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) :
    Integrable (fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
      volume.real ((K : Set (EuclideanSpace ℝ (Fin d))) + C)) Q := by
  simp_rw [measureReal_def]
  exact integrable_toReal_of_lintegral_ne_top
    (volume.measurable_measure_coe_add hC.isClosed).aemeasurable (h.meanVolume_lt_top C hC).ne

/-- For a Boolean model and a compact set `C`, the mean parallel volume `∫⁻ λ_d(K + C) dQ`, read
as a real number, is the Bochner integral of the real parallel volume. -/
theorem toReal_lintegral_volume_add (h : IsBooleanModel P κ X G γ Q)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) :
    (∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) + C) ∂Q).toReal =
      ∫ K, volume.real ((K : Set (EuclideanSpace ℝ (Fin d))) + C) ∂Q := by
  have hm := volume.measurable_measure_coe_add (E := EuclideanSpace ℝ (Fin d)) hC.isClosed
  simp_rw [measureReal_def]
  exact (integral_toReal hm.aemeasurable (ae_lt_top hm (h.meanVolume_lt_top C hC).ne)).symm

/-- For a Boolean model, every intrinsic volume `V_j(K)` of the grain is integrable, whatever the
shape of the grains. -/
theorem integrable_intrinsicVolume (h : IsBooleanModel P κ X G γ Q) (j : ℕ) :
    Integrable (fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
      intrinsicVolume j (K : Set (EuclideanSpace ℝ (Fin d)))) Q := by
  obtain ⟨c, hc⟩ := exists_intrinsicVolume_eq_sum (E := EuclideanSpace ℝ (Fin d)) j
  simp_rw [hc]
  exact integrable_finsetSum _ fun i _ ↦
    (h.integrable_volume_real_add (isCompact_closedBall 0 _)).const_mul (c i)

/-- **Mean Steiner formula.** For a Boolean model whose grains are almost surely convex and
`r ≥ 0`, the mean parallel volume of the grain is
`∫ λ_d(K + r B^d) dQ = ∑_{j ≤ d} r ^ (d - j) κ_(d - j) ∫ V_j(K) dQ`. -/
theorem integral_volume_real_add_closedBall (h : IsBooleanModel P κ X G γ Q)
    (hconv : ∀ᵐ K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ∂Q,
      Convex ℝ (K : Set (EuclideanSpace ℝ (Fin d))))
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ K, volume.real ((K : Set (EuclideanSpace ℝ (Fin d))) + closedBall 0 r) ∂Q =
      ∑ j ∈ Finset.range (d + 1), r ^ (d - j) * (unitBallVolume (d - j)).toReal *
        ∫ K, intrinsicVolume j (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q := by
  have hsteiner : ∀ᵐ K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ∂Q,
      volume.real ((K : Set (EuclideanSpace ℝ (Fin d))) + closedBall 0 r) =
        ∑ j ∈ Finset.range (d + 1), r ^ (d - j) * (unitBallVolume (d - j)).toReal *
          intrinsicVolume j (K : Set (EuclideanSpace ℝ (Fin d))) :=
    hconv.mono fun K hK ↦ by simpa only [finrank_euclideanSpace_fin] using hK.steiner_formula hr
  rw [integral_congr_ae hsteiner,
    integral_finsetSum _ fun j _ ↦ (h.integrable_intrinsicVolume j).const_mul _]
  simp_rw [integral_const_mul]

/-- **Spherical contact distribution of a Boolean model.** For a Boolean model whose grains are
almost surely convex and `r ≥ 0`,
`1 - P(0 ∉ Ξ + r B^d) / P(0 ∉ Ξ) = 1 - exp(-γ ∑_{j < d} r ^ (d - j) κ_(d - j) ∫ V_j(K) dQ)`.
The mean intrinsic volumes are finite by `TauCeti.IsBooleanModel.integrable_intrinsicVolume`. -/
theorem sphericalContact (h : IsBooleanModel P κ X G γ Q)
    (hconv : ∀ᵐ K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ∂Q,
      Convex ℝ (K : Set (EuclideanSpace ℝ (Fin d))))
    {r : ℝ} (hr : 0 ≤ r) :
    1 - (P {ω | (0 : EuclideanSpace ℝ (Fin d)) ∉
          (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) + closedBall 0 r}).toReal /
        (P {ω | (0 : EuclideanSpace ℝ (Fin d)) ∉
          (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}).toReal =
      1 - Real.exp (-(γ * ∑ j ∈ Finset.range d, r ^ (d - j) * (unitBallVolume (d - j)).toReal *
        ∫ K, intrinsicVolume j (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q)) := by
  have hB := (h.contactDistribution (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) r).2
  have h0 :=
    h.toReal_lintegral_volume_add (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin d))))
  have htop (K : Set (EuclideanSpace ℝ (Fin d))) : intrinsicVolume d K = volume.real K := by
    simpa only [finrank_euclideanSpace_fin] using intrinsicVolume_top K
  simp only [add_singleton, add_zero, image_id'] at h0
  rw [smul_unitClosedBall_of_nonneg hr] at hB
  rw [hB, h.toReal_lintegral_volume_add (isCompact_closedBall 0 r),
    h.integral_volume_real_add_closedBall hconv hr, Finset.sum_range_succ, h0]
  simp only [Nat.sub_self, pow_zero, unitBallVolume_zero, ENNReal.toReal_one, one_mul, htop,
    add_sub_cancel_right]

end TauCeti.IsBooleanModel
