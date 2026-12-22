/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.DirichletEnergy.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Schrödinger operators with constant potential

On a closed Riemannian manifold the lowest eigenvalue of `-Δ` is `0`, attained by the constant
functions. So the lowest eigenvalue of the Schrödinger operator `-Δ - c` with constant potential is
`-c`. It is stated here as the least value of the Rayleigh quotient
`∫ (‖∇v‖² - c v²) / ∫ v²` over `C¹` functions `v`.

## Main results

* `TauCeti.Manifold.isLeast_rayleigh_of_const`: the least Rayleigh quotient of `-Δ - c` is `-c`.
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]

/-- **The least Rayleigh quotient of `-Δ - c` on a closed Riemannian manifold is `-c`**, attained
by the constant functions. -/
theorem isLeast_rayleigh_of_const [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (c : ℝ) :
    IsLeast {q : ℝ | ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) 1 v ∧
      0 < (∫ x, v x ^ 2 ∂riemannianVolume I M) ∧
      (∫ x, ‖mgradient I v x‖ ^ 2 - c * v x ^ 2 ∂riemannianVolume I M) /
        (∫ x, v x ^ 2 ∂riemannianVolume I M) = q} (-c) := by
  have : IsLocallyFiniteMeasure (riemannianVolume I M) := isLocallyFiniteMeasure_riemannianVolume
  constructor
  · have hpos : 0 < (riemannianVolume I M).real univ := measureReal_univ_pos
    refine ⟨fun _ ↦ 1, contMDiff_const, by simp, ?_⟩
    simp [neg_div, hpos.ne']
  · rintro _ ⟨v, hv, hm, rfl⟩
    have hG : Integrable (fun x ↦ ‖mgradient I v x‖ ^ 2) (riemannianVolume I M) :=
      integrable_norm_sq_mgradient hv (.of_compactSpace _)
    have hv2 : Integrable (fun x ↦ v x ^ 2) (riemannianVolume I M) :=
      (hv.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [le_div_iff₀ hm, integral_sub hG (hv2.const_mul c), integral_const_mul, neg_mul]
    linarith [integral_nonneg (μ := riemannianVolume I M) fun x ↦ sq_nonneg ‖mgradient I v x‖]

end TauCeti.Manifold
