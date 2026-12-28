/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Einstein.Basic
public import TauCeti.Geometry.RicciFlow.ShrinkingCylinder.Einstein
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Cylinder
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.TimeTranslation
import TauCeti.Geometry.Sphere.Connected

/-!
# Reduced volume of Einstein cylinders

Adding a static line to an Einstein flow preserves its normalized reduced volume.
For the shrinking round cylinder, translating time identifies the spherical factor
with the round Einstein flow. Its backward limit is the round sphere's normalized
Einstein volume, independent of the basepoint and regular terminal time.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {T τ : ℝ}

local notation "gRound" => ContMDiffRiemannianMetric.ofLE (m := ∞)
  (sphereRoundMetric (E := E) (n := n)) le_top
local notation "c" => ((n : ℝ) - 1)

/-- The shrinking cylinder and its spherical factor have the same normalized reduced volume
at terminal times `T` and `T + ((2 * c)⁻¹ - 1)`, respectively, where `c = n - 1`. -/
theorem reducedVolume_shrinkingCylinderMetric (hn : 2 ≤ n)
    (p : sphere (0 : E) 1 × ℝ) :
    letI : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
    reducedVolume ((𝓡 n).prod 𝓘(ℝ)) (shrinkingCylinderMetric (E := E) hn) (Iio 1) T p τ =
      reducedVolume (𝓡 n) ((gRound).einsteinFlow c) {t | 2 * c * t < 1}
        (T + ((2 * c)⁻¹ - 1)) p.1 τ := by
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  obtain ⟨x, y⟩ := p
  have hc : 0 < c := sub_pos.mpr (Nat.one_lt_cast.mpr (Nat.lt_of_succ_le hn))
  have hdomain : (fun t : ℝ ↦ t + ((2 * c)⁻¹ - 1)) ⁻¹' {t | 2 * c * t < 1} = Iio 1 :=
    Set.ext (mul_add_inv_sub_one_lt_one_iff (mul_pos two_pos hc))
  rw [reducedVolume_congr (h := fun t ↦ ((gRound).einsteinFlow c
    (t + ((2 * c)⁻¹ - 1))).cylinder) (fun t _ ↦
      shrinkingCylinderMetric_eq_einsteinFlow_cylinder hn t), ← hdomain,
    reducedVolume_comp_add_const_preimage (g := fun t ↦ ((gRound).einsteinFlow c t).cylinder)]
  exact reducedVolume_einsteinFlow_cylinder y

/-- Before extinction, the backward limit of normalized reduced volume is independent of the
basepoint and terminal time. It equals the unit sphere volume multiplied by
`(c / (2πe))^(n/2)`, where `c = n - 1`. -/
theorem tendsto_reducedVolume_shrinkingCylinderMetric_atTop (hn : 2 ≤ n) (hT : T < 1)
    (p : sphere (0 : E) 1 × ℝ) :
    letI : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
    Tendsto (fun τ ↦ reducedVolume ((𝓡 n).prod 𝓘(ℝ)) (shrinkingCylinderMetric (E := E) hn)
      (Iio 1) T p τ) atTop
      (𝓝 (ENNReal.ofReal ((c / (2 * Real.pi * Real.exp 1)) ^ ((n : ℝ) / 2)) *
        riemannianVolume (𝓡 n) (WithMetric gRound) univ)) := by
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let _ : EMetricSpace (sphere (0 : E) 1) := .ofRiemannianMetric (𝓡 n) _
  have hone : 1 ≤ n := by omega
  let _ : PreconnectedSpace (sphere (0 : E) 1) :=
    Subtype.preconnectedSpace (isConnected_sphere_of_one_le (E := E) hone).isPreconnected
  have hc : 0 < c := sub_pos.mpr (Nat.one_lt_cast.mpr (Nat.lt_of_succ_le hn))
  have href (q : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) q) :
      (gRound).inner q v v = ‖v‖ ^ 2 := by
    rw [ContMDiffRiemannianMetric.ofLE_inner]
    exact ((sphereRoundMetric (E := E)).norm_sq q v).symm
  have hlim := tendsto_reducedVolume_einsteinFlow_atTop_of_preconnectedSpace (p := p.1)
    href ricciTensor_sphereRoundMetric_ofLE hc
    ((mul_add_inv_sub_one_lt_one_iff (mul_pos two_pos hc) T).2 hT)
  simp only [finrank_euclideanSpace_fin] at hlim
  exact hlim.congr (fun τ ↦ (reducedVolume_shrinkingCylinderMetric (τ := τ) hn p).symm)

end TauCeti
