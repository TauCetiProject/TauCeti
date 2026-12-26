/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import Mathlib.Order.LiminfLimsup
import TauCeti.Geometry.Manifold.Riemannian.Isometry.BallVolume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Rescale
import TauCeti.Topology.Instances.ENNReal

/-!
# The upper asymptotic volume ratio

The upper asymptotic volume ratio is the upper limit of ball volume divided by the radius to
the dimension. It is independent of the basepoint within each finite-distance component and
invariant under constant rescaling. It is also invariant under Riemannian isometries when the
ambient and Riemannian distances agree on both manifolds (`IsRiemannianManifold`).

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Corollary 44.1.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Metric TauCeti TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

variable (I M) in
/-- The upper limit at infinite radius of the ball volume divided by the radius to the
dimension, using the ambient metric balls. -/
def riemannianUpperAsymptoticVolumeRatio (p : M) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ riemannianVolume I M (eball p (ENNReal.ofReal r)) /
    ENNReal.ofReal r ^ Module.finrank ℝ E) atTop

variable (I M) in
/-- The upper asymptotic volume ratio is the upper limit of normalized ball volumes. -/
theorem riemannianUpperAsymptoticVolumeRatio_def (p : M) :
    riemannianUpperAsymptoticVolumeRatio I M p =
      limsup (fun r : ℝ ↦ riemannianVolume I M (eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal r ^ Module.finrank ℝ E) atTop := (rfl)

variable (I) in
/-- If the normalized ball volumes converge, their limit is the upper asymptotic volume ratio. -/
theorem riemannianUpperAsymptoticVolumeRatio_eq_of_tendsto (p : M) {L : ℝ≥0∞}
    (h : Tendsto (fun r : ℝ ↦ riemannianVolume I M (eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal r ^ Module.finrank ℝ E) atTop (𝓝 L)) :
    riemannianUpperAsymptoticVolumeRatio I M p = L := by
  rw [riemannianUpperAsymptoticVolumeRatio_def]
  exact h.limsup_eq

variable (I) in
/-- Basepoints at finite distance have the same upper asymptotic volume ratio. -/
theorem riemannianUpperAsymptoticVolumeRatio_eq_of_edist_ne_top
    (p q : M) (hpq : edist p q ≠ ⊤) :
    riemannianUpperAsymptoticVolumeRatio I M p = riemannianUpperAsymptoticVolumeRatio I M q := by
  suffices h : ∀ x y : M, edist x y ≠ ⊤ →
      riemannianUpperAsymptoticVolumeRatio I M x ≤ riemannianUpperAsymptoticVolumeRatio I M y from
    le_antisymm (h p q hpq) (h q p (by rwa [edist_comm]))
  intro x y hxy
  rw [riemannianUpperAsymptoticVolumeRatio_def, riemannianUpperAsymptoticVolumeRatio_def]
  apply ENNReal.limsup_div_pow_le_of_eventually_le_comp_add (c := (edist x y).toReal)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  apply measure_mono
  apply Metric.eball_subset _ hxy
  rw [ENNReal.ofReal_add hr ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hxy, add_comm]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [PseudoEMetricSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]
  [IsRiemannianManifold I M] [IsRiemannianManifold J N]

/-- A Riemannian isometry preserves the upper asymptotic volume ratio at corresponding points. -/
@[simp] theorem RiemannianIsometry.riemannianUpperAsymptoticVolumeRatio_eq
    (Φ : RiemannianIsometry I J M N) (p : M) :
    riemannianUpperAsymptoticVolumeRatio J N (Φ p) =
      riemannianUpperAsymptoticVolumeRatio I M p := by
  have hdim := Φ.isLocalRiemannianIsometry.finrank_eq p
  rw [riemannianUpperAsymptoticVolumeRatio_def, riemannianUpperAsymptoticVolumeRatio_def, hdim]
  apply limsup_congr
  exact Eventually.of_forall fun r ↦ by
    have hvol := Φ.riemannianVolume_riemannianEDist_lt p (ENNReal.ofReal r)
    simp only [← IsRiemannianManifold.out (I := I), ← IsRiemannianManifold.out (I := J),
      ← mem_eball, Set.ofPred_mem_eq] at hvol
    rw [hvol]

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T3Space M]
  [IsManifold I 1 M] [LindelofSpace M] {n : ℕ∞ω}

/-- Multiplying the metric by a positive constant preserves the upper asymptotic volume ratio. -/
@[simp] theorem riemannianUpperAsymptoticVolumeRatio_rescale_const
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) {c : ℝ} (hc : 0 < c)
    (p : M) :
    let gs := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    letI : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
    letI : EMetricSpace (WithMetric gs) := .ofRiemannianMetric I _
    riemannianUpperAsymptoticVolumeRatio I _ (toWithMetric gs p) =
      riemannianUpperAsymptoticVolumeRatio I _ (toWithMetric g p) := by
  let gs := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
  let : EMetricSpace (WithMetric gs) := .ofRiemannianMetric I _
  let v (r : ℝ) : ℝ≥0∞ :=
    riemannianVolume I _ (eball (toWithMetric g p) (ENNReal.ofReal r)) /
      ENNReal.ofReal r ^ Module.finrank ℝ E
  have hs := Real.sqrt_pos.mpr hc
  calc
    riemannianUpperAsymptoticVolumeRatio I _ (toWithMetric gs p) =
        limsup (v ∘ fun r ↦ r / Real.sqrt c) atTop := by
      rw [riemannianUpperAsymptoticVolumeRatio_def]
      apply limsup_congr
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hball := g.riemannianVolume_eball_rescale_const hc p (ENNReal.ofReal r)
      rw [← ENNReal.ofReal_div_of_pos hs] at hball
      have hradius :
          ENNReal.ofReal r ^ Module.finrank ℝ E =
            ENNReal.ofReal (Real.sqrt c ^ Module.finrank ℝ E) *
              ENNReal.ofReal (r / Real.sqrt c) ^ Module.finrank ℝ E := by
        rw [← ENNReal.ofReal_pow (div_nonneg hr.le hs.le),
          ← ENNReal.ofReal_mul (pow_nonneg hs.le _), ← mul_pow,
          mul_div_cancel₀ r hs.ne', ENNReal.ofReal_pow hr.le]
      dsimp only [Function.comp_apply, v]
      rw [hball, hradius,
        ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hs _))
          ENNReal.ofReal_ne_top]
    _ = riemannianUpperAsymptoticVolumeRatio I _ (toWithMetric g p) := by
      rw [limsup_comp, map_div_atTop_eq _ hs, riemannianUpperAsymptoticVolumeRatio_def]

end Bundle.ContMDiffRiemannianMetric
