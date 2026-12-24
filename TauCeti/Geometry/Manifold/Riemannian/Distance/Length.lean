/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Real Riemannian distance and length

The real intrinsic distance between the endpoints of a continuously differentiable curve is
bounded by its real length. For curves continuous on the closed interval and `C¹` in its
interior, the extended distance is bounded by the integral of the speed when it is integrable.

## Main results

* `TauCeti.Manifold.toReal_riemannianEDist_le_toReal_pathELength`: the real distance between
  the endpoints of a `C¹` curve is bounded by its real length.
* `TauCeti.IsRiemannianManifold.edist_le_ofReal_integral_norm_curveVelocity`: the endpoint distance
  is bounded by the speed integral for a continuous curve that is `C¹` in the interval interior.
* `TauCeti.Manifold.dist_eq_sub_of_norm_curveVelocity_eq_one`: every ordered subinterval of
  a distance-realizing unit-speed segment realizes distance.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The real intrinsic distance between the endpoints of a `C¹` curve is at most
its real length on an ordered closed interval. -/
theorem toReal_riemannianEDist_le_toReal_pathELength [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {a b : ℝ} (hγ : CMDiff[Icc a b] 1 γ) (hab : a ≤ b) :
    (riemannianEDist I (γ a) (γ b)).toReal ≤ (pathELength I γ a b).toReal := by
  have hle := riemannianEDist_le_pathELength hγ rfl rfl hab
  refine ENNReal.toReal_mono ?_ hle
  rw [hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl]
  exact ENNReal.ofReal_ne_top

section Metric

variable {M : Type*} [MetricSpace M] [ChartedSpace H M]

/-- Every ordered subinterval of a distance-realizing unit-speed segment realizes distance. -/
theorem dist_eq_sub_of_norm_curveVelocity_eq_one
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {γ : ℝ → M} {a b s t : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hspeed : ∀ u ∈ Icc a b, ‖curveVelocity I γ u‖ = 1)
    (hmin : dist (γ a) (γ b) = b - a) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    dist (γ s) (γ t) = t - s := by
  have dist_le (u v : ℝ) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
      dist (γ u) (γ v) ≤ v - u := by
    have hsub := Icc_subset_Icc hau hvb
    have hlen : Manifold.pathELength I γ u v = ENNReal.ofReal (v - u) :=
      pathELength_eq_of_norm_curveVelocity_eq_one fun x hx ↦
        hspeed x (hsub (Ioo_subset_Icc_self hx))
    have h := TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength I
      (hγ.mono hsub) rfl rfl huv (by rw [hlen]; exact ENNReal.ofReal_ne_top)
    simpa only [hlen, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)] using h
  have hleft := dist_le a s le_rfl has (hst.trans htb)
  have hmiddle := dist_le s t has hst htb
  have hright := dist_le t b (has.trans hst) htb le_rfl
  have htri := dist_triangle4 (γ a) (γ s) (γ t) (γ b)
  rw [hmin] at htri
  linarith

end Metric

end TauCeti.Manifold

open Filter MeasureTheory
open scoped ENNReal

namespace TauCeti.IsRiemannianManifold

open _root_.TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A continuous curve that is `C¹` on the open interval and has integrable speed has endpoint
distance at most the speed integral. -/
theorem edist_le_ofReal_integral_norm_curveVelocity {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hreg : ContMDiffOn 𝓘(ℝ) I 1 γ (Ioo a b))
    (hV : IntervalIntegrable (fun s ↦ ‖curveVelocity I γ s‖) volume a b) :
    edist (γ a) (γ b) ≤ ENNReal.ofReal (∫ s in a..b, ‖curveVelocity I γ s‖) := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp
  let C : ℝ≥0∞ := ENNReal.ofReal (∫ s in a..b, ‖curveVelocity I γ s‖)
  have hordered (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
      edist (γ s) (γ t) ≤ C := by
    have hsub : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
    calc
      edist (γ s) (γ t) ≤ Manifold.pathELength I γ s t :=
        IsRiemannianManifold.edist_le_pathELength (hreg.mono hsub) hst
      _ = ENNReal.ofReal (∫ r in s..t, ‖curveVelocity I γ r‖) :=
        hreg.pathELength_eq_ofReal_integral_norm_curveVelocity isOpen_Ioo
          (by rwa [uIcc_of_le hst])
      _ ≤ C := ENNReal.ofReal_le_ofReal
        (intervalIntegral.integral_mono_interval hs.1.le hst ht.2.le
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hV)
  have hinterior (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
      edist (γ s) (γ t) ≤ C := by
    obtain hst | hts := le_total s t
    · exact hordered s t hs ht hst
    · rw [edist_comm]
      exact hordered t s ht hs hts
  have hclosure : γ '' Icc a b ⊆ closure (γ '' Ioo a b) := by
    rw [← closure_Ioo hab.ne] at hγ ⊢
    exact hγ.image_closure
  have hdiam : Metric.ediam (γ '' Ioo a b) ≤ C := by
    apply Metric.ediam_le
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact hinterior s t hs ht
  exact Metric.edist_le_of_ediam_le
    (hclosure (mem_image_of_mem γ ⟨le_rfl, hab.le⟩))
    (hclosure (mem_image_of_mem γ ⟨hab.le, le_rfl⟩))
    (by rwa [Metric.ediam_closure])

end TauCeti.IsRiemannianManifold
