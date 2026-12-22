/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.LocalBallComparison
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.GeodesicSpheres
import TauCeti.Analysis.Normed.Operator.NormBounds
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.Instances.ENNReal

/-!
# Convergence of volumes under pointed metric comparison

Local diffeomorphisms from a complete reference manifold into varying
Riemannian manifolds give convergence of the actual target ball volumes.
The maps need only be injective and have tangent norm distortion tending
uniformly to one on one fixed reference ball of radius larger than the test radius.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Corollary 44.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [CompleteSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {A : Type*} {N : A → Type*} [∀ a, PseudoEMetricSpace (N a)]
  [∀ a, ChartedSpace K (N a)] [∀ a, IsManifold J 1 (N a)]
  [∀ a, MeasurableSpace (N a)] [∀ a, BorelSpace (N a)] [∀ a, LindelofSpace (N a)]
  [∀ a, RiemannianBundle (fun y : N a ↦ TangentSpace J y)]
  [∀ a, IsContinuousRiemannianBundle F (fun y : N a ↦ TangentSpace J y)]
  [∀ a, IsRiemannianManifold J (N a)]

local instance pointedConvergenceContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- If the forward maps are eventually injective local diffeomorphisms on a fixed closed
ball of radius `R > r` and preserve tangent norms there with arbitrarily small multiplicative
distortion, the volumes of the corresponding target balls of radius `r` converge.
Target spaces may vary with the index. -/
theorem tendsto_riemannianVolume_eball_of_eventually_norm_mfderiv
    {l : Filter A} (f : ∀ a, M → N a) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hcomp : ∀ c : ℝ, 1 < c → ∀ᶠ a in l,
      IsLocalDiffeomorphOn I J 1 (f a) (closedBall p R) ∧
      InjOn (f a) (closedBall p R) ∧
      ∀ x ∈ ball p R, ∀ v : TangentSpace I x,
        ‖mfderiv I J (f a) x v‖ ≤ c * ‖v‖ ∧ ‖v‖ ≤ c * ‖mfderiv I J (f a) x v‖) :
    Tendsto (fun a ↦ riemannianVolume J (N a) (eball (f a p) (ENNReal.ofReal r))) l
      (𝓝 (riemannianVolume I M (eball p (ENNReal.ofReal r)))) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ riemannianVolume I M (eball p (ENNReal.ofReal s))) r :=
    by simpa only [eball_ofReal] using continuousAt_riemannianVolume_ball_of_completeSpace p hr
  refine ENNReal.tendsto_of_eventually_mul_bounds _ (Module.finrank ℝ E) hcont ?_
  have hratio : 1 < R / r := (lt_div_iff₀ hr).2 (by simpa using hrR)
  filter_upwards [Ioo_mem_nhdsGT hratio] with c hc
  have hcr : c * r ≤ R := (lt_div_iff₀ hr).1 hc.2 |>.le
  have hcpos : 0 < c := zero_lt_one.trans hc.1
  let C : ℝ≥0 := ⟨c, hcpos.le⟩
  have hC : 1 ≤ C := hc.1.le
  have hcoe : (C : ℝ≥0∞) = ENNReal.ofReal c := ENNReal.ofReal_coe_nnreal.symm
  have hR : (C : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (c * r) := by
    rw [hcoe, ← ENNReal.ofReal_mul hcpos.le]
  have hd : ENNReal.ofReal r / (C : ℝ≥0∞) = ENNReal.ofReal (r / c) := by
    rw [hcoe, ENNReal.ofReal_div_of_pos hcpos]
  have hB : closedEBall p ((C : ℝ≥0∞) * ENNReal.ofReal r) = closedBall p (c * r) := by
    rw [hR, closedEBall_ofReal (mul_nonneg hcpos.le hr.le)]
  let : ProperSpace M := Manifold.properSpace_of_completeSpace I
  filter_upwards [hcomp c hc.1] with a ⟨hf, hi, hnorm⟩
  have hsub := closedBall_subset_closedBall (x := p) hcr
  have hnorm' x (hx : x ∈ eball p ((C : ℝ≥0∞) * ENNReal.ofReal r)) :=
    hnorm x (ball_subset_ball hcr (by simpa only [hR, eball_ofReal] using hx))
  have hclosed : IsLocalDiffeomorphOn I J 1 (f a) (closedBall p (c * r)) ∧
      InjOn (f a) (closedBall p (c * r)) ∧ IsCompact (closedBall p (c * r)) :=
    ⟨fun x ↦ hf ⟨x, hsub x.property⟩, hi.mono hsub, isCompact_closedBall p (c * r)⟩
  rw [← hB] at hclosed
  have h := IsLocalDiffeomorphOn.riemannianVolume_eball_bounds_of_norm_mfderiv
    hclosed.1 hclosed.2.1 hclosed.2.2 hC
    (fun x hx v ↦ (hnorm' x hx v).1) (fun x hx v ↦ (hnorm' x hx v).2)
  rwa [hR, hd, hcoe] at h

/-- Uniform convergence of the pulled-back quadratic forms on unit tangent vectors
gives convergence of the target ball volumes at a positive radius `r`. The error estimate
and the injective local diffeomorphism conditions are required on one larger reference ball. -/
theorem tendsto_riemannianVolume_eball_of_eventually_inner_mfderiv
    {l : Filter A} (f : ∀ a, M → N a) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hcomp : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l,
      IsLocalDiffeomorphOn I J 1 (f a) (closedBall p R) ∧
      InjOn (f a) (closedBall p R) ∧
      ∀ x ∈ ball p R, ∀ v : TangentSpace I x, ‖v‖ = 1 →
        |⟪mfderiv I J (f a) x v, mfderiv I J (f a) x v⟫_ℝ - ⟪v, v⟫_ℝ| ≤ ε) :
    Tendsto (fun a ↦ riemannianVolume J (N a) (eball (f a p) (ENNReal.ofReal r))) l
      (𝓝 (riemannianVolume I M (eball p (ENNReal.ofReal r)))) := by
  apply tendsto_riemannianVolume_eball_of_eventually_norm_mfderiv f p hr hrR
  intro c hc
  have hε : 0 < (c - 1) / c := div_pos (sub_pos.mpr hc) (zero_lt_one.trans hc)
  filter_upwards [hcomp ((c - 1) / c) hε] with a ⟨hf, hi, herror⟩
  refine ⟨hf, hi, fun x hx v ↦ ?_⟩
  exact (mfderiv I J (f a) x).toLinearMap.norm_bounds_of_unit_sq_error hc.le
    (fun u hu ↦ by
      simpa only [ContinuousLinearMap.coe_coe, real_inner_self_eq_norm_sq] using herror x hx u hu) v

end TauCeti
