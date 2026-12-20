/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
import TauCeti.Geometry.Manifold.Riemannian.RicciFlow.MetricComparison

/-!
# Local distance comparison along Ricci flow

A Ricci bound on a ball for the reference metric compares distances to those
in any other slice, provided short paths joining the endpoints stay in the ball.
Nonnegative Ricci curvature gives monotonicity of distance across the time interval.

An upper Ricci bound on an initial reference ball also controls evolving balls.
If the initial closed ball of radius `R` about their center fits within the reference ball
by the distance budget and `exp (K * (b - a)) * L ≤ R`, the closure of the union of
the evolving open `L`-balls lies in that initial closed ball.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 3.15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ}

/-- Ricci control on a reference-time ball bounds the distance between endpoints
whose almost minimizing paths in that slice stay in the ball. -/
theorem IsRicciFlowOn.riemannianEDist_le_exp_mul_of_ricci_bound_on_ball
    (hflow : IsRicciFlowOn g S) (hS : Convex ℝ S) {s t : ℝ}
    (hs : s ∈ S) (ht : t ∈ S) {p x y : M} {r : ℝ≥0∞} {K : ℝ}
    (hxy : riemannianEDist I (toWithMetric (g s) p) (toWithMetric (g s) x) +
      riemannianEDist I (toWithMetric (g s) x) (toWithMetric (g s) y) < r)
    (hRic : ∀ u ∈ S, ∀ z : M,
      riemannianEDist I (toWithMetric (g s) p) (toWithMetric (g s) z) < r →
      ∀ v : TangentSpace I z, |(g u).ricciTensor z v v| ≤ K * (g u).inner z v v) :
    riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) ≤
      ENNReal.ofReal (Real.exp (K * |t - s|)) *
        riemannianEDist I (toWithMetric (g s) x) (toWithMetric (g s) y) := by
  let C : ℝ≥0 := ⟨Real.exp (K * |t - s|), (Real.exp_nonneg _)⟩
  have hcoe : (C : ℝ≥0∞) = ENNReal.ofReal (Real.exp (K * |t - s|)) :=
    ENNReal.ofReal_coe_nnreal.symm
  rw [← hcoe]
  apply riemannianEDist_toWithMetric_le_mul_toWithMetric_of_ball hxy
  intro z hz v
  exact TauCeti.Manifold.inner_self_le_exp_sq_of_ricci_bound g hS z v
    (fun u hu ↦ by simpa only [(g u).ricciTensor_def] using hflow.hasDerivWithinAt u hu z v v)
    K (fun u hu ↦ by simpa only [(g u).ricciTensor_def] using hRic u hu z hz v) hs ht

/-- Nonnegative Ricci curvature makes the Riemannian extended distance between
fixed points nonincreasing along a Ricci flow on a convex time set. -/
theorem IsRicciFlowOn.antitoneOn_riemannianEDist
    (hflow : IsRicciFlowOn g S) (hS : Convex ℝ S)
    (hRic : ∀ t ∈ interior S, ∀ z : M, ∀ v : TangentSpace I z, 0 ≤ (g t).ricciTensor z v v)
    (x y : M) :
    AntitoneOn (fun t ↦ riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y)) S := by
  intro s hs t ht hst
  have hle (z : M) (v : TangentSpace I z) :
      (g t).inner z v v ≤ (g s).inner z v v := by
    apply TauCeti.Manifold.antitoneOn_inner_self_of_ricci_flow g hS z v
      (hflow.isSmoothMetricFamilyOn.contDiffOn_inner z v v).continuousOn
      (fun u hu ↦ by
        simpa only [(g u).ricciTensor_def] using
          hflow.hasDerivWithinAt u (interior_subset hu) z v v)
      (fun u hu ↦ by simpa only [(g u).ricciTensor_def] using hRic u hu z v) hs ht hst
  simpa only [NNReal.coe_one, ENNReal.coe_one, one_pow, one_mul] using
    riemannianEDist_toWithMetric_le_mul_toWithMetric (C := 1) one_ne_zero
      (fun z v ↦ by simpa using hle z v) x y

section TerminalBall

variable {a b : ℝ} {p : M} {r : ℝ≥0∞} {K : ℝ}

/-- A common Ricci bound over a terminal ball controls distances between any two
times if the initial distance budget fits within the ball. Nonnegative Ricci
curvature transports the required spatial containment to the terminal slice. -/
theorem IsRicciFlowOn.riemannianEDist_le_exp_mul_of_ricci_bound_on_terminal_ball
    (hflow : IsRicciFlowOn g (Icc a b))
    (hRic : ∀ u ∈ interior (Icc a b), ∀ z : M, ∀ v : TangentSpace I z,
      0 ≤ (g u).ricciTensor z v v)
    (hbound : ∀ u ∈ Icc a b, ∀ z : M,
      riemannianEDist I (toWithMetric (g b) p) (toWithMetric (g b) z) < r →
      ∀ v : TangentSpace I z, |(g u).ricciTensor z v v| ≤ K * (g u).inner z v v)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {x y : M}
    (hxy : riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) x) +
      riemannianEDist I (toWithMetric (g a) x) (toWithMetric (g a) y) < r) :
    riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) ≤
      ENNReal.ofReal (Real.exp (K * |t - s|)) *
        riemannianEDist I (toWithMetric (g s) x) (toWithMetric (g s) y) := by
  have hab : a ≤ b := hs.1.trans hs.2
  have hmono (x y : M) := hflow.antitoneOn_riemannianEDist (convex_Icc a b) hRic x y
  refine hflow.riemannianEDist_le_exp_mul_of_ricci_bound_on_ball
    (convex_Icc a b) hs ht ((add_le_add
      (hmono p x (left_mem_Icc.mpr hab) hs hs.1)
      (hmono x y (left_mem_Icc.mpr hab) hs hs.1)).trans_lt hxy) ?_
  exact fun u hu z hz ↦ hbound u hu z
    ((hmono p z hs (right_mem_Icc.mpr hab) hs.2).trans_lt hz)

/-- A uniform Ricci bound on a terminal ball gives joint continuity of distance in
time and both endpoints on the part of the initial slice where the distance budget
fits within that ball. This includes both time endpoints. -/
theorem IsRicciFlowOn.continuousOn_riemannianEDist_of_ricci_bound_on_terminal_ball
    (hflow : IsRicciFlowOn g (Icc a b))
    (hRic : ∀ u ∈ interior (Icc a b), ∀ z : M, ∀ v : TangentSpace I z,
      0 ≤ (g u).ricciTensor z v v)
    (hbound : ∀ u ∈ Icc a b, ∀ z : M,
      riemannianEDist I (toWithMetric (g b) p) (toWithMetric (g b) z) < r →
      ∀ v : TangentSpace I z, |(g u).ricciTensor z v v| ≤ K * (g u).inner z v v) :
    ContinuousOn (fun q : ℝ × M × M ↦
      riemannianEDist I (toWithMetric (g q.1) q.2.1) (toWithMetric (g q.1) q.2.2))
      (Icc a b ×ˢ {q : M × M |
        riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) q.1) +
          riemannianEDist I (toWithMetric (g a) q.1) (toWithMetric (g a) q.2) < r}) := by
  exact WithMetric.continuousOn_riemannianEDist_of_le_exp_mul g K fun s hs t ht _ hq ↦
    hflow.riemannianEDist_le_exp_mul_of_ricci_bound_on_terminal_ball hRic hbound hs ht hq

end TerminalBall

section EvolvingBalls

variable {a b : ℝ} {p x : M} {r R L : ℝ≥0∞} {K : ℝ≥0}

/-- Under a local upper Ricci bound, the initial closed ball contains the closure of the union
of the small evolving balls when the reference radius budget holds. -/
theorem IsRicciFlowOn.closure_biUnion_subset_setOfPred_riemannianEDist_le
    (hflow : IsRicciFlowOn g (Icc a b))
    (hbudget : riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) x) + R < r)
    (hsmall : ENNReal.ofReal (Real.exp (K * (b - a))) * L ≤ R)
    (hRic : ∀ t ∈ interior (Icc a b), ∀ z : M,
      riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) z) < r →
      ∀ v : TangentSpace I z, (g t).ricciTensor z v v ≤ K * (g t).inner z v v) :
    closure (⋃ t ∈ Icc a b, {y : M |
      riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) < L}) ⊆
      {y : M | riemannianEDist I (toWithMetric (g a) x) (toWithMetric (g a) y) ≤ R} := by
  have hclosed : IsClosed {y : M |
      riemannianEDist I (toWithMetric (g a) x) (toWithMetric (g a) y) ≤ R} :=
    (TauCeti.Manifold.isClosed_setOfPred_riemannianEDist_le I _ R).preimage continuous_toWithMetric
  refine closure_minimal ?_ hclosed
  simp only [iUnion_subset_iff]
  intro t ht y hy
  let C : ℝ≥0 := ⟨Real.exp (K * (b - a)), Real.exp_nonneg _⟩
  have hCval : (C : ℝ) = Real.exp (K * (b - a)) := NNReal.coe_mk _ _
  have hC : C ≠ 0 := (NNReal.coe_pos.mp (hCval ▸ Real.exp_pos _)).ne'
  have hcoe : (C : ℝ≥0∞) = ENNReal.ofReal (Real.exp (K * (b - a))) := by
    rw [← hCval, ENNReal.ofReal_coe_nnreal]
  have hlt : riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) < L := hy
  have hdist : (C : ℝ≥0∞) * riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) ≤ R :=
    (mul_le_mul_right hlt.le _).trans (hcoe ▸ hsmall)
  have hpair : riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) x) +
      C * riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) < r :=
    (add_le_add_right hdist _).trans_lt hbudget
  refine (riemannianEDist_toWithMetric_le_mul_toWithMetric_of_target_ball hC hpair ?_).trans hdist
  intro z hz v
  rw [hCval]
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hderiv (s : ℝ) (hs : s ∈ Icc a t) := (hflow.hasDerivWithinAt s (hsub hs) z v v).mono hsub
  have hle := Manifold.inner_self_le_exp_mul_of_ricci_upper_bound g ht.1 z v
    (fun s hs ↦ (hderiv s hs).continuousWithinAt)
    (fun s hs ↦ hderiv s (interior_subset hs))
    (fun s hs ↦ hRic s (interior_mono hsub hs) z hz v)
  have hwle : Real.exp (2 * (K : ℝ) * (t - a)) ≤ Real.exp (K * (b - a)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htK := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) K.coe_nonneg
    nlinarith only [htK]
  exact hle.trans (mul_le_mul_of_nonneg_right hwle ((g t).toRiemannianMetric.inner_self_nonneg z v))

end EvolvingBalls

end TauCeti
