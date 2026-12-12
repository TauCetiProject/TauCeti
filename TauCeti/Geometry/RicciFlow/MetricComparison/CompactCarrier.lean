/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.RicciFlow.MetricComparison

/-!
# Compact localization for Ricci flow

Local Ricci control on a precompact reference ball keeps sufficiently small evolving
balls in one compact subset of the reference ball. A fixed smooth spatial cutoff can
therefore be chosen equal to one on all those evolving balls.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 3.27–3.29.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {a b : ℝ} {p x : M} {r R L : ℝ≥0∞} {K : ℝ≥0}

/-- A recentered closed ball in the initial slice is compact and contains the closure of
the union of the small evolving balls when the local Ricci bound and radius budget hold. -/
theorem IsRicciFlowOn.isCompact_closedBall_and_closure_iUnion_subset
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcompact : IsCompact (closure {y : M |
      riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) y) < r}))
    (hbudget : riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) x) + R < r)
    (hsmall : ENNReal.ofReal (Real.exp (K * (b - a))) * L ≤ R)
    (hRic : ∀ t ∈ Icc a b, ∀ z : M,
      riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) z) < r →
      ∀ v : TangentSpace I z, |(g t).ricciTensor z v v| ≤ K * (g t).inner z v v) :
    IsCompact {y : M |
      riemannianEDist I (toWithMetric (g a) x) (toWithMetric (g a) y) ≤ R} ∧
    closure (⋃ t ∈ Icc a b, {y : M |
      riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) < L}) ⊆
      {y : M | riemannianEDist I (toWithMetric (g a) x) (toWithMetric (g a) y) ≤ R} := by
  have hclosed : IsClosed {y : M |
      riemannianEDist I (toWithMetric (g a) x) (toWithMetric (g a) y) ≤ R} :=
    (TauCeti.Manifold.isClosed_setOfPred_riemannianEDist_le I _ R).preimage continuous_toWithMetric
  refine ⟨hcompact.of_isClosed_subset hclosed ?_, closure_minimal ?_ hclosed⟩
  · intro y hy
    apply subset_closure
    exact (riemannianEDist_triangle (y := toWithMetric (g a) x)).trans_lt
      ((add_le_add_right hy _).trans_lt hbudget)
  simp only [iUnion_subset_iff]
  intro t ht y hy
  let C : ℝ≥0 := ⟨Real.exp (K * (b - a)), Real.exp_nonneg _⟩
  have hC : C ≠ 0 := by
    exact_mod_cast (show (C : ℝ) ≠ 0 from (Real.exp_pos _).ne')
  have hcoe : (C : ℝ≥0∞) = ENNReal.ofReal (Real.exp (K * (b - a))) :=
    ENNReal.ofReal_coe_nnreal.symm
  have hlt : riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) < L := hy
  have hdist : (C : ℝ≥0∞) * riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) ≤ R :=
    (mul_le_mul_right hlt.le _).trans (hcoe ▸ hsmall)
  have hpair : riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) x) +
      C * riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) < r :=
    (add_le_add_right hdist _).trans_lt hbudget
  refine (riemannianEDist_toWithMetric_le_mul_toWithMetric_of_target_ball hC hpair ?_).trans hdist
  intro z hz v
  refine (TauCeti.Manifold.inner_self_le_exp_sq_of_ricci_bound g (convex_Icc a b) z v
    (fun s hs ↦ by simpa only [(g s).ricciTensor_def] using hflow.hasDerivWithinAt s hs z v v)
    K (fun s hs ↦ by simpa only [(g s).ricciTensor_def] using hRic s hs z hz v)
    ht (left_mem_Icc.mpr (ht.1.trans ht.2))).trans ?_
  have hexp : Real.exp (K * |a - t|) ≤ (C : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) K.coe_nonneg)
  have hin : 0 ≤ (g t).inner z v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((g t).pos z v hv).le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) hexp 2) hin

/-- A smooth cutoff supported in the reference ball can equal one on all the retained
evolving balls simultaneously. Its support closure is compact and lies in the reference ball. -/
theorem IsRicciFlowOn.exists_contMDiff_cutoff_eq_one_on_balls
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcompact : IsCompact (closure {y : M |
      riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) y) < r}))
    (hbudget : riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) x) + R < r)
    (hsmall : ENNReal.ofReal (Real.exp (K * (b - a))) * L < R)
    (hRic : ∀ t ∈ Icc a b, ∀ z : M,
      riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) z) < r →
      ∀ v : TangentSpace I z, |(g t).ricciTensor z v v| ≤ K * (g t).inner z v v) :
    ∃ χ : M → ℝ, CMDiff ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {y : M |
        riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) y) < r} ∧
      ∀ t ∈ Icc a b, ∀ y : M,
        riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) < L → χ y = 1 := by
  let U := {y : M | riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) y) < r}
  let B := {y : M | riemannianEDist I (toWithMetric (g a) x) (toWithMetric (g a) y) ≤ R}
  obtain ⟨hB, hretained⟩ := hflow.isCompact_closedBall_and_closure_iUnion_subset
    hcompact hbudget hsmall.le hRic
  have hU : IsOpen U :=
    (TauCeti.Manifold.isOpen_setOfPred_riemannianEDist_lt I _ r).preimage continuous_toWithMetric
  have hBU : B ⊆ U :=
    fun _ hy ↦ (riemannianEDist_triangle (y := toWithMetric (g a) x)).trans_lt
      ((add_le_add_right hy _).trans_lt hbudget)
  obtain ⟨χ, hχ, hone, hcomp, hsupp, hrange⟩ :=
    hB.exists_contMDiff_one_nhds_tsupport_subset I hU hBU
  refine ⟨χ, hχ, range_subset_iff.mpr hrange, hcomp, hsupp, ?_⟩
  intro t ht y hy
  exact hone.self_of_nhdsSet y (hretained (subset_closure (mem_iUnion₂.mpr ⟨t, ht, hy⟩)))

end TauCeti
