/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.MetricComparison.Local
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Compact localization for Ricci flow

Local Ricci control on a precompact reference ball keeps sufficiently small evolving
balls in one compact subset of the reference ball. A fixed smooth spatial cutoff can
therefore be chosen equal to one near the closure of their union.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 3.27–3.29.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Filter Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {a b : ℝ} {p x : M} {r R L : ℝ≥0∞} {K : ℝ≥0}

/-- A smooth cutoff with compact support inside the reference ball equals one on a neighborhood
of the closure of the union of the retained evolving balls. -/
theorem IsRicciFlowOn.exists_contMDiff_cutoff_eq_one_on_balls
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcompact : IsCompact (closure {y : M |
      riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) y) < r}))
    (hbudget : riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) x) + R < r)
    (hsmall : ENNReal.ofReal (Real.exp (K * (b - a))) * L ≤ R)
    (hRic : ∀ t ∈ interior (Icc a b), ∀ z : M,
      riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) z) < r →
      ∀ v : TangentSpace I z, (g t).ricciTensor z v v ≤ K * (g t).inner z v v) :
    ∃ χ : M → ℝ, CMDiff ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {y : M |
        riemannianEDist I (toWithMetric (g a) p) (toWithMetric (g a) y) < r} ∧
      ∀ᶠ y in 𝓝ˢ (closure (⋃ t ∈ Icc a b, {y : M |
        riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) < L})), χ y = 1 := by
  let e := homeomorph (g a)
  let U : Set (WithMetric (g a)) := {y | riemannianEDist I (toWithMetric (g a) p) y < r}
  let B : Set (WithMetric (g a)) := {y | riemannianEDist I (toWithMetric (g a) x) y ≤ R}
  have hUc : IsCompact (closure U) := e.symm.isCompact_preimage.mp <| by
    rw [e.symm.isOpenMap.preimage_closure_eq_closure_preimage e.symm.continuous]
    simpa only [e, coe_homeomorph_symm, U, preimage_ofPred_eq] using hcompact
  have hB : IsCompact B :=
    TauCeti.Manifold.isCompact_setOfPred_riemannianEDist_le_of_isCompact_closure hUc hbudget
  have hBU : B ⊆ U :=
    TauCeti.Manifold.setOfPred_riemannianEDist_le_subset_setOfPred_riemannianEDist_lt hbudget
  have hretained :=
    hflow.closure_biUnion_subset_setOfPred_riemannianEDist_le hbudget hsmall hRic
  have hU : IsOpen U := TauCeti.Manifold.isOpen_setOfPred_riemannianEDist_lt I _ r
  obtain ⟨χ, hχ, hone, hcomp, hsupp, hrange⟩ :=
    (e.symm.isCompact_preimage.mpr hB).exists_contMDiff_one_nhds_tsupport_subset I
      (hU.preimage e.symm.continuous) (preimage_mono hBU)
  refine ⟨χ, hχ, range_subset_iff.mpr hrange, hcomp, ?_, ?_⟩
  · simpa only [e, coe_homeomorph_symm, U, preimage_ofPred_eq] using hsupp
  · apply hone.filter_mono (nhdsSet_mono ?_)
    simpa only [e, coe_homeomorph_symm, B, preimage_ofPred_eq] using hretained

end TauCeti
