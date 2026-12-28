/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Domain
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.Shortening
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.ExpKernel
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Normal neighborhoods along minimizing rays

A compact radial segment ending at a nonterminal minimizing vector lies in a convex
normal domain. The longer minimizing segment excludes conjugate points along the
compact segment; the exponential is also injective there, since it preserves distance
from the center on that segment.

## Main results

* `TauCeti.Manifold.injective_mfderiv_riemannianExp_of_mem_nonterminalMinimizingVectors`:
  before the cut time, the exponential differential is injective.
* `TauCeti.Manifold.exists_convex_isNormalDomain_of_mem_nonterminalMinimizingVectors`:
  every nonterminal minimizing vector belongs to a convex normal domain.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Proposition 10.32(a).
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Function Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {p : M} {R : ℝ} {v : TangentSpace I p}

/-- The differential of the exponential is injective at a vector with a strictly longer
minimizing multiple. -/
theorem injective_mfderiv_riemannianExp_of_mem_nonterminalMinimizingVectors
    (hv : v ∈ nonterminalMinimizingVectors (I := I) p R) :
    Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v) := by
  obtain ⟨a, ha, hav⟩ := mem_nonterminalMinimizingVectors.mp hv
  have haI : a ∈ geodesicInterval I M p v :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mpr (minimizingVectors_subset_expDomain hav)
  have h1I := ordConnected_geodesicInterval.out zero_mem_geodesicInterval haI
    (show (1 : ℝ) ∈ Icc 0 a from ⟨zero_le_one, ha.le⟩)
  let γ := fun t : ℝ ↦ riemannianExp I M p (t • v)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 a) :=
    isGeodesicCurveOn_riemannianExp_smul_Icc (zero_lt_one.trans ha)
      zero_mem_geodesicInterval haI
  have hlen : Manifold.pathELength I γ 0 a = edist (γ 0) (γ a) := by
    rw [pathELength_riemannianExp_smul_of_mem_geodesicInterval zero_mem_geodesicInterval haI,
      sub_zero, edist_dist]
    -- Unfold the radial curve to use the minimizing condition for its endpoint.
    change ‖v‖ₑ * ENNReal.ofReal a = ENNReal.ofReal (dist (riemannianExp I M p (0 • v))
      (riemannianExp I M p (a • v)))
    rw [zero_smul, riemannianExp_zero, (mem_minimizingVectors.mp hav).2,
      norm_smul_of_nonneg (zero_lt_one.trans ha).le, ENNReal.ofReal_mul (zero_lt_one.trans ha).le,
      ofReal_norm, mul_comm]
  have hnc := hγ.not_isConjugateOn_of_length_minimizing zero_lt_one ha
    (fun η hη hη₀ hη₁ ↦ by
      rw [hlen, ← hη₀, ← hη₁]
      exact IsRiemannianManifold.edist_le_pathELength
        (hη.contMDiffOn.of_le (by simp)) zero_le_one)
  have hiff := isConjugateOn_iff_not_injective_mfderiv_riemannianExp
    (isGeodesicCurveOn_riemannianExp_smul_Icc zero_lt_one zero_mem_geodesicInterval h1I)
    isPreconnected_Icc (ordConnected_geodesicInterval.out zero_mem_geodesicInterval h1I)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) one_ne_zero
  exact (one_smul ℝ v) ▸ not_not.mp (mt hiff.mpr hnc)

/-- A nonterminal minimizing vector lies in an open convex normal domain about the origin.
In particular the entire radial segment to that vector is contained in the domain. -/
theorem exists_convex_isNormalDomain_of_mem_nonterminalMinimizingVectors
    (hv : v ∈ nonterminalMinimizingVectors (I := I) p R) :
    ∃ U, IsNormalDomain I M p U ∧ Convex ℝ U ∧ v ∈ U := by
  let K := segment ℝ (0 : TangentSpace I p) v
  have hKimg : K = (fun t : ℝ ↦ t • v) '' Icc 0 1 := by
    simp [K, segment_eq_image']
  have hKnt : K ⊆ nonterminalMinimizingVectors (I := I) p R := by
    rw [hKimg]
    rintro _ ⟨t, ht, rfl⟩
    exact smul_mem_nonterminalMinimizingVectors hv ht
  have hKdom : K ⊆ expDomain I M p := hKnt.trans
    (nonterminalMinimizingVectors_subset_minimizingVectors.trans minimizingVectors_subset_expDomain)
  let f := riemannianExp I M p
  have hl (x : TangentSpace I p) (hx : x ∈ K) :
      IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ f x :=
    isLocalDiffeomorphAt_of_injective_mfderiv (contMDiffOn_riemannianExp p)
      (isOpen_expDomain p) (hKdom hx) BoundarylessManifold.isInteriorPoint (by simp)
      (injective_mfderiv_riemannianExp_of_mem_nonterminalMinimizingVectors (hKnt hx))
      (tangentSpaceCastModel I p).toLinearEquiv.finrank_eq
  have hinj : InjOn f K := injOn_riemannianExp_nonterminalMinimizingVectors.mono hKnt
  have hK : IsCompact K := hKimg ▸ isCompact_Icc.image (continuous_id.smul continuous_const)
  obtain ⟨U, hU, hKU, hfU, hloc⟩ := hinj.exists_isOpen_superset_isLocalDiffeomorphOn hK hl
  obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open
    (hU.inter (isOpen_expDomain p)) (subset_inter hKU hKdom)
  have hsub := self_subset_thickening hε K
  have hzero := hsub (left_mem_segment ℝ (0 : TangentSpace I p) v)
  have hconv : Convex ℝ (thickening ε K) := (convex_segment _ _).thickening ε
  exact ⟨thickening ε K,
    ⟨isOpen_thickening, hzero, hconv.starConvex hzero, fun _ hx ↦ (hεU hx).2,
      hfU.mono fun _ hx ↦ (hεU hx).1, fun x ↦ hloc ⟨x, (hεU x.property).1⟩⟩,
    hconv, hsub (right_mem_segment ℝ (0 : TangentSpace I p) v)⟩

end TauCeti.Manifold
