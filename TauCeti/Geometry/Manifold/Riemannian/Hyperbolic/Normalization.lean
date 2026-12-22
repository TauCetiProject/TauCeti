/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.ClosedSurface
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# The hyperbolic representative of a conformal class

On a closed connected surface of negative Euler characteristic, uniformization selects a
hyperbolic representative for every smooth conformal class. Pullback along a smooth local
diffeomorphism between such surfaces preserves conformality and scalar curvature, so uniqueness
makes this choice natural under pullback. For diffeomorphisms this gives compatibility with
changes of marking in the marked hyperbolic model of Teichmüller space. Equality of the chosen
representatives characterizes conformality, and an already hyperbolic metric is recovered by the
choice.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, Chapter 2, §§2.1–2.4.
* Formal precedents in shuxuezhuyi's Lean Low-Dimensional Topology are
  [OriginalHyperbolicMetricConformalNormalization](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalHyperbolicMetricConformalNormalization.lean)
  for the normalization and
  [OriginalCurvatureSliceOrbitRealization](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalCurvatureSliceOrbitRealization.lean)
  for its use with pullback. These sources are distributed under the
  [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Module TauCeti
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [PreconnectedSpace M]

section Representative

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  (hE : finrank ℝ E = 2)
  (hχ : haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M; eulerChar M < 0)

/-- The canonical hyperbolic metric in the conformal class of `g` on a closed connected surface
of negative Euler characteristic. -/
noncomputable def hyperbolicRepresentative : HyperbolicMetric (I := 𝓘(ℝ, E)) (M := M) :=
  (g.existsUnique_hyperbolicMetric_mem_conformalClass_of_eulerChar_neg hE hχ).exists.choose

/-- The hyperbolic representative lies in the conformal class of the original metric. -/
@[simp]
theorem hyperbolicRepresentative_mem_conformalClass :
    (g.hyperbolicRepresentative hE hχ).metric ∈ g.conformalClass :=
  (g.existsUnique_hyperbolicMetric_mem_conformalClass_of_eulerChar_neg hE hχ).exists.choose_spec

/-- A hyperbolic metric is the chosen representative precisely when it belongs to the original
metric's conformal class. -/
theorem hyperbolicRepresentative_eq_iff {G : HyperbolicMetric (I := 𝓘(ℝ, E)) (M := M)} :
    g.hyperbolicRepresentative hE hχ = G ↔ G.metric ∈ g.conformalClass :=
  ⟨fun h ↦ h ▸ g.hyperbolicRepresentative_mem_conformalClass hE hχ,
    fun h ↦ (g.existsUnique_hyperbolicMetric_mem_conformalClass_of_eulerChar_neg hE hχ).unique
      (g.hyperbolicRepresentative_mem_conformalClass hE hχ) h⟩

/-- An already hyperbolic metric is its own hyperbolic representative. -/
@[simp]
theorem hyperbolicRepresentative_metric (G : HyperbolicMetric (I := 𝓘(ℝ, E)) (M := M)) :
    G.metric.hyperbolicRepresentative hE hχ = G :=
  (G.metric.hyperbolicRepresentative_eq_iff hE hχ).2 G.metric.self_mem_conformalClass

/-- Conformal metrics have the same hyperbolic representative. -/
theorem hyperbolicRepresentative_eq_of_mem_conformalClass
    {g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
    (hg : g' ∈ g.conformalClass) :
    g.hyperbolicRepresentative hE hχ = g'.hyperbolicRepresentative hE hχ :=
  (g.hyperbolicRepresentative_eq_iff hE hχ).2
    (mem_conformalClass_trans hg (g'.hyperbolicRepresentative_mem_conformalClass hE hχ))

/-- Two metrics have equal hyperbolic representatives exactly when they are conformal. -/
theorem hyperbolicRepresentative_eq_hyperbolicRepresentative_iff
    {g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)} :
    g.hyperbolicRepresentative hE hχ = g'.hyperbolicRepresentative hE hχ ↔ g' ∈ g.conformalClass :=
  ⟨fun h ↦ mem_conformalClass_trans ((g.hyperbolicRepresentative_eq_iff hE hχ).1 h)
    (mem_conformalClass_comm.1 (g'.hyperbolicRepresentative_mem_conformalClass hE hχ)),
    g.hyperbolicRepresentative_eq_of_mem_conformalClass hE hχ⟩

end Representative

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {N : Type} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- Between closed connected surfaces of negative Euler characteristic, the hyperbolic
representative commutes with pullback along any smooth map with everywhere invertible manifold
derivative. -/
theorem hyperbolicRepresentative_pullback_of_isInvertible
    [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
    (f : M → N) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) (∞ + 1) f)
    (hinv : ∀ x, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).IsInvertible)
    (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2)
    (hχM : haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M; eulerChar M < 0)
    (hχN : haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, F)) N; eulerChar N < 0) :
    ((g.pullback f hf fun x ↦ (hinv x).injective).hyperbolicRepresentative hE hχM).metric =
      (g.hyperbolicRepresentative hF hχN).metric.pullback f hf fun x ↦ (hinv x).injective := by
  let g₀ := g.pullback f hf fun x ↦ (hinv x).injective
  let G := g.hyperbolicRepresentative hF hχN
  let g' := G.metric.pullback f hf fun x ↦ (hinv x).injective
  have hcurv : g'.IsConstantCurvatureTensor (-1) := by
    rw [g'.isConstantCurvatureTensor_iff_scalarCurvature_eq_of_finrank_eq_two hE]
    intro x
    simpa only [mul_neg_one] using
      (G.metric.scalarCurvature_pullback_of_isInvertible hf hinv x).trans
        (G.scalarCurvature_metric_of_finrank_eq_two hF (f x))
  have hmem : (HyperbolicMetric.ofCompactSpace hcurv).metric ∈ g₀.conformalClass := by
    rw [HyperbolicMetric.metric_ofCompactSpace]
    exact pullback_mem_conformalClass_pullback
      (g.hyperbolicRepresentative_mem_conformalClass hF hχN)
  simpa only [HyperbolicMetric.metric_ofCompactSpace] using congrArg HyperbolicMetric.metric
    ((g₀.hyperbolicRepresentative_eq_iff hE hχM).2 hmem)

/-- The hyperbolic representative commutes with pulling back along a smooth diffeomorphism
from a closed connected surface of negative Euler characteristic. -/
theorem hyperbolicRepresentative_pullback
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
    (f : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) (hE : finrank ℝ E = 2)
    (hχM : haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M; eulerChar M < 0) :
    let t2N : T2Space N := f.toHomeomorph.t2Space
    let compactN : CompactSpace N := f.toHomeomorph.compactSpace
    let preconnectedN : PreconnectedSpace N :=
      f.surjective.denseRange.preconnectedSpace f.continuous
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, F)) N
    let hF : finrank ℝ F = 2 := by
      rcases isEmpty_or_nonempty M with hM | hM
      · simp [eulerChar_of_discreteTopology] at hχM
      · obtain ⟨x⟩ := hM
        exact ((f.isLocalDiffeomorph x).finrank_eq (by simp)).symm.trans hE
    let hχN : eulerChar N < 0 := f.toHomeomorph.eulerChar_eq ▸ hχM
    let hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) (∞ + 1) f := by simpa using f.contMDiff
    let hinj (x : M) : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :=
      (f.isInvertible_mfderiv (x := x) (by simp)).injective
    ((g.pullback f hf hinj).hyperbolicRepresentative hE hχM).metric =
      (g.hyperbolicRepresentative hF hχN).metric.pullback f hf hinj := by
  intro t2N compactN preconnectedN hF hχN hf
  exact g.hyperbolicRepresentative_pullback_of_isInvertible f hf
    (fun x ↦ f.isInvertible_mfderiv (x := x) (by simp)) hE hF hχM hχN

end Bundle.ContMDiffRiemannianMetric
