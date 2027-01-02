/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Besov.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.SobolevPairing

/-!
# The `L²` pairing of the Besov spaces with smooth sections

Let `V` be a smooth real vector bundle of finite rank over a compact Riemannian manifold `M`, with
a smooth fibre metric `g`. For a smooth section `v` of `V`, the functional `u ↦ ∫ g(v, u) dV` on
smooth sections extends to every distributional section `u`: it is the value of `u` at the
dual-density test `g(v, ·) ρ`, for the Riemannian density `ρ` (`TauCeti.BundleTest.dualDensityCLE`).
On the Besov space `B^s_{p,q}(V)` of a square chart partition this is a continuous linear
functional, for every real order `s` and all `1 ≤ p, q ≤ ∞`
(`TauCeti.SquareChartPartition.besovMetricPairing`). It is compatible with the inclusions between
Besov spaces, positive definite on smooth sections, and an element of `B^s_{p,q}(V)` that pairs to
zero with every smooth section vanishes.

It is the counterpart on the Besov scale of the pairing
`TauCeti.SquareChartPartition.besselPotentialMetricPairing` of the spaces `H^{s,p}`.

## Main definitions

* `TauCeti.SquareChartPartition.besovMetricPairing`: the pairing `(v, u) ↦ ∫ g(v, u) dV` of smooth
  sections with `B^s_{p,q}(V)`, linear in `v` with values in the continuous functionals.

## Main results

* `TauCeti.SquareChartPartition.besovMetricPairing_besovOfContMDiffSection`: on smooth sections it
  is the integral `∫ g(v, u) dV`.
* `TauCeti.SquareChartPartition.besovMetricPairing_besovInclusion`,
  `TauCeti.SquareChartPartition.besovMetricPairing_besovInclusionOfLT`,
  `TauCeti.SquareChartPartition.besovMetricPairing_besovInclusionOfExponentLE`: compatibility with
  the inclusions between Besov spaces.
* `TauCeti.SquareChartPartition.besovMetricPairing_self_eq_zero_iff`: positive definiteness on
  smooth sections.
* `TauCeti.SquareChartPartition.eq_zero_of_forall_besovMetricPairing_eq_zero`: nondegeneracy.

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.11 (the duality of Besov spaces
  through the extension of the `L²` pairing).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ENNReal Manifold ContDiff

namespace TauCeti.SquareChartPartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable (s p q) in
/-- **The `L²` pairing of `B^s_{p,q}` with smooth sections.** For a smooth fibre metric `g` on `V`
over a compact Riemannian manifold, the continuous linear functional on `B^s_{p,q}(V)` given by a
smooth section `v`, which extends `u ↦ ∫ g(v, u) dV` from smooth sections `u`
(`TauCeti.SquareChartPartition.besovMetricPairing_besovOfContMDiffSection`). It is the value at the
dual-density test `g(v, ·) ρ`, for the Riemannian density `ρ`
(`TauCeti.SquareChartPartition.besovMetricPairing_apply`). -/
def besovMetricPairing : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] B.besovSpace φ s p q →L[ℝ] ℝ where
  toFun v :=
    { toFun u := B.besovToDistribution φ s p q u
        (BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero
          (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V v))
      map_add' u u' := by simp
      map_smul' c u := by simp
      cont := B.continuous_besovToDistribution_apply φ s p q _ }
  map_add' v v' := by ext; simp
  map_smul' c v := by ext; simp

/-- The pairing with `v` is the value at the dual-density test `g(v, ·) ρ`. -/
theorem besovMetricPairing_apply (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (u : B.besovSpace φ s p q) :
    B.besovMetricPairing φ s p q g v u = B.besovToDistribution φ s p q u
      (BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero
        (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V v)) :=
  (rfl)

/-- On smooth sections the pairing is the `L²` inner product `∫ g(v, u) dV`. -/
@[simp]
theorem besovMetricPairing_besovOfContMDiffSection [MeasurableSpace M] [BorelSpace M]
    (v u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.besovMetricPairing φ s p q g v (B.besovOfContMDiffSection φ s p q u) =
      ∫ x, g.inner x (v x) (u x) ∂riemannianVolume 𝓘(ℝ, E) M := by
  rw [besovMetricPairing_apply, besovToDistribution_besovOfContMDiffSection,
    BundleDistribution.ofSection_apply (u.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E)),
    ← g.integralDensity_inner_smul_riemannianDensitySection (.inl v.isClosed_tsupport.isCompact)]
  simp only [BundleTest.dualDensityCLE_apply_apply, BundleTest.ofCompactSpace_apply]

/-- The inclusions `B^s_{p,q} ⊆ B^{s'}_{p,q'}` do not change the pairing. -/
@[simp]
theorem besovMetricPairing_besovInclusion {s' : ℝ} {q' : ℝ≥0∞} [Fact (1 ≤ q')] (hs : s' ≤ s)
    (hq : q ≤ q') (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (u : B.besovSpace φ s p q) :
    B.besovMetricPairing φ s' p q' g v (B.besovInclusion φ p hs hq u) =
      B.besovMetricPairing φ s p q g v u := by
  simp [besovMetricPairing_apply]

/-- The inclusions `B^s_{p,q} ⊆ B^{s'}_{p,q'}`, `s' < s`, for arbitrary `q, q'`, do not change the
pairing. -/
@[simp]
theorem besovMetricPairing_besovInclusionOfLT {s' : ℝ} {q' : ℝ≥0∞} [Fact (1 ≤ q')] (hs : s' < s)
    (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (u : B.besovSpace φ s p q) :
    B.besovMetricPairing φ s' p q' g v (B.besovInclusionOfLT φ p q q' hs u) =
      B.besovMetricPairing φ s p q g v u := by
  simp [besovMetricPairing_apply]

/-- The inclusions `B^s_{p,q} ⊆ B^{s - n (1/p - 1/r)}_{r,q}`, `p ≤ r`, do not change the
pairing. -/
@[simp]
theorem besovMetricPairing_besovInclusionOfExponentLE {r : ℝ≥0∞} [Fact (1 ≤ r)] (hpr : p ≤ r)
    (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (u : B.besovSpace φ s p q) :
    B.besovMetricPairing φ (s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) r q g v
        (B.besovInclusionOfExponentLE φ q hpr u) =
      B.besovMetricPairing φ s p q g v u := by
  simp [besovMetricPairing_apply]

/-- The pairing of a smooth section with itself vanishes only for the zero section. -/
theorem besovMetricPairing_self_eq_zero_iff {v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯} :
    B.besovMetricPairing φ s p q g v (B.besovOfContMDiffSection φ s p q v) = 0 ↔ v = 0 := by
  borelize M
  rw [besovMetricPairing_besovOfContMDiffSection,
    ← B.sobolevMetricPairing_ofContMDiffSection B g (add_zero (0 : ℝ)).ge,
    sobolevMetricPairing_self_eq_zero_iff]
  exact map_eq_zero_iff _ (B.ofContMDiffSection_injective 0)

/-- **Nondegeneracy.** An element of `B^s_{p,q}` that pairs to zero with every smooth section
vanishes. -/
theorem eq_zero_of_forall_besovMetricPairing_eq_zero {u : B.besovSpace φ s p q}
    (hu : ∀ v, B.besovMetricPairing φ s p q g v u = 0) : u = 0 := by
  refine B.besovToDistribution_injective φ ?_
  rw [map_zero]
  ext ψ
  -- Every dual-density test is `g(v, ·) ρ` for a smooth section `v`.
  obtain ⟨w, rfl⟩ := (BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero).surjective ψ
  obtain ⟨v, rfl⟩ := (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V).surjective w
  exact (B.besovMetricPairing_apply φ g v u).symm.trans (hu v)

end TauCeti.SquareChartPartition
