/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.SobolevPairing
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.ContMDiffSection

/-!
# The `L²` pairing of `H^{s,p}` with smooth sections

Let `V` be a smooth real vector bundle of finite rank over a compact Riemannian manifold `M`, with
a smooth fibre metric `g`. For a smooth section `v` of `V`, the functional `u ↦ ∫ g(v, u) dV` on
smooth sections extends to every distributional section `u`: it is the value of `u` at the
dual-density test `g(v, ·) ρ`, for the Riemannian density `ρ` (`TauCeti.BundleTest.dualDensityCLE`).
On the Bessel-potential space `H^{s,p}(V)` of a square chart partition this is a continuous linear
functional, for every real order `s` and every exponent `p`
(`TauCeti.SquareChartPartition.besselPotentialMetricPairing`). An element of `H^{s,p}(V)` that pairs
to zero with every smooth section vanishes.

For `p = 2` it is the pairing `TauCeti.SquareChartPartition.sobolevMetricPairing` of two Sobolev
sections, one of them smooth
(`TauCeti.SquareChartPartition.besselPotentialMetricPairing_eq_sobolevMetricPairing`).

## Main definitions

* `TauCeti.SquareChartPartition.besselPotentialMetricPairing`: the pairing `(v, u) ↦ ∫ g(v, u) dV`
  of smooth sections with `H^{s,p}(V)`, linear in `v` with values in the continuous functionals.

## Main results

* `TauCeti.SquareChartPartition.besselPotentialMetricPairing_def`: it is the pairing
  `TauCeti.SquareChartPartition.besselPotentialPairing` with the dual-density section `g(v, ·) ρ`.
* `TauCeti.SquareChartPartition.besselPotentialMetricPairing_besselPotentialOfContMDiffSection`: on
  smooth sections it is the integral `∫ g(v, u) dV`.
* `besselPotentialMetricPairing_besselPotentialInclusion`,
  `besselPotentialMetricPairing_besselPotentialExponentInclusion` in the namespace
  `TauCeti.SquareChartPartition`: compatibility with lowering the order and the exponent.
* `TauCeti.SquareChartPartition.besselPotentialMetricPairing_eq_sobolevMetricPairing`: the case
  `p = 2`.
* `TauCeti.SquareChartPartition.besselPotentialMetricPairing_self_eq_zero_iff`: positive
  definiteness on smooth sections.
* `TauCeti.SquareChartPartition.eq_zero_of_forall_besselPotentialMetricPairing_eq_zero`:
  nondegeneracy.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds and the `L²` pairing).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ENNReal Manifold ContDiff

universe u

namespace TauCeti.SquareChartPartition

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {r s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable (s p) in
/-- **The `L²` pairing of `H^{s,p}` with smooth sections.** For a smooth fibre metric `g` on `V`
over a compact Riemannian manifold, the continuous linear functional on `H^{s,p}(V)` given by a
smooth section `v`, which extends `u ↦ ∫ g(v, u) dV` from smooth sections `u`
(`TauCeti.SquareChartPartition.besselPotentialMetricPairing_besselPotentialOfContMDiffSection`). It
is the pairing `TauCeti.SquareChartPartition.besselPotentialPairing` with the dual-density section
`g(v, ·) ρ`, for the Riemannian density `ρ`. -/
def besselPotentialMetricPairing :
    Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] B.besselPotentialSpace s p →L[ℝ] ℝ where
  toFun v :=
    B.besselPotentialPairing s p (dualDensitySectionEquiv g riemannianDensitySection_ne_zero v)
  map_add' v v' := by ext; simp
  map_smul' c v := by ext; simp

/-- The pairing with `v` is the pairing `TauCeti.SquareChartPartition.besselPotentialPairing` with
the dual-density section `g(v, ·) ρ`. -/
theorem besselPotentialMetricPairing_def (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.besselPotentialMetricPairing s p g v =
      B.besselPotentialPairing s p (dualDensitySectionEquiv g riemannianDensitySection_ne_zero v) :=
  (rfl)

/-- The pairing with `v` is the value at the dual-density test `g(v, ·) ρ`. -/
theorem besselPotentialMetricPairing_apply (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯)
    (u : B.besselPotentialSpace s p) :
    B.besselPotentialMetricPairing s p g v u = B.besselPotentialToDistribution s p u
      (BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero
        (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V v)) := by
  rw [besselPotentialMetricPairing_def, besselPotentialPairing_apply]
  congr 1
  ext x w
  simp [BundleTest.dualDensityCLE_apply_apply]

/-- On smooth sections the pairing is the `L²` inner product `∫ g(v, u) dV`. -/
@[simp]
theorem besselPotentialMetricPairing_besselPotentialOfContMDiffSection [MeasurableSpace M]
    [BorelSpace M] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (v u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.besselPotentialMetricPairing s p g v (B.besselPotentialOfContMDiffSection s hp hp_top u) =
      ∫ x, g.inner x (v x) (u x) ∂riemannianVolume 𝓘(ℝ, E) M := by
  rw [besselPotentialMetricPairing_apply,
    besselPotentialToDistribution_besselPotentialOfContMDiffSection,
    BundleDistribution.ofSection_apply (u.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E)),
    ← g.integralDensity_inner_smul_riemannianDensitySection (.inl v.isClosed_tsupport.isCompact)]
  simp only [BundleTest.dualDensityCLE_apply_apply, BundleTest.ofCompactSpace_apply]

/-- Lowering the order does not change the pairing. -/
@[simp]
theorem besselPotentialMetricPairing_besselPotentialInclusion (h : r ≤ s)
    (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (u : B.besselPotentialSpace s p) :
    B.besselPotentialMetricPairing r p g v (B.besselPotentialInclusion h u) =
      B.besselPotentialMetricPairing s p g v u := by
  simp [besselPotentialMetricPairing_apply]

/-- Lowering the exponent does not change the pairing. -/
@[simp]
theorem besselPotentialMetricPairing_besselPotentialExponentInclusion {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯)
    (u : B.besselPotentialSpace s p) :
    B.besselPotentialMetricPairing s q g v (B.besselPotentialExponentInclusion s hq hp_top hqp u) =
      B.besselPotentialMetricPairing s p g v u := by
  simp [besselPotentialMetricPairing_apply]

/-- **The pairing for `p = 2`** is the `L²` pairing
`TauCeti.SquareChartPartition.sobolevMetricPairing` of the Sobolev spaces `H^t(V)` and `H^s(V)`, for
`0 ≤ t + s`, with the smooth section `v` in `H^t` for any square chart partition `C`. -/
theorem besselPotentialMetricPairing_eq_sobolevMetricPairing [MeasurableSpace M] [BorelSpace M]
    {κ' : Type*} [Fintype κ'] (C : SquareChartPartition κ' 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)) {t : ℝ} (h : 0 ≤ t + s)
    (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (u : B.besselPotentialSpace s 2) :
    B.besselPotentialMetricPairing s 2 g v u =
      C.sobolevMetricPairing B g h (C.ofContMDiffSection t v)
        (B.besselPotentialSpaceTwoEquivSobolevSpace s u) := by
  refine (B.denseRange_besselPotentialOfContMDiffSection s ENNReal.one_lt_two
    ENNReal.ofNat_ne_top).induction_on
    (p := fun u ↦ B.besselPotentialMetricPairing s 2 g v u =
      C.sobolevMetricPairing B g h (C.ofContMDiffSection t v)
        (B.besselPotentialSpaceTwoEquivSobolevSpace s u)) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun w ↦ ?_
  simp

/-- The pairing of a smooth section with itself vanishes only for the zero section. -/
theorem besselPotentialMetricPairing_self_eq_zero_iff (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯} :
    B.besselPotentialMetricPairing s p g v (B.besselPotentialOfContMDiffSection s hp hp_top v) = 0 ↔
      v = 0 := by
  borelize M
  rw [besselPotentialMetricPairing_besselPotentialOfContMDiffSection,
    ← B.sobolevMetricPairing_ofContMDiffSection B g (add_zero (0 : ℝ)).ge,
    sobolevMetricPairing_self_eq_zero_iff]
  exact map_eq_zero_iff _ (B.ofContMDiffSection_injective 0)

/-- **Nondegeneracy.** An element of `H^{s,p}` that pairs to zero with every smooth section
vanishes. -/
theorem eq_zero_of_forall_besselPotentialMetricPairing_eq_zero {u : B.besselPotentialSpace s p}
    (hu : ∀ v, B.besselPotentialMetricPairing s p g v u = 0) : u = 0 := by
  refine B.besselPotentialToDistribution_injective ?_
  rw [map_zero]
  ext φ
  -- Every dual-density test is `g(v, ·) ρ` for a smooth section `v`.
  obtain ⟨w, rfl⟩ := (BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero).surjective φ
  obtain ⟨v, rfl⟩ := (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V).surjective w
  exact (B.besselPotentialMetricPairing_apply g v u).symm.trans (hu v)

end TauCeti.SquareChartPartition
