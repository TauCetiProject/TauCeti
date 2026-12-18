/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ChartChange.Manifold
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Mass
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Perturbation
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Rotation
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Decay
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Coordinate invariance of the ADM mass

This file proves that the ADM mass of an asymptotically Euclidean end of order `t > (n - 2) / 2`
with integrable scalar curvature is independent of the choice of asymptotically Euclidean
coordinates (Bartnik's theorem; Lee–Parker, Theorem 9.6).

Given two coordinate representations `g₁` and `g₂` of the same metric near infinity related by a
`C²` coordinate change `ψ` with `‖x‖ = O(‖ψ x‖)` and `g₁ - δ, g₂ - δ = O₂(|x| ^ (-t))`, the
rigidity theorem `TauCeti.exists_isSymbolAtInfinity_sub_of_pullback` decomposes `ψ` as a Euclidean
rigid motion plus a lower-order error: `ψ(x) = A x + c + e(x)` with `A` a linear isometry, `c` a
translation, and `e = O₂(|x| ^ (1 - t + ε))` for every `ε > 0`. Writing `ψ = T_c ∘ A ∘ ψ₀` with
`ψ₀(x) = x + A⁻¹ e(x)`, invariance of the ADM mass reduces to three steps:

1. **Orthogonal invariance** (`LinearIsometryEquiv.normalizedCoordinateFlux_pullback`):
   pulling back the metric coefficients by a linear isometry `A` rotates `coordinateFluxIntegrand`
   by `A` and leaves `normalizedCoordinateFlux` unchanged at every radius on whose sphere the
   coefficients are differentiable.
2. **Translation invariance** (`TauCeti.tendsto_normalizedCoordinateFlux_comp_add_iff`):
   when the linearized scalar curvature is integrable at infinity, the non-concentric divergence
   identity
   `TauCeti.normalizedCoordinateFlux_sub_comp_add_eq_setIntegral_linearizedScalarCurvature`
   bounds the absolute difference between the translated flux at radius `r` and the original flux
   at radius `r + ‖c‖` by the normalized tail integral of the absolute linearized scalar curvature
   outside radius `r - ‖c‖`, which vanishes as `r → ∞`.
3. **Asymptotic perturbations of the identity**
   (`TauCeti.tendsto_normalizedCoordinateFlux_pullback_id_add_sub` from `Perturbation.lean`).

Passing to a smooth Riemannian manifold `M` with its Riemannian distance (`IsRiemannianManifold`),
if two asymptotically Euclidean ends `φ₁` and `φ₂` satisfy `φ₁ x ∈ φ₂ '' (closedBall 0 R₂)ᶜ`
for large `‖x‖`, then the transition map `ψ = φ₂⁻¹ ∘ φ₁` satisfies `‖ψ x‖ ~ ‖x‖` by
`TauCeti.IsAsymptoticallyEuclideanEnd.isLittleO_dist_sub_norm`, yielding both the manifold form of
Lee–Parker Theorem 9.5
(`TauCeti.IsAsymptoticallyEuclideanEnd.exists_forall_isSymbolAtInfinity_sub_symm_comp`) and
coordinate invariance of the ADM mass
(`IsAsymptoticallyEuclideanEnd.tendsto_normalizedCoordinateFlux_iff_of_eventually_mem_image`).

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §3–§4 (Theorem 4.2, coordinate invariance of the mass).
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §9
  (Theorems 9.5 and 9.6).
-/

public section

noncomputable section

open Asymptotics Bornology Bundle Filter Manifold MeasureTheory Measure Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

variable {n : ℕ}

/-! ### Coordinate invariance of the ADM mass -/

/-- **Coordinate invariance of the ADM mass (forward direction).** Let `g₁` and `g₂` be metric
coefficients with `g₁ - δ = O₁(‖x‖ ^ (-t))`, `g₂ - δ = O₂(‖x‖ ^ (-t))`, `2 t + 2 > n`,
`g₂` symmetric near infinity, and `linearizedScalarCurvature g₂` integrable at infinity. Let `ψ`
be a `C²` map near infinity with `‖x‖ = O(‖ψ x‖)` pulling `g₂` back to `g₁`. If the normalized
ADM flux of `g₂` converges to `m`, then so does that of `g₁`. -/
theorem tendsto_normalizedCoordinateFlux_of_pullback {t m : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (htn : (n : ℝ) < 2 * t + 2)
    (hg₁ : ∀ i j, IsSymbolAtInfinity 1 (-t) fun x ↦ g₁ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂ : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g₂ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂s : ∀ᶠ y in cobounded _, ∀ i j, g₂ y i j = g₂ y j i)
    (hψ : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 ψ x)
    (hψx : (fun x ↦ x) =O[cobounded _] ψ)
    (hpull : g₁ =ᶠ[cobounded _] coordinatePullback ψ g₂)
    (hL₂ : IntegrableAtFilter (linearizedScalarCurvature g₂) (cobounded _))
    (hm : Tendsto (normalizedCoordinateFlux g₂) atTop (𝓝 m)) :
    Tendsto (normalizedCoordinateFlux g₁) atTop (𝓝 m) := by
  by_cases hn : n < 2
  · exact hm.congr fun r ↦ by simp [normalizedCoordinateFlux_eq_zero_of_lt_two _ hn]
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
  have ht : 0 < t := by linarith
  obtain ⟨A, hA⟩ := exists_isSymbolAtInfinity_sub_of_pullback
    (by rw [finrank_euclideanSpace_fin]; omega) ht (isSymbolAlong_toEuclideanCLM_sub_one hg₁)
    ((isSymbolAlong_toEuclideanCLM_sub_one hg₂).of_le one_le_two)
    (hg₂s.mono fun y hy ↦ IsSelfAdjoint.map Matrix.toEuclideanCLM (by ext i j; exact hy j i))
    hψ hψx (hpull.mono fun x hx u v ↦ Matrix.inner_toEuclideanCLM_eq_of_pullback _
      (fun i j ↦ (congrFun (congrFun hx i) j).trans (coordinatePullback_apply _ _ x i j)) u v)
  obtain ⟨c, hc⟩ := hA (min (t / 2) ((2 * t + 2 - n) / 3)) (lt_min (by linarith) (by linarith))
  have hgc_sym (i j : Fin n) := (hg₂ i j).comp_add_right c
  have hgA_sym (i j : Fin n) : IsSymbolAtInfinity 2 (-t) fun x ↦
      coordinatePullback A (fun y ↦ g₂ (y + c)) x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    simpa only [LinearIsometryEquiv.coordinatePullback_apply] using
      A.isSymbolAtInfinity_sum_mul_apply_single_sub_one hgc_sym i j
  have hmc : Tendsto (normalizedCoordinateFlux fun y ↦ g₂ (y + c)) atTop (𝓝 m) :=
    (tendsto_normalizedCoordinateFlux_comp_add_iff
      (eventually_contDiffAt_of_isSymbolAtInfinity hg₂)
      hL₂).2 hm
  have hmA : Tendsto (normalizedCoordinateFlux (coordinatePullback A fun y ↦ g₂ (y + c)))
      atTop (𝓝 m) := by
    have hreg := A.isometry.antilipschitzWith.tendsto_cobounded.eventually
      (eventually_contDiffAt_of_isSymbolAtInfinity hgc_sym)
    refine hmc.congr' ((eventually_forall_mem_sphere_of_eventually_cobounded 0 hreg).mono
      fun r hr ↦ (A.normalizedCoordinateFlux_pullback fun x hx k l ↦
        (hr x hx k l).differentiableAt two_ne_zero).symm)
  have hpert := tendsto_normalizedCoordinateFlux_pullback_id_add_sub ht.le
    (by linarith [min_le_right (t / 2) ((2 * t + 2 - n) / 3)])
    (by linarith [min_le_right (t / 2) ((2 * t + 2 - n) / 3)]) hgA_sym
    (hc.continuousLinearMap_comp A.symm.toContinuousLinearMap)
  obtain ⟨R₂, -, hR₂⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1
      ((hpull.and hψ).mono fun x ⟨hpx, hψx'⟩ ↦
        hpx.trans (A.pullback_eq_pullback_id_add_of_rigid c (hψx'.differentiableAt two_ne_zero)))
  exact ((zero_add m ▸ (hpert.add hmA)).congr fun r ↦ sub_add_cancel _ _).congr'
    (normalizedCoordinateFlux_eventuallyEq_of_eqOn fun x hx ↦ hR₂ (by simpa using hx)).symm

/-- **Coordinate invariance of the ADM mass.** Under the hypotheses of
`TauCeti.tendsto_normalizedCoordinateFlux_of_pullback`, the pulled-back metric coefficients `g₁`
and `g₂` have the same ADM mass. -/
theorem tendsto_normalizedCoordinateFlux_iff_of_pullback {t m : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (htn : (n : ℝ) < 2 * t + 2)
    (hg₁ : ∀ i j, IsSymbolAtInfinity 1 (-t) fun x ↦ g₁ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂ : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g₂ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂s : ∀ᶠ y in cobounded _, ∀ i j, g₂ y i j = g₂ y j i)
    (hψ : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 ψ x)
    (hψx : (fun x ↦ x) =O[cobounded _] ψ)
    (hpull : g₁ =ᶠ[cobounded _] coordinatePullback ψ g₂)
    (hL₂ : IntegrableAtFilter (linearizedScalarCurvature g₂) (cobounded _)) :
    Tendsto (normalizedCoordinateFlux g₁) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux g₂) atTop (𝓝 m) := by
  obtain ⟨m₀, hm₀⟩ :=
    exists_tendsto_normalizedCoordinateFlux_of_integrableAtFilter_linearizedScalarCurvature
      (eventually_contDiffAt_of_isSymbolAtInfinity hg₂)
      hL₂
  have hm₁ := tendsto_normalizedCoordinateFlux_of_pullback htn hg₁ hg₂ hg₂s hψ hψx hpull hL₂ hm₀
  exact ⟨fun h ↦ tendsto_nhds_unique h hm₁ ▸ hm₀, fun h ↦ tendsto_nhds_unique h hm₀ ▸ hm₁⟩

/-! ### Chart independence on an asymptotically Euclidean end -/

namespace IsAsymptoticallyEuclideanEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **Chart independence of the ADM mass** (Bartnik; Lee–Parker, Theorem 9.6). Let `φ₁` and `φ₂`
be asymptotically Euclidean ends of orders `t₁, t₂ > (n - 2) / 2` on a smooth
Riemannian manifold `M`, such that `φ₁ x` eventually lies in the image of `φ₂` and the scalar
curvature of `M` is integrable on the image of `φ₂`. Then `φ₁` and `φ₂` have the same ADM mass. -/
theorem tendsto_normalizedCoordinateFlux_iff_of_eventually_mem_image [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {t₁ t₂ R₁ R₂ m : ℝ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₁ : IsAsymptoticallyEuclideanEnd I t₁ R₁ φ₁) (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (ht₁n : (n : ℝ) < 2 * t₁ + 2)
    (ht₂n : (n : ℝ) < 2 * t₂ + 2)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ)
    (hint : IntegrableOn (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
      (φ₂ '' (closedBall 0 R₂)ᶜ) (riemannianVolume I M)) :
    Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ₁)) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ₂)) atTop (𝓝 m) := by
  set t : ℝ := min t₁ t₂
  have htn : (n : ℝ) < 2 * t + 2 := by
    rcases le_total t₁ t₂ with h | h
    · simpa [t, min_eq_left h] using ht₁n
    · simpa [t, min_eq_right h] using ht₂n
  by_cases hn : n < 2
  · rw [funext (normalizedCoordinateFlux_eq_zero_of_lt_two (pullbackMetricCoeff I φ₁) hn),
      funext (normalizedCoordinateFlux_eq_zero_of_lt_two (pullbackMetricCoeff I φ₂) hn)]
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
  have ht : 0 < t := by linarith
  have h₁' := h₁.mono_order (min_le_left t₁ t₂)
  have h₂' := h₂.mono_order (min_le_right t₁ t₂)
  obtain ⟨hψ, hψx⟩ := transition_contDiffAt_and_isBigO h₁' h₂' ht hsub
  have hpull := transition_pullbackMetricCoeff h₂' hsub hψ
  have hL₂ := integrableAtFilter_linearizedScalarCurvature ht htn
    h₂'.isSymbolAtInfinity_pullbackMetricCoeff_sub_one
    (h₂'.integrableAtFilter_coordinateScalarCurvature ht hint)
  exact tendsto_normalizedCoordinateFlux_iff_of_pullback htn
    (fun i j ↦ (h₁'.isSymbolAtInfinity_pullbackMetricCoeff_sub_one i j).of_le one_le_two)
    h₂'.isSymbolAtInfinity_pullbackMetricCoeff_sub_one
    (Eventually.of_forall fun y i j ↦ by
      rw [pullbackMetricCoeff_apply, pullbackMetricCoeff_apply, real_inner_comm])
    hψ hψx hpull hL₂

end IsAsymptoticallyEuclideanEnd

end TauCeti
