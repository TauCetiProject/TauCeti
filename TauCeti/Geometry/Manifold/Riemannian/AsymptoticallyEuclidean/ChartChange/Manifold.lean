/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ChartChange
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Exhaustion
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Decay
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Rigidity of coordinate changes between asymptotically Euclidean ends

The transition map between two parametrizations of the same end pulls one metric back to
the other. Comparison with Riemannian distance controls its growth, so the Euclidean rigidity
theorem applies to the transition map (Lee–Parker, *The Yamabe problem*, Theorem 9.5).
-/

public section

noncomputable section

open Asymptotics Bornology Bundle Filter Manifold MeasureTheory Measure Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

variable {n : ℕ}

/-- Coordinate form of rigidity for a pullback between two metrics with first-order decay.
The transition differs from a rigid motion by a symbol of order `1 - t`, with an arbitrarily
small loss when `t = 1`. -/
theorem exists_forall_isSymbolAtInfinity_sub_of_coordinatePullback {t : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hn : 1 < n) (ht : 0 < t)
    (hg₁ : ∀ i j, IsSymbolAtInfinity 1 (-t) fun x ↦ g₁ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂ : ∀ i j, IsSymbolAtInfinity 1 (-t) fun x ↦ g₂ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂s : ∀ᶠ y in cobounded _, ∀ i j, g₂ y i j = g₂ y j i)
    (hψ : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 ψ x)
    (hψx : (fun x ↦ x) =O[cobounded _] ψ)
    (hpull : g₁ =ᶠ[cobounded _] coordinatePullback ψ g₂) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ σ, 1 - t ≤ σ → (t = 1 → 0 < σ) → ∃ c : EuclideanSpace ℝ (Fin n),
        IsSymbolAtInfinity 2 σ fun x ↦ ψ x - A x - c :=
  exists_forall_isSymbolAtInfinity_sub_of_pullback (by rwa [finrank_euclideanSpace_fin]) ht
    (isSymbolAlong_toEuclideanCLM_sub_one hg₁) (isSymbolAlong_toEuclideanCLM_sub_one hg₂)
    (hg₂s.mono fun y hy ↦ IsSelfAdjoint.map Matrix.toEuclideanCLM (by ext i j; exact hy j i))
    hψ hψx (hpull.mono fun x hx u v ↦ Matrix.inner_toEuclideanCLM_eq_of_pullback _
      (fun i j ↦ (congrFun (congrFun hx i) j).trans (coordinatePullback_apply _ _ x i j)) u v)

namespace IsAsymptoticallyEuclideanEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

omit [FiniteDimensional ℝ E] [IsRiemannianManifold I M] in
/-- Near infinity, the transition map `ψ = φ₂⁻¹ ∘ φ₁` lands in `(closedBall 0 R₂)ᶜ` and satisfies
`φ₂ (ψ x) = φ₁ x`. -/
private lemma eventually_transition_mem {t R₂ : ℝ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∀ᶠ x in cobounded _,
      (h₂.toPartialDiffeomorph.symm ∘ φ₁) x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ ∧
      φ₂ ((h₂.toPartialDiffeomorph.symm ∘ φ₁) x) = φ₁ x :=
  hsub.mono fun x hx ↦ by
    have hmem' : φ₁ x ∈ h₂.toPartialDiffeomorph.target := by simpa using hx
    exact ⟨by simpa using h₂.toPartialDiffeomorph.map_target hmem',
      by simpa using h₂.toPartialDiffeomorph.right_inv hmem'⟩

omit [FiniteDimensional ℝ E] in
/-- The transition map `ψ = φ₂⁻¹ ∘ φ₁` between two asymptotically Euclidean ends of order `t > 0`
with `φ₁ x ∈ φ₂ '' (closedBall 0 R₂)ᶜ` near infinity is `C²` near infinity and satisfies
`‖x‖ = O(‖ψ x‖)`. -/
theorem transition_contDiffAt_and_isBigO {t R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₁ : IsAsymptoticallyEuclideanEnd I t R₁ φ₁) (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (ht : 0 < t)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    (∀ᶠ x in cobounded _, ContDiffAt ℝ 2 (h₂.toPartialDiffeomorph.symm ∘ φ₁) x) ∧
      ((fun x ↦ x) =O[cobounded _] (h₂.toPartialDiffeomorph.symm ∘ φ₁)) := by
  let ψ := h₂.toPartialDiffeomorph.symm ∘ φ₁
  have hmem : ∀ᶠ x in cobounded _, ψ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ ∧
      φ₂ (ψ x) = φ₁ x := eventually_transition_mem h₂ hsub
  have hψlim : Tendsto ψ (cobounded _) (cobounded _) := by
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop.2 fun b ↦ ?_)
    have hb := h₂.isBounded_image_inter_closedBall b
    filter_upwards [hmem, (h₁.tendsto_cobounded ht) (isBounded_def.1 hb)] with x ⟨hxR, hxφ⟩ hnot
    by_contra hlt; push Not at hlt
    exact hnot ⟨ψ x, ⟨hxR, mem_closedBall_zero_iff.2 hlt.le⟩, hxφ⟩
  have hψx : (fun x ↦ x) =O[cobounded _] ψ := by
    obtain ⟨p, -⟩ := h₁.nonempty_image
    have h1 : (fun x ↦ dist p (φ₁ x)) ~[cobounded _] fun x ↦ ‖x‖ :=
      h₁.isLittleO_dist_sub_norm ht p
    have h2 : (fun x ↦ dist p (φ₂ (ψ x))) ~[cobounded _] fun x ↦ ‖ψ x‖ :=
      IsEquivalent.comp_tendsto (h₂.isLittleO_dist_sub_norm ht p) hψlim
    have h2' : (fun x ↦ dist p (φ₁ x)) ~[cobounded _] fun x ↦ ‖ψ x‖ :=
      h2.congr_left (hmem.mono fun x hx ↦ by simp [hx.2])
    exact (h1.symm.trans h2').isBigO.of_norm_left.of_norm_right
  have hψsmooth : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 ψ x := by
    filter_upwards [hsub, eventually_cobounded_le_norm (R₁ + 1)] with x hx hxR
    have hxR₁ : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith
    have hφ₁ := h₁.contMDiffOn.contMDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hxR₁)
    have hφ₂inv : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ h₂.toPartialDiffeomorph.symm
        (φ₁ x) :=
      h₂.toPartialDiffeomorph.symm.contMDiffOn.contMDiffAt
        (by rwa [PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
              h₂.toPartialDiffeomorph_target, h₂.isOpen_image.mem_nhds_iff])
    exact (contMDiffAt_iff_contDiffAt.1 (hφ₂inv.comp x hφ₁)).of_le (by simp)
  exact ⟨hψsmooth, hψx⟩

omit [FiniteDimensional ℝ E] [IsRiemannianManifold I M] in
/-- The transition map `ψ = φ₂⁻¹ ∘ φ₁` pulls back the metric coefficients of `φ₂` to those of
`φ₁` near infinity. -/
theorem transition_pullbackMetricCoeff {t R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ)
    (hψsmooth : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 (h₂.toPartialDiffeomorph.symm ∘ φ₁) x) :
    pullbackMetricCoeff I φ₁ =ᶠ[cobounded _]
      coordinatePullback (h₂.toPartialDiffeomorph.symm ∘ φ₁) (pullbackMetricCoeff I φ₂) := by
  set ψ := h₂.toPartialDiffeomorph.symm ∘ φ₁
  have hmem : ∀ᶠ x in cobounded _, ψ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ ∧
      φ₂ (ψ x) = φ₁ x := eventually_transition_mem h₂ hsub
  filter_upwards [Metric.eventually_cobounded_eventually_nhds.2 hmem, hψsmooth] with x hnhds hψ2
  have hcomp : φ₂ ∘ ψ =ᶠ[𝓝 x] φ₁ := hnhds.mono fun y hy ↦ hy.2
  have hxR₂ : ψ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ := hnhds.self_of_nhds.1
  rw [← pullbackMetricCoeff_congr_of_eventuallyEq hcomp]
  exact pullbackMetricCoeff_comp_of_differentiableAt (h₂.mdifferentiableAt hxR₂)
    (hψ2.differentiableAt two_ne_zero)

omit [FiniteDimensional ℝ E] in
/-- **Coordinate rigidity between two parametrizations of an end** (Lee–Parker, Theorem 9.5).
Let `φ₁` and `φ₂` be two asymptotically Euclidean ends of order `t > 0` in dimension `n ≥ 2` such
that `φ₁ x` eventually lies in the image of `φ₂`. Then there is a linear isometry `A` such that
for every `σ ≥ 1 - t` (with `σ > 0` when `t = 1`), the transition map `φ₂⁻¹ ∘ φ₁` differs from a
Euclidean rigid motion `x ↦ A x + c` by a symbol of order `σ` and regularity `2` at infinity. -/
theorem exists_forall_isSymbolAtInfinity_sub_symm_comp {t R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M} (hn : 1 < n) (ht : 0 < t)
    (h₁ : IsAsymptoticallyEuclideanEnd I t R₁ φ₁) (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ σ, 1 - t ≤ σ → (t = 1 → 0 < σ) → ∃ c : EuclideanSpace ℝ (Fin n),
        IsSymbolAtInfinity 2 σ fun x ↦ h₂.toPartialDiffeomorph.symm (φ₁ x) - A x - c := by
  obtain ⟨hψ, hψx⟩ := transition_contDiffAt_and_isBigO h₁ h₂ ht hsub
  have hpull := transition_pullbackMetricCoeff h₂ hsub hψ
  exact exists_forall_isSymbolAtInfinity_sub_of_coordinatePullback hn ht
    (fun i j ↦ (h₁.isSymbolAtInfinity_pullbackMetricCoeff_sub_one i j).of_le one_le_two)
    (fun i j ↦ (h₂.isSymbolAtInfinity_pullbackMetricCoeff_sub_one i j).of_le one_le_two)
    (.of_forall fun y i j ↦ by simp [pullbackMetricCoeff_apply, real_inner_comm]) hψ hψx hpull

end IsAsymptoticallyEuclideanEnd

end TauCeti
