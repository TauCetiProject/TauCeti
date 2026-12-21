/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ChartChange
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Exhaustion
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Decay
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Rigidity of coordinate changes between asymptotically Euclidean ends

Let `φ₁` and `φ₂` be two asymptotically Euclidean parametrizations of the same end of a Riemannian
manifold `M`, of order `t > 0` in dimension `n ≥ 2`, so that `φ₁ x` eventually lies in the image
of `φ₂` as `‖x‖ → ∞`. The transition map `ψ = φ₂⁻¹ ∘ φ₁` is smooth near infinity
(`TauCeti.IsAsymptoticallyEuclideanEnd.eventually_contDiffAt_symm_comp`), pulls back the metric
coefficients of `φ₂` to those of `φ₁`
(`IsAsymptoticallyEuclideanEnd.pullbackMetricCoeff_eventuallyEq_coordinatePullback_symm_comp`),
and satisfies the asymptotic norm equivalence `‖ψ x‖ ~ ‖x‖`
(`TauCeti.IsAsymptoticallyEuclideanEnd.isEquivalent_norm_symm_comp`), giving `‖x‖ = O(‖ψ x‖)`.

Applying the coordinate-matrix rigidity theorem
(`TauCeti.exists_forall_isSymbolAtInfinity_sub_of_coordinatePullback`) shows that `ψ` differs
near infinity from a Euclidean rigid motion `x ↦ A x + c` by a symbol of order `σ ≥ 1 - t` (with
`σ > 0` when `t = 1`) and regularity `2`
(`TauCeti.IsAsymptoticallyEuclideanEnd.exists_forall_isSymbolAtInfinity_sub_symm_comp`), and in
particular by a symbol of order `1 - t + ε` for every `ε > 0`
(`TauCeti.IsAsymptoticallyEuclideanEnd.exists_isSymbolAtInfinity_sub_symm_comp`).

## Main results

* `TauCeti.IsAsymptoticallyEuclideanEnd.eventually_contDiffAt_symm_comp`: the transition map
  `φ₂⁻¹ ∘ φ₁` is smooth near infinity.
* `IsAsymptoticallyEuclideanEnd.pullbackMetricCoeff_eventuallyEq_coordinatePullback_symm_comp`:
  the transition map pulls back the metric coefficients of `φ₂` to those of `φ₁` near infinity.
* `TauCeti.IsAsymptoticallyEuclideanEnd.tendsto_cobounded_symm_comp` and
  `TauCeti.IsAsymptoticallyEuclideanEnd.isEquivalent_norm_symm_comp`: the transition map tends to
  infinity and satisfies `‖φ₂⁻¹ (φ₁ x)‖ ~ ‖x‖`.
* `TauCeti.IsAsymptoticallyEuclideanEnd.exists_forall_isSymbolAtInfinity_sub_symm_comp` and
  `TauCeti.IsAsymptoticallyEuclideanEnd.exists_isSymbolAtInfinity_sub_symm_comp`: two
  parametrizations of the same end differ near infinity by a Euclidean rigid motion plus an
  `O₂(‖x‖ ^ σ)` error (sharp for `t ≠ 1`, and `O₂(‖x‖ ^ (1 - t + ε))` for every `ε > 0`).

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §3 (rigidity of asymptotic coordinates).
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), Theorem 9.5.

The proof plan is adapted from https://github.com/TauCetiProject/TauCeti/pull/59837.
-/

public section

noncomputable section

open Asymptotics Bornology Bundle Filter Manifold Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

namespace IsAsymptoticallyEuclideanEnd

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Topological

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Near infinity, the transition map `ψ = φ₂⁻¹ ∘ φ₁` lands in `(closedBall 0 R₂)ᶜ` and satisfies
`φ₂ (ψ x) = φ₁ x`. -/
private theorem eventually_transition_mem {t₂ R₂ : ℝ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∀ᶠ x in cobounded _,
      (h₂.toPartialDiffeomorph.symm ∘ φ₁) x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ ∧
      φ₂ ((h₂.toPartialDiffeomorph.symm ∘ φ₁) x) = φ₁ x :=
  hsub.mono fun x hx ↦ by
    have hmem : φ₁ x ∈ h₂.toPartialDiffeomorph.target := by simpa using hx
    exact ⟨by simpa using h₂.toPartialDiffeomorph.map_target hmem,
      by simpa using h₂.toPartialDiffeomorph.right_inv hmem⟩

/-- The transition map `φ₂⁻¹ ∘ φ₁` between two asymptotically Euclidean ends, with `φ₁ x`
eventually landing in the image of `φ₂`, is smooth near infinity. -/
theorem eventually_contDiffAt_symm_comp {t₁ t₂ R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₁ : IsAsymptoticallyEuclideanEnd I t₁ R₁ φ₁)
    (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∀ᶠ x in cobounded _, ContDiffAt ℝ ∞ (h₂.toPartialDiffeomorph.symm ∘ φ₁) x := by
  filter_upwards [hsub, eventually_cobounded_le_norm (R₁ + 1)] with x hx hxR
  have hxR₁ : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    linarith
  have hφ₁ := h₁.contMDiffOn.contMDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hxR₁)
  exact contMDiffAt_iff_contDiffAt.1 ((h₂.contMDiffAt_toPartialDiffeomorph_symm hx).comp x hφ₁)

/-- The transition map `φ₂⁻¹ ∘ φ₁` pulls back the metric coefficients of `φ₂` to those of `φ₁`
near infinity. Holds without any differentiability assumption on `φ₁`. -/
theorem pullbackMetricCoeff_eventuallyEq_coordinatePullback_symm_comp {t₂ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M} (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    pullbackMetricCoeff I φ₁ =ᶠ[cobounded _]
      coordinatePullback (h₂.toPartialDiffeomorph.symm ∘ φ₁) (pullbackMetricCoeff I φ₂) := by
  set ψ := h₂.toPartialDiffeomorph.symm ∘ φ₁
  filter_upwards [Metric.eventually_cobounded_eventually_nhds.2 (eventually_transition_mem h₂ hsub),
    hsub] with x hnhds hx
  by_cases hψd : DifferentiableAt ℝ ψ x
  · have hcomp : φ₂ ∘ ψ =ᶠ[𝓝 x] φ₁ := hnhds.mono fun _ hy ↦ hy.2
    rw [← pullbackMetricCoeff_congr_of_eventuallyEq hcomp]
    exact pullbackMetricCoeff_comp_of_differentiableAt (h₂.mdifferentiableAt hnhds.self_of_nhds.1)
      hψd
  · -- Where `ψ` fails to be differentiable, `φ₁` fails to be manifold-differentiable as well,
    -- so both sides vanish.
    have hφ₁nd : ¬ MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ₁ x := fun hφ₁d ↦
      hψd (mdifferentiableAt_iff_differentiableAt.1
        (((h₂.contMDiffAt_toPartialDiffeomorph_symm hx).mdifferentiableAt (by simp)).comp x hφ₁d))
    ext i j
    -- `TangentSpace` is not reducible to `EuclideanSpace` for `simp`, so evaluate `mfderiv φ₁ x`
    -- on a tangent vector first.
    have h0 (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ₁ x v = 0 := by
      simp [mfderiv_zero_of_not_mdifferentiableAt hφ₁nd]
    rw [pullbackMetricCoeff_apply, coordinatePullback_apply ψ (pullbackMetricCoeff I φ₂) x i j,
      h0 (EuclideanSpace.basisFun (Fin n) ℝ i), fderiv_zero_of_not_differentiableAt hψd]
    simp

end Topological

section Metric

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- The transition map `φ₂⁻¹ ∘ φ₁` tends to infinity along the cobounded filter when `φ₁` has
positive order and eventually lands in the image of `φ₂`. -/
theorem tendsto_cobounded_symm_comp {t₁ t₂ R₁ R₂ : ℝ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₁ : IsAsymptoticallyEuclideanEnd I t₁ R₁ φ₁)
    (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂) (ht₁ : 0 < t₁)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    Tendsto (h₂.toPartialDiffeomorph.symm ∘ φ₁) (cobounded _) (cobounded _) := by
  refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop.2 fun b ↦ ?_)
  have hb := h₂.isBounded_image_inter_closedBall b
  filter_upwards [eventually_transition_mem h₂ hsub,
    (h₁.tendsto_cobounded ht₁) (isBounded_def.1 hb)] with x ⟨hxR, hxφ⟩ hnot
  by_contra hlt
  push Not at hlt
  exact hnot ⟨(h₂.toPartialDiffeomorph.symm ∘ φ₁) x, ⟨hxR, mem_closedBall_zero_iff.2 hlt.le⟩, hxφ⟩

/-- For two asymptotically Euclidean ends of positive order with `φ₁` eventually in the image of
`φ₂`, the transition map satisfies `‖φ₂⁻¹ (φ₁ x)‖ ~ ‖x‖` at infinity. -/
theorem isEquivalent_norm_symm_comp {t₁ t₂ R₁ R₂ : ℝ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₁ : IsAsymptoticallyEuclideanEnd I t₁ R₁ φ₁)
    (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    (fun x ↦ ‖(h₂.toPartialDiffeomorph.symm ∘ φ₁) x‖) ~[cobounded _] fun x ↦ ‖x‖ := by
  -- Compare both ends with the Riemannian distance from a fixed point `p`.
  obtain ⟨p, -⟩ := h₁.nonempty_image
  have h1 : (fun x ↦ dist p (φ₁ x)) ~[cobounded _] fun x ↦ ‖x‖ :=
    h₁.isLittleO_dist_sub_norm ht₁ p
  have h2 : (fun x ↦ dist p (φ₂ ((h₂.toPartialDiffeomorph.symm ∘ φ₁) x))) ~[cobounded _]
      fun x ↦ ‖(h₂.toPartialDiffeomorph.symm ∘ φ₁) x‖ :=
    (h₂.isLittleO_dist_sub_norm ht₂ p).comp_tendsto (h₁.tendsto_cobounded_symm_comp h₂ ht₁ hsub)
  have h2' : (fun x ↦ dist p (φ₁ x)) ~[cobounded _]
      fun x ↦ ‖(h₂.toPartialDiffeomorph.symm ∘ φ₁) x‖ :=
    h2.congr_left ((eventually_transition_mem h₂ hsub).mono fun _ hx ↦ congrArg (dist p) hx.2)
  exact h2'.symm.trans h1

/-- **Coordinate rigidity between two parametrizations of an end, sharp form** (Lee–Parker,
Theorem 9.5). Let `φ₁` and `φ₂` be two asymptotically Euclidean ends of order `t > 0` in dimension
`n ≥ 2` such that `φ₁ x` eventually lies in the image of `φ₂`. Then there is a linear isometry `A`
such that for every `σ ≥ 1 - t` (with `σ > 0` when `t = 1`), there is a translation `c` with
`φ₂⁻¹ (φ₁ x) - A x - c` a symbol of order `σ` and regularity `2` at infinity. -/
theorem exists_forall_isSymbolAtInfinity_sub_symm_comp {t R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₁ : IsAsymptoticallyEuclideanEnd I t R₁ φ₁)
    (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂) (hn : 1 < n) (ht : 0 < t)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ σ, 1 - t ≤ σ → (t = 1 → 0 < σ) → ∃ c : EuclideanSpace ℝ (Fin n),
        IsSymbolAtInfinity 2 σ fun x ↦ h₂.toPartialDiffeomorph.symm (φ₁ x) - A x - c := by
  have hψsmooth := h₁.eventually_contDiffAt_symm_comp h₂ hsub
  have hψ2 : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 (h₂.toPartialDiffeomorph.symm ∘ φ₁) x :=
    hψsmooth.mono fun _ hx ↦ hx.of_le (by simp)
  have hψx : (fun x ↦ x) =O[cobounded _] (h₂.toPartialDiffeomorph.symm ∘ φ₁) :=
    (h₁.isEquivalent_norm_symm_comp h₂ ht ht hsub).symm.isBigO.of_norm_left.of_norm_right
  have hpull := h₂.pullbackMetricCoeff_eventuallyEq_coordinatePullback_symm_comp hsub
  exact exists_forall_isSymbolAtInfinity_sub_of_coordinatePullback (by simpa using hn) ht
    (fun i j ↦ (h₁.isSymbolAtInfinity_pullbackMetricCoeff_sub_one i j).of_le one_le_two)
    (fun i j ↦ (h₂.isSymbolAtInfinity_pullbackMetricCoeff_sub_one i j).of_le one_le_two)
    hψ2 hψx hpull

/-- **Coordinate rigidity between two parametrizations of an end** (Lee–Parker, Theorem 9.5).
Under the hypotheses of `exists_forall_isSymbolAtInfinity_sub_symm_comp`, there is a linear
isometry `A` such that for every `ε > 0` there is a translation `c` with `φ₂⁻¹ (φ₁ x) - A x - c`
a symbol of order `1 - t + ε` and regularity `2` at infinity. -/
theorem exists_isSymbolAtInfinity_sub_symm_comp {t R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₁ : IsAsymptoticallyEuclideanEnd I t R₁ φ₁)
    (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂) (hn : 1 < n) (ht : 0 < t)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ ε > 0, ∃ c : EuclideanSpace ℝ (Fin n),
        IsSymbolAtInfinity 2 (1 - t + ε) fun x ↦ h₂.toPartialDiffeomorph.symm (φ₁ x) - A x - c := by
  obtain ⟨A, hA⟩ := h₁.exists_forall_isSymbolAtInfinity_sub_symm_comp h₂ hn ht hsub
  exact ⟨A, fun ε hε ↦ hA _ (by linarith) fun h ↦ by linarith⟩

end Metric

end IsAsymptoticallyEuclideanEnd

end TauCeti
