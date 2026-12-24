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
of `φ₂` as `‖x‖ → ∞`. Inside `TauCeti.IsAsymptoticallyEuclideanEnd`, the transition map
`ψ = φ₂⁻¹ ∘ φ₁` is smooth near infinity (`eventually_contDiffAt_toPartialDiffeomorph_symm_comp`),
pulls back the metric coefficients of `φ₂` to those of `φ₁`
(`pullbackMetricCoeff_eventuallyEq_coordinatePullback_toPartialDiffeomorph_symm_comp`),
and satisfies the asymptotic norm equivalence `‖ψ x‖ ~ ‖x‖`
(`isEquivalent_norm_toPartialDiffeomorph_symm_comp`), giving `‖x‖ = O(‖ψ x‖)`.

Applying the coordinate-matrix rigidity theorem
(`TauCeti.exists_forall_isSymbolAtInfinity_sub_of_coordinatePullback`) shows that `ψ` differs
near infinity from a Euclidean rigid motion `x ↦ A x + c` by a symbol of order `σ ≥ 1 - t` (with
`σ > 0` when `t = 1`) and regularity `2`
(`exists_forall_isSymbolAtInfinity_sub_toPartialDiffeomorph_symm_comp`), and in particular by a
symbol of order `1 - t + ε` for every `ε > 0`
(`exists_isSymbolAtInfinity_sub_toPartialDiffeomorph_symm_comp`).

## Main results

In namespace `TauCeti.IsAsymptoticallyEuclideanEnd`:

* `eventually_contDiffAt_toPartialDiffeomorph_symm_comp`: the transition map `φ₂⁻¹ ∘ φ₁` is smooth
  near infinity.
* `pullbackMetricCoeff_eventuallyEq_coordinatePullback_toPartialDiffeomorph_symm_comp`: the
  transition map pulls back the metric coefficients of `φ₂` to those of `φ₁` near infinity.
* `tendsto_cobounded_toPartialDiffeomorph_symm_comp`: composing any map tending to infinity in `M`
  and eventually landing in the image of `φ₂` with `φ₂⁻¹` tends to infinity in Euclidean space.
* `eventually_mem_image_of_frequently_mem_image`: two ends whose images meet arbitrarily far out
  parametrize the same end; `eventually_mem_image_comm`: this relation is symmetric.
* `isEquivalent_norm_toPartialDiffeomorph_symm_comp`: for two ends of positive order, the
  transition map satisfies `‖φ₂⁻¹ (φ₁ x)‖ ~ ‖x‖`.
* `exists_forall_isSymbolAtInfinity_sub_toPartialDiffeomorph_symm_comp` and
  `exists_isSymbolAtInfinity_sub_toPartialDiffeomorph_symm_comp`: two parametrizations of the same
  end differ near infinity by a Euclidean rigid motion plus an `O₂(‖x‖ ^ σ)` error (sharp for
  `t ≠ 1`, and `O₂(‖x‖ ^ (1 - t + ε))` for every `ε > 0`).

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

/-- The transition map `φ₂⁻¹ ∘ φ₁` between two asymptotically Euclidean ends, with `φ₁ x`
eventually landing in the image of `φ₂`, is smooth near infinity. -/
theorem eventually_contDiffAt_toPartialDiffeomorph_symm_comp {t₁ t₂ R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (h₁ : IsAsymptoticallyEuclideanEnd I t₁ R₁ φ₁)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∀ᶠ x in cobounded _, ContDiffAt ℝ ∞ (h₂.toPartialDiffeomorph.symm ∘ φ₁) x := by
  have hU : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)ᶜ ∈ cobounded _ :=
    isBounded_def.1 isBounded_closedBall
  filter_upwards [hsub, hU] with x hx hxR₁
  have hφ₁ := h₁.contMDiffOn.contMDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hxR₁)
  exact contMDiffAt_iff_contDiffAt.1 ((h₂.contMDiffAt_toPartialDiffeomorph_symm hx).comp x hφ₁)

/-- The transition map `φ₂⁻¹ ∘ φ₁` pulls back the metric coefficients of `φ₂` to those of `φ₁`
near infinity whenever `φ₁ x` eventually lies in the image of `φ₂`. Holds for any map `φ₁` from
`EuclideanSpace ℝ (Fin m)` without any differentiability assumption on `φ₁`. -/
theorem pullbackMetricCoeff_eventuallyEq_coordinatePullback_toPartialDiffeomorph_symm_comp
    {m : ℕ} {t₂ R₂ : ℝ} {φ₁ : EuclideanSpace ℝ (Fin m) → M}
    {φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    pullbackMetricCoeff I φ₁ =ᶠ[cobounded _]
      coordinatePullback (h₂.toPartialDiffeomorph.symm ∘ φ₁) (pullbackMetricCoeff I φ₂) := by
  set ψ := h₂.toPartialDiffeomorph.symm ∘ φ₁
  filter_upwards [Metric.eventually_cobounded_eventually_nhds.2 hsub, hsub] with x hnhds hx
  by_cases hψd : DifferentiableAt ℝ ψ x
  · have hcomp : φ₂ ∘ ψ =ᶠ[𝓝 x] φ₁ :=
      hnhds.mono fun _ hy ↦ h₂.apply_toPartialDiffeomorph_symm_apply hy
    rw [← pullbackMetricCoeff_congr_of_eventuallyEq hcomp]
    exact pullbackMetricCoeff_comp_eq_coordinatePullback
      (h₂.mdifferentiableAt (h₂.toPartialDiffeomorph_symm_mem hx)) hψd
  · -- Where `ψ` fails to be differentiable, `φ₁` fails to be manifold-differentiable as well,
    -- so both sides vanish.
    have hφ₁nd : ¬ MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I φ₁ x := fun hφ₁d ↦
      hψd (mdifferentiableAt_iff_differentiableAt.1
        (((h₂.contMDiffAt_toPartialDiffeomorph_symm hx).mdifferentiableAt (by simp)).comp x hφ₁d))
    ext i j
    -- `TangentSpace` is not reducible to `EuclideanSpace` for `simp`, so evaluate `mfderiv φ₁ x`
    -- on a tangent vector first.
    have h0 (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) :
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I φ₁ x v = 0 := by
      simp [mfderiv_zero_of_not_mdifferentiableAt hφ₁nd]
    rw [pullbackMetricCoeff_apply, coordinatePullback_apply ψ (pullbackMetricCoeff I φ₂) x i j,
      h0 (EuclideanSpace.basisFun (Fin m) ℝ i), fderiv_zero_of_not_differentiableAt hψd]
    simp

end Topological

section Metric

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- Composing a map `φ₁ : α → M` that tends to infinity along `l` and eventually lands in the
image of an asymptotically Euclidean end `φ₂` with the inverse `φ₂⁻¹` gives a map tending to
infinity in Euclidean space. -/
theorem tendsto_cobounded_toPartialDiffeomorph_symm_comp {α : Type*} {l : Filter α}
    {t₂ R₂ : ℝ} {φ₁ : α → M} {φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (hφ₁ : Tendsto φ₁ l (cobounded M))
    (hsub : ∀ᶠ x in l, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    Tendsto (h₂.toPartialDiffeomorph.symm ∘ φ₁) l (cobounded _) := by
  refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop.2 fun b ↦ ?_)
  have hb := h₂.isBounded_image_inter_closedBall b
  filter_upwards [hsub, hφ₁ (isBounded_def.1 hb)] with x hx hnot
  by_contra hlt
  push Not at hlt
  exact hnot ⟨(h₂.toPartialDiffeomorph.symm ∘ φ₁) x,
    ⟨h₂.toPartialDiffeomorph_symm_mem hx, mem_closedBall_zero_iff.2 hlt.le⟩,
    h₂.apply_toPartialDiffeomorph_symm_apply hx⟩

/-- **Two parametrizations that meet arbitrarily far out parametrize the same end.** Let `φ₁` and
`φ₂` be asymptotically Euclidean ends of positive order in dimension `n ≥ 2`. If `φ₁ x` lies in the
image of `φ₂` for some `x` of arbitrarily large norm, then `φ₂ y` lies in the image of `φ₁` for all
`y` of large norm. -/
theorem eventually_mem_image_of_frequently_mem_image {t₁ t₂ R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (h₁ : IsAsymptoticallyEuclideanEnd I t₁ R₁ φ₁) (hn : 1 < n) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hmeet : ∃ᶠ x in cobounded _,
      φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∀ᶠ y in cobounded _, φ₂ y ∈ φ₁ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)ᶜ := by
  have hext (R : ℝ) : ∀ᶠ x in cobounded _, x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ :=
    isBounded_def.1 isBounded_closedBall
  -- Beyond some radius `ρ ≥ R₂`, `φ₂` avoids the image of the annulus `R₁ < ‖x‖ ≤ R₁ + 1`.
  obtain ⟨ρ, hρR, hρ⟩ : ∃ ρ, R₂ ≤ ρ ∧ ∀ y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)ᶜ,
      φ₂ y ∉ φ₁ '' ((closedBall 0 R₁)ᶜ ∩ closedBall 0 (R₁ + 1)) := by
    obtain ⟨r, -, hr⟩ :=
      (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).eventually_iff.1
        (h₂.tendsto_cobounded ht₂ (isBounded_def.1 (h₁.isBounded_image_inter_closedBall (R₁ + 1))))
    exact ⟨max R₂ r, le_max_left _ _, fun y hy ↦
      hr (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_right _ _)) hy)⟩
  -- So the connected set `φ₂ '' {y | ρ < ‖y‖}` is covered by the image of `φ₁`, which is open, and
  -- the complement of the closed set `φ₁ '' {x | R₁ + 1 ≤ ‖x‖}`, and misses their intersection.
  have hconn : IsPreconnected (φ₂ '' (closedBall 0 ρ)ᶜ) :=
    ((h₂.mono_radius hρR).isPathConnected_image hn).isConnected.isPreconnected
  have hsub : φ₁ '' {x | R₁ + 1 ≤ ‖x‖} ⊆ φ₁ '' (closedBall 0 R₁)ᶜ :=
    image_mono fun x (hx : R₁ + 1 ≤ ‖x‖) ↦ by simpa using (lt_add_one R₁).trans_le hx
  have hdisj : φ₂ '' (closedBall 0 ρ)ᶜ ∩
      (φ₁ '' (closedBall 0 R₁)ᶜ ∩ (φ₁ '' {x | R₁ + 1 ≤ ‖x‖})ᶜ) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨y, hy, rfl⟩, ⟨x, hx, hxy⟩, hnot⟩
    exact hρ y hy ⟨x, ⟨hx, mem_closedBall_zero_iff.2
      (le_of_not_ge fun hle ↦ hnot ⟨x, hle, hxy⟩)⟩, hxy⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hconn _ _ h₁.isOpen_image
    (h₁.isClosed_image_setOf_le_norm ht₁ (lt_add_one R₁)).isOpen_compl
    (fun p _ ↦ (em (p ∈ φ₁ '' {x | R₁ + 1 ≤ ‖x‖})).imp (@hsub p) id) hdisj with h | h
  · exact (hext ρ).mono fun y hy ↦ h (mem_image_of_mem φ₂ hy)
  · -- The images meet arbitrarily far out, so the connected set is not in that complement.
    obtain ⟨x, ⟨y, hy, hyx⟩, hx, hxρ⟩ := (hmeet.and_eventually ((hext (R₁ + 1)).and
      (h₁.tendsto_cobounded ht₁
        (isBounded_def.1 (h₂.isBounded_image_inter_closedBall ρ))))).exists
    refine absurd ⟨x, ?_, hyx.symm⟩
      (h (mem_image_of_mem φ₂ (show y ∈ (closedBall 0 ρ)ᶜ from fun hyρ ↦ hxρ ⟨y, ⟨hy, hyρ⟩, hyx⟩)))
    exact le_of_lt (by simpa using hx)

/-- **Parametrizing the same end is a symmetric relation.** For asymptotically Euclidean ends `φ₁`
and `φ₂` of positive order in dimension `n ≥ 2`, `φ₁ x` lies in the image of `φ₂` for all `x` of
large norm if and only if `φ₂ y` lies in the image of `φ₁` for all `y` of large norm. -/
theorem eventually_mem_image_comm {t₁ t₂ R₁ R₂ : ℝ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (h₁ : IsAsymptoticallyEuclideanEnd I t₁ R₁ φ₁) (hn : 1 < n) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) ↔
      ∀ᶠ y in cobounded _, φ₂ y ∈ φ₁ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)ᶜ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun h ↦ h₂.eventually_mem_image_of_frequently_mem_image h₁ hn ht₁ ht₂ h.frequently,
    fun h ↦ h₁.eventually_mem_image_of_frequently_mem_image h₂ hn ht₂ ht₁ h.frequently⟩

/-- For two asymptotically Euclidean ends of positive order with `φ₁` eventually in the image of
`φ₂`, the transition map satisfies `‖φ₂⁻¹ (φ₁ x)‖ ~ ‖x‖` at infinity. -/
theorem isEquivalent_norm_toPartialDiffeomorph_symm_comp {t₁ t₂ R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (h₁ : IsAsymptoticallyEuclideanEnd I t₁ R₁ φ₁) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    (fun x ↦ ‖(h₂.toPartialDiffeomorph.symm ∘ φ₁) x‖) ~[cobounded _] fun x ↦ ‖x‖ := by
  -- Compare both ends with the Riemannian distance from a fixed point `p`.
  obtain ⟨p, -⟩ := h₁.nonempty_image
  have h1 : (fun x ↦ dist p (φ₁ x)) ~[cobounded _] fun x ↦ ‖x‖ :=
    (h₁.isLittleO_dist_sub_norm ht₁ p).isEquivalent
  have h2 : (fun x ↦ dist p (φ₂ ((h₂.toPartialDiffeomorph.symm ∘ φ₁) x))) ~[cobounded _]
      fun x ↦ ‖(h₂.toPartialDiffeomorph.symm ∘ φ₁) x‖ :=
    (h₂.isLittleO_dist_sub_norm ht₂ p).isEquivalent.comp_tendsto
      (h₂.tendsto_cobounded_toPartialDiffeomorph_symm_comp (h₁.tendsto_cobounded ht₁) hsub)
  have h2' : (fun x ↦ dist p (φ₁ x)) ~[cobounded _]
      fun x ↦ ‖(h₂.toPartialDiffeomorph.symm ∘ φ₁) x‖ :=
    h2.congr_left (hsub.mono fun _ hx ↦ congrArg (dist p)
      (h₂.apply_toPartialDiffeomorph_symm_apply hx))
  exact h2'.symm.trans h1

/-- **Coordinate rigidity between two parametrizations of an end, sharp form** (Lee–Parker,
Theorem 9.5). Let `φ₁` and `φ₂` be two asymptotically Euclidean ends of order `t > 0` in dimension
`n ≥ 2` such that `φ₁ x` eventually lies in the image of `φ₂`. Then there is a linear isometry `A`
such that for every `σ ≥ 1 - t` (with `σ > 0` when `t = 1`), there is a translation `c` with
`φ₂⁻¹ (φ₁ x) - A x - c` a symbol of order `σ` and regularity `2` at infinity. -/
theorem exists_forall_isSymbolAtInfinity_sub_toPartialDiffeomorph_symm_comp {t R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (h₁ : IsAsymptoticallyEuclideanEnd I t R₁ φ₁) (hn : 1 < n) (ht : 0 < t)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ σ, 1 - t ≤ σ → (t = 1 → 0 < σ) → ∃ c : EuclideanSpace ℝ (Fin n),
        IsSymbolAtInfinity 2 σ fun x ↦ h₂.toPartialDiffeomorph.symm (φ₁ x) - A x - c := by
  have hψsmooth := h₂.eventually_contDiffAt_toPartialDiffeomorph_symm_comp h₁ hsub
  have hψ2 : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 (h₂.toPartialDiffeomorph.symm ∘ φ₁) x :=
    hψsmooth.mono fun _ hx ↦ hx.of_le (by simp)
  have hψx : (fun x ↦ x) =O[cobounded _] (h₂.toPartialDiffeomorph.symm ∘ φ₁) :=
    (h₂.isEquivalent_norm_toPartialDiffeomorph_symm_comp h₁ ht ht hsub).symm.isBigO
      |>.of_norm_left.of_norm_right
  have hpull :=
    h₂.pullbackMetricCoeff_eventuallyEq_coordinatePullback_toPartialDiffeomorph_symm_comp hsub
  exact exists_forall_isSymbolAtInfinity_sub_of_coordinatePullback (by simpa using hn) ht
    (fun i j ↦ (h₁.isSymbolAtInfinity_pullbackMetricCoeff_sub_one i j).of_le one_le_two)
    (fun i j ↦ (h₂.isSymbolAtInfinity_pullbackMetricCoeff_sub_one i j).of_le one_le_two)
    hψ2 hψx hpull

/-- **Coordinate rigidity between two parametrizations of an end** (Lee–Parker, Theorem 9.5).
Under the hypotheses of `exists_forall_isSymbolAtInfinity_sub_toPartialDiffeomorph_symm_comp`,
there is a linear isometry `A` such that for every `ε > 0` there is a translation `c` with
`φ₂⁻¹ (φ₁ x) - A x - c` a symbol of order `1 - t + ε` and regularity `2` at infinity. -/
theorem exists_isSymbolAtInfinity_sub_toPartialDiffeomorph_symm_comp {t R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (h₁ : IsAsymptoticallyEuclideanEnd I t R₁ φ₁) (hn : 1 < n) (ht : 0 < t)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ ε > 0, ∃ c : EuclideanSpace ℝ (Fin n),
        IsSymbolAtInfinity 2 (1 - t + ε) fun x ↦ h₂.toPartialDiffeomorph.symm (φ₁ x) - A x - c := by
  obtain ⟨A, hA⟩ :=
    h₂.exists_forall_isSymbolAtInfinity_sub_toPartialDiffeomorph_symm_comp h₁ hn ht hsub
  exact ⟨A, fun ε hε ↦ hA _ (by linarith) fun h ↦ by linarith⟩

end Metric

end IsAsymptoticallyEuclideanEnd

end TauCeti
