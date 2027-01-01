/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import TauCeti.Analysis.Analytic.SingularDirection
public import TauCeti.Geometry.RealAnalytic.Semianalytic.CommonZeros
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Calculus.FDeriv.RankDrop
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.SardSmale
import TauCeti.Geometry.RealAnalytic.Semianalytic.Decomposition
import TauCeti.Topology.Algebra.Module.Baire

/-!
# Singular directions of real analytic maps

The incidence set in Łojasiewicz, *Triangulation of semi-analytic sets* (1964), §2, Lemma 3,
consists of the pairs `(x, v)` for which the restriction of `f` to the line `x + ξ • v`
vanishes near `ξ = 0`. Near any such pair, and also off the incidence set, there is a uniform
finite bound on the orders of the directional derivatives needed to test this condition.
The zeroth derivative is included. This holds over both `ℝ` and `ℂ`, so it applies also on a
complex neighbourhood for a holomorphic extension of `f`.

For a real analytic map the incidence set is therefore semianalytic at every pair based at a
point of analyticity. This allows local normal decomposition before projecting to directions.

Projecting the incidence set to the directions gives Łojasiewicz's Lemma 3: if `f` is analytic
near every point of a set `G` in a finite-dimensional real normed space and vanishes near no point
of `G`, the directions singular for `f` at some point of `G` form a meagre set. Countable unions of
meagre sets are meagre, so the directions nonsingular for countably many such functions are
residual, hence dense (Lemma 4). These directions are the ones along which Weierstrass
preparation applies to every function of the family at once, as Łojasiewicz's triangulation
requires.

## Main results

* `AnalyticAt.semianalyticAt_setOf_eventually_apply_add_smul_eq_zero`: the incidence set is
  semianalytic at every pair based at a point of analyticity.
* `AnalyticOnNhd.isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero`,
  `AnalyticOnNhd.isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero_of_isPreconnected`:
  Lemma 3, the singular directions form a meagre set.
* `TauCeti.setOf_forall_forall_not_eventually_apply_add_smul_eq_zero_mem_residual`,
  `TauCeti.dense_setOf_forall_forall_not_eventually_apply_add_smul_eq_zero`: Lemma 4, the
  directions nonsingular for a countable family are residual and dense.

## Proof of Lemma 3

The argument is Łojasiewicz's, except for the normalization of the directions: the source takes unit
vectors, while here they are normalized by `ℓ v = 1` off the nowhere dense hyperplane `ℓ = 0` of a
nonzero linear functional `ℓ`. The normalized incidence set is semianalytic at each of its points,
hence covered by countably many analytic charts of analytic submanifolds. Along the parametrization
`y ↦ (g y, h y)` of one chart, the swept map `(y, t) ↦ g y + t • h y` takes values in the zero set
of `f`, which has empty interior, so its rank is less than the dimension of the space. Since `ℓ` is
constant along `h`, the direction `h y` is transverse to the range of the derivative of `h`, so the
Lefschetz–Whitehead estimate `HasFDerivAt.finrank_range_lt_of_infinite` (Lemma 2) bounds the rank of
`h` by the dimension minus two. The cone `(y, t) ↦ t • h y` therefore has rank less than the
dimension, and its image, which contains every singular direction of the chart off `ℓ = 0`, is
meagre by Sard's theorem (Lemma 1, `TauCeti.isMeagre_image_criticalPoints_of_isFredholm`).

## References

* S. Łojasiewicz, *Triangulation of semi-analytic sets*, Annali della Scuola Normale Superiore di
  Pisa (3) 18 (1964), 449–474, §2, Lemmas 1–4.
-/

public section

open Filter Set Topology TauCeti

namespace AnalyticAt

/-- On a neighbourhood in the space of pairs of points and directions, vanishing on a line
as a germ is detected by the directional derivatives up to one fixed order. -/
theorem exists_eventually_apply_add_smul_eq_zero_iff_forall_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) (v : E) :
    ∃ N : ℕ, ∀ᶠ q : E × E in 𝓝 (x, v), (∀ᶠ ξ in 𝓝 (0 : 𝕜), f (q.1 + ξ • q.2) = 0) ↔
      ∀ n ≤ N, iteratedFDeriv 𝕜 n f q.1 (fun _ ↦ q.2) = 0 := by
  obtain ⟨U, hU, h⟩ := hf.exists_mem_nhds_analyticOnNhd
  have hV : U ×ˢ (univ : Set E) ∈ 𝓝 (x, v) := prod_mem_nhds hU univ_mem
  obtain ⟨I, hI, he⟩ := exists_finite_forall_eq_zero_iff_of_analyticOnNhd hV
    h.iteratedFDeriv_apply_diag
  obtain ⟨N, hN⟩ := hI.bddAbove
  refine ⟨N, ?_⟩
  filter_upwards [hV, he] with q hq hq'
  rw [(h q.1 hq.1).eventually_apply_add_smul_eq_zero_iff]
  exact ⟨fun ha n _ ↦ ha n, fun ha ↦ hq'.mpr fun n hn ↦ ha n (hN hn)⟩

/-- The incidence set of singular directions of a real analytic map is semianalytic locally
in the pair of base point and direction. -/
theorem semianalyticAt_setOf_eventually_apply_add_smul_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt ℝ f x) (v : E) :
    SemianalyticAt {q : E × E | ∀ᶠ ξ in 𝓝 (0 : ℝ), f (q.1 + ξ • q.2) = 0} (x, v) := by
  obtain ⟨U, hU, h⟩ := hf.exists_mem_nhds_analyticOnNhd
  have hV : U ×ˢ (univ : Set E) ∈ 𝓝 (x, v) := prod_mem_nhds hU univ_mem
  apply (semianalyticAt_setOf_forall_eq_zero hV h.iteratedFDeriv_apply_diag).congr
  filter_upwards [hV] with q hq
  exact (h q.1 hq.1).eventually_apply_add_smul_eq_zero_iff.symm

end AnalyticAt

/-! ### Meagreness of the singular directions -/

section Meagre

open Module
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {G : Set E}

namespace TauCeti

/-- Near `(y₀, 0)`, the swept map `(y, t) ↦ g y + t • h y` takes values in `G` and in the zero set
of `f`, when near `y₀` the point `g y` lies in `G` and `f` vanishes near `0` on the line through
`g y` in the direction `h y`. -/
private theorem eventually_sweep_mem_and_eq_zero {D : Type*} [TopologicalSpace D]
    (hG : IsOpen G) (hf : AnalyticOnNhd ℝ f G) {g h : D → E} {y₀ : D}
    (hg : ContinuousAt g y₀) (hh : ContinuousAt h y₀)
    (hmem : ∀ᶠ y in 𝓝 y₀, g y ∈ G ∧ ∀ᶠ ξ in 𝓝 (0 : ℝ), f (g y + ξ • h y) = 0) :
    ∀ᶠ q in 𝓝 (y₀, (0 : ℝ)), g q.1 + q.2 • h q.1 ∈ G ∧ f (g q.1 + q.2 • h q.1) = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hG _ hmem.self_of_nhds.1
  set M := ‖h y₀‖ + 1
  have hM : 0 < M := by positivity
  have hρ : 0 < r / 2 / M := by positivity
  have hnear : ∀ᶠ y in 𝓝 y₀, dist (g y) (g y₀) < r / 2 ∧ ‖h y‖ < M :=
    (hg.eventually (Metric.ball_mem_nhds _ (half_pos hr))).and
      (hh.norm.eventually (Iio_mem_nhds (lt_add_one _)))
  have hball₀ : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Metric.ball (0 : ℝ) (r / 2 / M) :=
    Metric.ball_mem_nhds _ hρ
  filter_upwards [(hmem.and hnear).prod_inl_nhds (0 : ℝ), hball₀.prod_inr_nhds y₀] with q hq' hq
  obtain ⟨⟨-, hzero⟩, hdist, hnorm⟩ := hq'
  -- The segment of parameters `ξ ∈ ball 0 (r / 2 / M)` stays in `ball (g y₀) r ⊆ G`.
  have hseg (ξ : ℝ) (hξ : ξ ∈ Metric.ball (0 : ℝ) (r / 2 / M)) :
      g q.1 + ξ • h q.1 ∈ Metric.ball (g y₀) r := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hξ
    have hsmul : ‖ξ • h q.1‖ < r / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |ξ| * ‖h q.1‖ ≤ |ξ| * M := by gcongr
        _ < r / 2 / M * M := by gcongr
        _ = r / 2 := div_mul_cancel₀ _ hM.ne'
    rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
    calc ‖g q.1 - g y₀ + ξ • h q.1‖ ≤ ‖g q.1 - g y₀‖ + ‖ξ • h q.1‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := by rw [← dist_eq_norm]; exact add_lt_add hdist hsmul
      _ = r := add_halves r
  -- By the identity theorem on this segment, `f` vanishes at the parameter `q.2`.
  have han : AnalyticOnNhd ℝ (fun ξ : ℝ ↦ f (g q.1 + ξ • h q.1)) (Metric.ball 0 (r / 2 / M)) :=
    fun ξ hξ ↦ (hf _ (hball (hseg ξ hξ))).comp_of_eq
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  exact ⟨hball (hseg _ hq), han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (Metric.mem_ball_self hρ) hzero hq⟩

variable [FiniteDimensional ℝ E]

/-- **The rank estimate behind Łojasiewicz's Lemma 3.** Let `ψ = (g, h)` be an analytic family of
pairs of a point `g y ∈ G` and a direction `h y` normalized by `ℓ (h y) = 1`, such that `f` vanishes
near `0` on the line through `g y` in the direction `h y`. If `f` vanishes near no point of `G`,
then the derivative of `h` has rank less than `finrank ℝ E - 1`. -/
private theorem finrank_range_fderiv_snd_add_one_lt {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [FiniteDimensional ℝ D] (hG : IsOpen G) (hf : AnalyticOnNhd ℝ f G)
    (h0 : ∀ x ∈ G, ¬ f =ᶠ[𝓝 x] 0) {ℓ : E →L[ℝ] ℝ} {ψ : D → E × E} {y₀ : D}
    (hψ : ∀ᶠ y in 𝓝 y₀, AnalyticAt ℝ ψ y)
    (hmem : ∀ᶠ y in 𝓝 y₀, (ψ y).1 ∈ G ∧ ℓ (ψ y).2 = 1 ∧
      ∀ᶠ ξ in 𝓝 (0 : ℝ), f ((ψ y).1 + ξ • (ψ y).2) = 0) :
    finrank ℝ (LinearMap.range (fderiv ℝ (fun y ↦ (ψ y).2) y₀ : D →ₗ[ℝ] E)) + 1 <
      finrank ℝ E := by
  have hψ₀ : AnalyticAt ℝ ψ y₀ := hψ.self_of_nhds
  have hgan : AnalyticAt ℝ (fun y ↦ (ψ y).1) y₀ := analyticAt_fst.comp hψ₀
  have hhan : AnalyticAt ℝ (fun y ↦ (ψ y).2) y₀ := analyticAt_snd.comp hψ₀
  -- The swept map `σ (y, t) = g y + t • h y` vanishes near `(y₀, 0)`, so it has rank less than
  -- `finrank ℝ E` there: otherwise it would be open at some point, and `f` would vanish near a
  -- point of `G`.
  have hzero := eventually_sweep_mem_and_eq_zero hG hf hgan.continuousAt hhan.continuousAt
    (hmem.mono fun y hy ↦ ⟨hy.1, hy.2.2⟩)
  have hrank : ∀ᶠ q in 𝓝 (y₀, (0 : ℝ)), finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : D × ℝ ↦ (ψ q.1).1 + q.2 • (ψ q.1).2) q : D × ℝ →ₗ[ℝ] E)) ≤
        finrank ℝ E - 1 := by
    filter_upwards [hzero.eventually_nhds, hψ.prod_inl_nhds (0 : ℝ)] with q hq hψq
    have hσ : AnalyticAt ℝ (fun q : D × ℝ ↦ (ψ q.1).1 + q.2 • (ψ q.1).2) q :=
      (analyticAt_fst.comp (hψq.comp analyticAt_fst)).add
        (analyticAt_snd.smul (analyticAt_snd.comp (hψq.comp analyticAt_fst)))
    by_contra hlt
    have htop : LinearMap.range
        (fderiv ℝ (fun q : D × ℝ ↦ (ψ q.1).1 + q.2 • (ψ q.1).2) q : D × ℝ →ₗ[ℝ] E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
    have hmap := hσ.hasStrictFDerivAt.map_nhds_eq_of_surj htop
    refine h0 _ hq.self_of_nhds.1 ?_
    rw [← hmap]
    exact hq.mono fun _ h ↦ h.2
  have hinf : {t : ℝ | finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : D × ℝ ↦ (ψ q.1).1 + q.2 • (ψ q.1).2) (y₀, t) : D × ℝ →ₗ[ℝ] E)) ≤
        finrank ℝ E - 1}.Infinite :=
    infinite_of_mem_nhds 0 ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hrank)
  -- The direction `h y₀` is transverse to the range of the derivative of `h`, along which `ℓ`
  -- is constant.
  have hx : (ψ y₀).2 ∉ LinearMap.range (fderiv ℝ (fun y ↦ (ψ y).2) y₀ : D →ₗ[ℝ] E) := by
    rintro ⟨e, he⟩
    have h₁ : HasFDerivAt (fun y ↦ ℓ (ψ y).2) (ℓ.comp (fderiv ℝ (fun y ↦ (ψ y).2) y₀)) y₀ :=
      ℓ.hasFDerivAt.comp y₀ hhan.differentiableAt.hasFDerivAt
    have h₂ : HasFDerivAt (fun y ↦ ℓ (ψ y).2) (0 : D →L[ℝ] ℝ) y₀ :=
      (hasFDerivAt_const (1 : ℝ) y₀).congr_of_eventuallyEq (hmem.mono fun y hy ↦ hy.2.1)
    have h₃ := congrArg (· e) (h₁.unique h₂)
    rw [ContinuousLinearMap.coe_coe] at he
    simp [he, hmem.self_of_nhds.2.1] at h₃
  have := hhan.differentiableAt.hasFDerivAt.finrank_range_lt_of_infinite
    hgan.differentiableAt.hasFDerivAt hx hinf
  omega

/-- For an analytic family `ψ = (g, h)` on an open set `V` as in
`finrank_range_fderiv_snd_add_one_lt`, the cone `(y, t) ↦ t • h y` over the directions has
meagre image, by Sard's theorem. -/
private theorem isMeagre_image_smul_snd {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (hG : IsOpen G) (hf : AnalyticOnNhd ℝ f G)
    (h0 : ∀ x ∈ G, ¬ f =ᶠ[𝓝 x] 0) {ℓ : E →L[ℝ] ℝ} {V : Set D} (hV : IsOpen V) {ψ : D → E × E}
    (hψ : AnalyticOnNhd ℝ ψ V)
    (hψV : ∀ y ∈ V, (ψ y).1 ∈ G ∧ ℓ (ψ y).2 = 1 ∧
      ∀ᶠ ξ in 𝓝 (0 : ℝ), f ((ψ y).1 + ξ • (ψ y).2) = 0) :
    IsMeagre ((fun q : D × ℝ ↦ q.2 • (ψ q.1).2) '' (V ×ˢ univ)) := by
  have han (q : D × ℝ) (hq : q ∈ V ×ˢ (univ : Set ℝ)) :
      AnalyticAt ℝ (fun q : D × ℝ ↦ q.2 • (ψ q.1).2) q :=
    analyticAt_snd.smul (analyticAt_snd.comp ((hψ q.1 hq.1).comp analyticAt_fst))
  -- At each point the derivative has range inside `range (h') ⊔ ℝ ∙ h y`, of dimension less than
  -- `finrank ℝ E`.
  have hcrit (q : D × ℝ) (hq : q ∈ V ×ˢ (univ : Set ℝ)) :
      ¬ Function.Surjective (fderiv ℝ (fun q : D × ℝ ↦ q.2 • (ψ q.1).2) q) := by
    obtain ⟨y, t⟩ := q
    intro hsurj
    have hrank : finrank ℝ (LinearMap.range (fderiv ℝ (fun y ↦ (ψ y).2) y : D →ₗ[ℝ] E)) + 1 <
        finrank ℝ E := finrank_range_fderiv_snd_add_one_lt hG hf h0
      ((hV.eventually_mem hq.1).mono hψ) ((hV.eventually_mem hq.1).mono hψV)
    have hd : HasFDerivAt (fun q : D × ℝ ↦ q.2 • (ψ q.1).2)
        (t • (fderiv ℝ (fun y ↦ (ψ y).2) y).comp (ContinuousLinearMap.fst ℝ D ℝ) +
          (ContinuousLinearMap.snd ℝ D ℝ).smulRight (ψ y).2) (y, t) :=
      hasFDerivAt_snd.smul ((analyticAt_snd.comp (hψ y hq.1)).differentiableAt.hasFDerivAt.comp
        (y, t) (hasFDerivAt_fst (𝕜 := ℝ) (p := (y, t))))
    have hle : (⊤ : Submodule ℝ E) ≤
        LinearMap.range (fderiv ℝ (fun y ↦ (ψ y).2) y : D →ₗ[ℝ] E) ⊔ ℝ ∙ (ψ y).2 := by
      rintro w -
      obtain ⟨⟨e, s⟩, rfl⟩ := hsurj w
      rw [hd.fderiv]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have h₁ := (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    have h₂ : finrank ℝ (ℝ ∙ (ψ y).2) ≤ 1 := by
      simpa using finrank_span_le_card ({(ψ y).2} : Set E)
    rw [finrank_top] at h₁
    omega
  have hmeagre := isMeagre_image_criticalPoints_of_isFredholm (n := ω)
    (fun q hq ↦ (han q hq).contDiffAt)
    (fun _ _ ↦ ContinuousLinearMap.isFredholm_of_finiteDimensional _) (fun _ _ ↦ le_top)
  rwa [inter_eq_left.2 fun q hq ↦ hcrit q hq] at hmeagre

/-- The incidence set of points of `G` and directions normalized by `ℓ v = 1` that are singular
for `f` is semianalytic at each of its points. -/
private theorem semianalyticAt_setOf_mem_and_eq_one_and_eventually [CompleteSpace F]
    (hf : AnalyticOnNhd ℝ f G) (hG : IsOpen G) (ℓ : E →L[ℝ] ℝ) {p : E × E}
    (hp : p ∈ {p : E × E | p.1 ∈ G ∧ ℓ p.2 = 1 ∧ ∀ᶠ ξ in 𝓝 (0 : ℝ), f (p.1 + ξ • p.2) = 0}) :
    SemianalyticAt {p : E × E | p.1 ∈ G ∧ ℓ p.2 = 1 ∧
      ∀ᶠ ξ in 𝓝 (0 : ℝ), f (p.1 + ξ • p.2) = 0} p := by
  have h₁ : SemianalyticAt (Prod.fst ⁻¹' G) p :=
    (semianalyticAt_congr (eventuallyEqSet_univ.2 ((hG.preimage continuous_fst).mem_nhds hp.1))).2
      semianalyticAt_univ
  have h₂ : SemianalyticAt {p : E × E | ℓ p.2 - 1 = 0} p :=
    ((ℓ.analyticAt _).comp analyticAt_snd |>.sub analyticAt_const).semianalyticAt_setOf_eq_zero
  simp only [sub_eq_zero] at h₂
  exact h₁.inter (h₂.inter ((hf p.1 hp.1).semianalyticAt_setOf_eventually_apply_add_smul_eq_zero
    p.2))

/-- Off the kernel of a continuous linear functional `ℓ`, the singular directions of `f` form a
meagre set. The directions normalized by `ℓ v = 1` come, in coordinates, from countably many
analytic charts of analytic submanifolds, and the singular directions off `ℓ = 0` are the
multiples of these. -/
private theorem isMeagre_setOf_ne_zero_and_exists [CompleteSpace F] (hf : AnalyticOnNhd ℝ f G)
    (hG : IsOpen G) (h0 : ∀ x ∈ G, ¬ f =ᶠ[𝓝 x] 0) (ℓ : E →L[ℝ] ℝ) :
    IsMeagre {v : E | ℓ v ≠ 0 ∧ ∃ u ∈ G, ∀ᶠ ξ in 𝓝 (0 : ℝ), f (u + ξ • v) = 0} := by
  set T : Set (E × E) := {p | p.1 ∈ G ∧ ℓ p.2 = 1 ∧ ∀ᶠ ξ in 𝓝 (0 : ℝ), f (p.1 + ξ • p.2) = 0}
  let Φ : (Fin (finrank ℝ (E × E)) → ℝ) ≃L[ℝ] E × E := .ofFinrankEq (by simp)
  obtain ⟨𝒞, h𝒞c, h𝒞eq, h𝒞⟩ := exists_countable_isAnalyticSubmanifold_sUnion_eq (s := Φ ⁻¹' T)
    fun x hx ↦ (semianalyticAt_setOf_mem_and_eq_one_and_eventually hf hG ℓ hx).preimage
      (Φ.analyticAt x)
  choose! d _ hd using fun C hC ↦ (h𝒞 C hC).2.2
  have : Nonempty (OpenPartialHomeomorph (Fin (finrank ℝ (E × E)) → ℝ)
    (Fin (finrank ℝ (E × E)) → ℝ)) := ⟨.refl _⟩
  choose! 𝒜 h𝒜c h𝒜 h𝒜cov using fun C hC ↦ (hd C hC).exists_countable_isAnalyticChart
  -- The projection keeping the first `k` coordinates; `e.symm ∘ π k` parametrizes a chart.
  let π (k : ℕ) : (Fin (finrank ℝ (E × E)) → ℝ) →L[ℝ] Fin (finrank ℝ (E × E)) → ℝ :=
    (firstCoords ℝ k _).comp (firstCoords ℝ _ k)
  have hmeagre : IsMeagre (⋃ C ∈ 𝒞, ⋃ e ∈ 𝒜 C,
      (fun q : (Fin (finrank ℝ (E × E)) → ℝ) × ℝ ↦ q.2 • (Φ (e.symm (π (d C) q.1))).2) ''
        ((π (d C) ⁻¹' e.target) ×ˢ univ)) := by
    refine isMeagre_biUnion h𝒞c fun C hC ↦ isMeagre_biUnion (h𝒜c C hC) fun e he ↦ ?_
    refine isMeagre_image_smul_snd hG hf h0 (ℓ := ℓ) (e.open_target.preimage (π _).continuous)
      (fun y hy ↦ (Φ.analyticAt _).comp (((h𝒜 C hC e he).analyticOnNhd_symm _ hy).comp
        ((π _).analyticAt y))) fun y hy ↦ ?_
    have hyC : e.symm (π (d C) y) ∈ C :=
      ((h𝒜 C hC e he).mem_iff (e.map_target hy)).2 fun i hi ↦ by
        rw [e.right_inv hy]
        exact firstCoords_apply_of_le _ hi
    exact (h𝒞eq ▸ mem_sUnion_of_mem hyC hC : _ ∈ Φ ⁻¹' T)
  refine hmeagre.mono fun v ⟨hℓ, u, hu, hv⟩ ↦ ?_
  -- A direction with `ℓ v ≠ 0` is a multiple of a normalized direction lying in the cover.
  have hw : Φ.symm (u, (ℓ v)⁻¹ • v) ∈ ⋃₀ 𝒞 := by
    rw [h𝒞eq, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hu, by simp [hℓ], (eventually_apply_add_smul_smul_eq_zero_iff (inv_ne_zero hℓ)).2 hv⟩
  obtain ⟨C, hC, hxC⟩ := hw
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (h𝒜cov C hC hxC)
  have hπ : π (d C) (e (Φ.symm (u, (ℓ v)⁻¹ • v))) = e (Φ.symm (u, (ℓ v)⁻¹ • v)) :=
    (h𝒜 C hC e he).firstCoords_firstCoords_apply hxe hxC
  refine mem_iUnion₂.2 ⟨C, hC, mem_iUnion₂.2 ⟨e, he,
    ⟨(e (Φ.symm (u, (ℓ v)⁻¹ • v)), ℓ v), ⟨?_, trivial⟩, ?_⟩⟩⟩
  · rw [mem_preimage, hπ]
    exact e.map_source hxe
  · simp only [hπ, e.left_inv hxe, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
      mul_inv_cancel₀ hℓ, one_smul]

end TauCeti

namespace AnalyticOnNhd

variable [FiniteDimensional ℝ E]

/-- **Łojasiewicz's Lemma 3.** Let `f` be analytic on a neighbourhood of each point of a subset
`G` of a finite-dimensional real normed space, vanishing near no point of `G`. Then the directions
`v` that are singular for `f` at some point `u ∈ G`, in the sense that `f` vanishes near `0` on the
line `ξ ↦ u + ξ • v`, form a meagre set. -/
theorem isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero (hf : AnalyticOnNhd ℝ f G)
    (h0 : ∀ x ∈ G, ¬ f =ᶠ[𝓝 x] 0) :
    IsMeagre {v : E | ∃ u ∈ G, ∀ᶠ ξ in 𝓝 (0 : ℝ), f (u + ξ • v) = 0} := by
  wlog hF : CompleteSpace F generalizing F
  · -- Pass to the completion of `F`, in which `f` has the same zeros.
    have hf' : AnalyticOnNhd ℝ (fun x ↦ (f x : UniformSpace.Completion F)) G := fun x hx ↦
      ((UniformSpace.Completion.toComplL : F →L[ℝ] _).analyticAt _).comp (hf x hx)
    have h0' (x : E) (hx : x ∈ G) : ¬ (fun x ↦ (f x : UniformSpace.Completion F)) =ᶠ[𝓝 x] 0 :=
      fun hx0 ↦ h0 x hx (hx0.mono fun y hy ↦ UniformSpace.Completion.coe_eq_zero_iff.1 hy)
    simpa only [UniformSpace.Completion.coe_eq_zero_iff] using this hf' h0' inferInstance
  wlog hG : IsOpen G generalizing G
  · -- Enlarge `G` to the open set of points where `f` is analytic, away from the closure of the
    -- points near which `f` vanishes; `G` lies in it since zeros near `x` accumulate only if `f`
    -- vanishes near `x`.
    set U : Set E := {x | AnalyticAt ℝ f x} \ closure {x | f =ᶠ[𝓝 x] 0}
    have hGU : G ⊆ U := fun x hx ↦ ⟨hf x hx, fun hcl ↦ h0 x hx
      ((hf x hx).eventuallyEq_zero_of_frequently_eventuallyEq (mem_closure_iff_frequently.1 hcl))⟩
    refine (this (G := U) (fun x hx ↦ hx.1) (fun x hx hx0 ↦ hx.2 (subset_closure hx0))
      ((isOpen_analyticAt ℝ f).sdiff isClosed_closure)).mono ?_
    rintro v ⟨u, hu, hv⟩
    exact ⟨u, hGU hu, hv⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In a trivial space, `f` would vanish near a point of `G`.
    refine IsMeagre.empty.mono ?_
    rintro v ⟨u, hu, hv⟩
    refine (h0 u hu (Eventually.of_forall fun x ↦ ?_)).elim
    simpa [Subsingleton.elim x u] using hv.self_of_nhds
  -- Off the hyperplane `ℓ = 0`, which is nowhere dense, the singular directions are meagre.
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, -, hℓv₁⟩ := exists_dual_vector ℝ v₁ (norm_ne_zero_iff.2 hv₁)
  have hker : IsNowhereDense {v : E | ℓ v = 0} := by
    -- `ℓ ≠ 0` since `ℓ v₁ = ‖v₁‖ ≠ 0`, so `ℓ` is nonzero on a dense set.
    have hd : Dense {v : E | ∀ _ : Unit, ℓ v ≠ 0} :=
      ContinuousLinearMap.dense_setOf_forall_apply_ne_zero (f := fun _ : Unit ↦ ℓ)
        fun _ h ↦ hv₁ (norm_eq_zero.1 (by simpa [h] using hℓv₁.symm))
    exact (isClosed_eq ℓ.continuous continuous_const).isNowhereDense_iff.2
      (interior_eq_empty_iff_dense_compl.2 (hd.mono fun _ hv ↦ by exact hv ()))
  refine (hker.isMeagre.union (isMeagre_setOf_ne_zero_and_exists hf hG h0 ℓ)).mono fun v hv ↦ ?_
  by_cases hℓ : ℓ v = 0
  exacts [.inl hℓ, .inr ⟨hℓ, hv⟩]

/-- **Łojasiewicz's Lemma 3**, for a connected domain. Let `f` be analytic on a neighbourhood of
each point of a preconnected subset `G` of a finite-dimensional real normed space, and not
identically zero on `G`. Then the directions `v` that are singular for `f` at some point `u ∈ G`
form a meagre set. -/
theorem isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero_of_isPreconnected
    (hf : AnalyticOnNhd ℝ f G) (hG : IsPreconnected G) (hne : ∃ x ∈ G, f x ≠ 0) :
    IsMeagre {v : E | ∃ u ∈ G, ∀ᶠ ξ in 𝓝 (0 : ℝ), f (u + ξ • v) = 0} := by
  refine hf.isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero fun x hx hx0 ↦ ?_
  obtain ⟨y, hy, hfy⟩ := hne
  exact hfy (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hG hx hx0 hy)

end AnalyticOnNhd

namespace TauCeti

variable [FiniteDimensional ℝ E]

/-- **Łojasiewicz's Lemma 4.** For countably many functions `f i`, each analytic near every point
of a set `G i` and vanishing near no point of it, the directions that are nonsingular for every
`f i` at every point of `G i` form a residual set. -/
theorem setOf_forall_forall_not_eventually_apply_add_smul_eq_zero_mem_residual {ι : Type*}
    [Countable ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {f : ∀ i, E → F i} {G : ι → Set E} (hf : ∀ i, AnalyticOnNhd ℝ (f i) (G i))
    (h0 : ∀ i, ∀ x ∈ G i, ¬ f i =ᶠ[𝓝 x] 0) :
    {v : E | ∀ i, ∀ u ∈ G i, ¬ ∀ᶠ ξ in 𝓝 (0 : ℝ), f i (u + ξ • v) = 0} ∈ residual E := by
  have h : (⋃ i, {v : E | ∃ u ∈ G i, ∀ᶠ ξ in 𝓝 (0 : ℝ), f i (u + ξ • v) = 0})ᶜ ∈ residual E :=
    isMeagre_iUnion fun i ↦
      (hf i).isMeagre_setOf_exists_eventually_apply_add_smul_eq_zero (h0 i)
  convert h using 1
  ext v
  simp

/-- **Łojasiewicz's Lemma 4**, density form. For countably many functions `f i`, each analytic near
every point of a set `G i` and vanishing near no point of it, the directions that are nonsingular
for every `f i` at every point of `G i` are dense. -/
theorem dense_setOf_forall_forall_not_eventually_apply_add_smul_eq_zero {ι : Type*} [Countable ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {f : ∀ i, E → F i} {G : ι → Set E} (hf : ∀ i, AnalyticOnNhd ℝ (f i) (G i))
    (h0 : ∀ i, ∀ x ∈ G i, ¬ f i =ᶠ[𝓝 x] 0) :
    Dense {v : E | ∀ i, ∀ u ∈ G i, ¬ ∀ᶠ ξ in 𝓝 (0 : ℝ), f i (u + ξ • v) = 0} :=
  dense_of_mem_residual
    (setOf_forall_forall_not_eventually_apply_add_smul_eq_zero_mem_residual hf h0)

end TauCeti

end Meagre
