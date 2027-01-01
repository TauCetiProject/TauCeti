/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.LimitIntersection
public import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Positivity of limit zero charges

The limit zero charges of a section zero-charge limit `s` with support `Z` satisfy the vacuum,
homotopy, degree and additivity laws of a positive cohomology assignment. Positivity is a further
property of the sections. This file proves it on `C¹` pseudoholomorphic discs in almost complex
manifolds of real dimension at most four, when the zero sets of the sections `s k` consist of
pseudoholomorphic discs, converge to `Z` in the sense of Kuratowski, and are met positively by
pseudoholomorphic discs.

A pseudoholomorphic disc `σ` meeting `Z` could a priori miss the zeros of every `s k`, and then its
limit charge would be `0`. This is excluded by `TauCeti.eventually_exists_mem_of_isKuratowskiLimit`.
So for large `k` the restriction of `σ` to a slightly smaller disc meets the zeros of `s k`, and the
limit charge of `σ` is the positive zero charge of this restriction.

## Main results

* `TauCeti.IsSectionZeroChargeLimit.limitSectionZeroCharge_pos`: positivity of the limit zero
  charge.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Bundle Filter Metric Module Set Topology
open Complex.UnitDisc (exists_forall_norm_lt_of_isCompact isOpen_setOf_norm_lt)
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc ContDiff Manifold

namespace TauCeti

/-- If `σ` sends only points of norm less than `ρ₀ < ρ` into `Z`, then eventually the zeros of `s k`
on the disc `σ` cut off at radius `ρ` have norm less than `ρ₀`. -/
private theorem IsSectionZeroChargeLimit.eventually_norm_lt_of_snd_eq_zero {Y ι : Type*}
    [TopologicalSpace Y] {L : Y → Type*} [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] [∀ y, IsTopologicalAddGroup (L y)] [∀ y, ContinuousSMul ℂ (L y)]
    {l : Filter ι} {s : ι → C(Y, TotalSpace ℂ L)} {Z : Set Y} (h : IsSectionZeroChargeLimit l s Z)
    {σ : C(𝔻, Y)} {ρ₀ ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hρ₀ : ρ₀ < ρ)
    (hσ : ∀ z, σ z ∈ Z → ‖(z : ℂ)‖ < ρ₀) :
    ∀ᶠ k in l, ∀ z, (s k (σ (discRetraction ρ hρ hρ₁ z))).snd = 0 → ‖(z : ℂ)‖ < ρ₀ := by
  have hdisj : Disjoint (σ '' ({z | ‖(z : ℂ)‖ ≤ ρ} \ {z | ‖(z : ℂ)‖ < ρ₀})) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hwZ
    exact hw.2 (hσ w hwZ)
  filter_upwards [h.eventually_ne_zero (((Complex.UnitDisc.isCompact_setOf_norm_le hρ₁).diff
    (isOpen_setOf_norm_lt ρ₀)).image σ.continuous) hdisj] with k hk z hz
  by_contra hzρ
  refine hk _ (mem_image_of_mem σ ⟨norm_coe_discRetraction_apply_le z, fun hz' ↦ hzρ ?_⟩) hz
  exact (discRetraction_apply_eq_and_norm_lt hz' hρ₀.le).2

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X}
  {L : X → Type*} [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
  [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] [∀ y, IsTopologicalAddGroup (L y)] [∀ y, ContinuousSMul ℂ (L y)]

/-- **Positivity of the limit zero charge on pseudoholomorphic discs.** Let `s` be a section
zero-charge limit with support `Z` on an almost complex manifold `X` of real dimension at most four.
Suppose that the zero sets of the sections `s k` consist of pseudoholomorphic discs and converge to
`Z` in the sense of Kuratowski, and that `s k` has positive zero charge on every `C¹`
pseudoholomorphic disc that meets its zeros in a nonempty compact set. Then the limit zero charge is
positive on every `C¹` pseudoholomorphic disc that meets `Z` in a nonempty compact set. No bound on
the area of the zero sets is assumed. -/
theorem IsSectionZeroChargeLimit.limitSectionZeroCharge_pos [T2Space X] [SigmaCompactSpace X]
    (hE : finrank ℝ E ≤ 4) {ι : Type*} {l : Filter ι} [l.NeBot] {s : ι → C(X, TotalSpace ℂ L)}
    {Z : Set X} (h : IsSectionZeroChargeLimit l s Z)
    (hZ : IsKuratowskiLimit l (fun k ↦ {y | (s k y).snd = 0}) Z)
    (hC : ∀ᶠ k in l, HasPseudoholomorphicDiscs J {y | (s k y).snd = 0})
    (hpos : ∀ᶠ k in l, ∀ (τ : C(𝔻, X)) (v : ℂ → X), IsCompact {z | (s k (τ z)).snd = 0} →
      (∀ z : 𝔻, v z = τ z) → ContMDiffOn 𝓘(ℝ, ℂ) I 1 v (ball 0 1) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J v (ball 0 1) →
      (∃ z, (s k (τ z)).snd = 0) → 0 < (s k).sectionZeroCharge τ)
    {σ : C(𝔻, X)} (hσ : IsCompact (σ ⁻¹' Z)) {u : ℂ → X} (hu : ∀ z : 𝔻, u z = σ z)
    (huC : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 1))
    (hJu : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    (hmeet : ∃ z, σ z ∈ Z) : 0 < limitSectionZeroCharge l s Z σ := by
  obtain ⟨ρ₀, ρ, hρ₀, hρ₀ρ, hρ₁, hσρ₀⟩ := exists_forall_norm_lt_of_isCompact hσ
  have hρ : 0 < ρ := hρ₀.trans_lt hρ₀ρ
  have hσ' (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ρ₀) (hzZ : u z ∈ Z) : ‖z‖ < ρ₀ := by
    have hz1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).trans_lt (hρ₀ρ.trans hρ₁)
    exact hσρ₀ (.mk z hz1) (by simpa [← hu] using hzZ)
  obtain ⟨z₁, hz₁⟩ := hmeet
  have hev := eventually_exists_mem_of_isKuratowskiLimit hE hZ
    (hC.mono fun k hk ↦ ⟨(s k).continuous.isClosed_setOf_snd_eq_zero (𝕜 := ℂ), hk⟩)
    isOpen_ball huC hJu (isCompact_closedBall 0 ρ₀) (closedBall_subset_ball (hρ₀ρ.trans hρ₁))
    ⟨z₁, mem_closedBall_zero_iff.2 (hσρ₀ z₁ hz₁).le, by rwa [hu]⟩
    fun z hz hzZ ↦ ball_subset_interior_closedBall (mem_ball_zero_iff.2 (hσ' z hz hzZ))
  have hK := h.eventually_norm_lt_of_snd_eq_zero hρ.le hρ₁ hρ₀ρ hσρ₀
  obtain ⟨k, hk, hkpos, hkZ, z, hz, hzk⟩ :=
    ((h.eventually_sectionZeroCharge_eq_limitSectionZeroCharge hρ.le hρ₁ hρ₀ρ hσρ₀).and
      (hpos.and (hK.and hev))).exists
  rw [← hk, (s k).sectionZeroCharge_comp_discRetraction_eq_comp_subdisc hρ hρ₁ hρ₀ρ hkZ]
  set θ := subdisc 0 ρ (by simpa using hρ₁.le) hρ with hθ
  have hθ' (w : 𝔻) : ‖(θ w : ℂ)‖ = ρ * ‖(w : ℂ)‖ := by simp [hθ, abs_of_pos hρ]
  have hsub : ball ((0 : ℂ)) ρ ⊆ ball 0 1 := ball_subset_ball hρ₁.le
  refine hkpos _ (fun w ↦ u (0 + ρ * w)) ?_ (fun w ↦ ?_) ?_ (hJu.comp_add_mul hρ hsub) ?_
  · refine (Complex.UnitDisc.isCompact_setOf_norm_le ((div_lt_one hρ).2 hρ₀ρ)).of_isClosed_subset
      (((s k).continuous.isClosed_setOf_snd_eq_zero (𝕜 := ℂ)).preimage (σ.comp θ).continuous)
      fun w hw ↦ ?_
    have hw1 : ‖(θ w : ℂ)‖ ≤ ρ := (hθ' w).trans_le (mul_le_of_le_one_right hρ.le w.norm_lt_one.le)
    have hw2 : ‖(θ w : ℂ)‖ < ρ₀ := hkZ (θ w) (by
      rw [discRetraction_apply_of_norm_le hw1]; exact hw)
    rw [hθ'] at hw2
    exact (le_div_iff₀' hρ).2 hw2.le
  · rw [ContinuousMap.comp_apply, ← hu, coe_subdisc_apply]
  · refine huC.comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun w hw ↦ hsub ?_
    rw [mem_ball_zero_iff] at hw ⊢
    simpa [abs_of_pos hρ] using mul_lt_mul_of_pos_left hw hρ
  · have hz' := mem_closedBall_zero_iff.1 hz
    refine ⟨.mk (z / ρ) (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]
      exact hz'.trans_lt hρ₀ρ), ?_⟩
    have e : ((θ (.mk (z / ρ) (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]
      exact hz'.trans_lt hρ₀ρ)) : 𝔻) : ℂ) = z := by
      simp [hθ, mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 hρ.ne')]
    rw [ContinuousMap.comp_apply, ← hu, e]
    exact hzk

end TauCeti
