/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.Meromorphic.ZeroFree
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.HalfPlaneIdentity
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.Analysis.Meromorphic.Order

/-!
# Zero-free half-planes from Mellin integrals

Let `G` be analytic on a right half-plane and decay along vertical lines, and let
`h = mellinInv σ₁ G` be its Mellin inverse on a line `re s = σ₁`. Moving the line to the right
shows that `h` decays at `+∞`; if moreover `h(x) = O(x^{-θ})` as `x → 0+` with `θ < σ₁`, the Mellin
transform of `h` converges on the strip `θ < re s < σ₂`, and by Mellin inversion
(`TauCeti.mellin_mellinInv_eq`) it agrees with `G` on the line `re s = σ₁`. The identity theorem
then continues `G` holomorphically to `θ < re s`.

Applied to `G = W / L` with `W` analytic and nonzero, this continues `1 / L` and so excludes zeros
of `L` right of `θ`. The continuation principle for families of `L`-functions, which applies this
to a Mellin integral with a Gaussian factor, is in
`TauCeti.NumberTheory.LFunctions.ContinuationPrinciple`.

## Main results

* `TauCeti.exists_analyticOnNhd_eqOn_of_mellinInv_isBigO`: holomorphic continuation of `G` to
  `θ < re s` from the bound `mellinInv σ₁ G x = O(x^{-θ})` as `x → 0+`.
* `TauCeti.zeroFreeRightOf_of_mellinInv_isBigO`: the resulting zero-free half-plane for `L` when
  `L * G` is analytic and nonzero.

## References

* OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane `Re(s) > 7/8`*, preprint of
  30 September 2026, Proposition 2.1, whose proof this file follows.
* B. Liu, *Improved zero-free half-planes for the quasi-Riemann hypothesis*, arXiv:2610.12234,
  Proposition 3.1.
-/

public section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology Real

namespace TauCeti

/-- **Holomorphic continuation from the growth of a Mellin inverse.** Let `G` be analytic on
`α < re s`, and dominated on the closed strip `σ₁ ≤ re s ≤ σ₂` by an integrable function `φ` of
`im s` tending to `0` at infinity, where `α < σ₁ < σ₂`. If the Mellin inverse of `G` on the line
`re s = σ₁` is `O(x^{-θ})` as `x → 0+`, then `G` continues holomorphically to `θ < re s`: some
function analytic on `θ < re s` agrees with `G` on `max α θ < re s`.

When `θ < σ₁` the continuation is, on `θ < re s < σ₂`, the Mellin transform of the Mellin inverse
of `G`; when `σ₁ ≤ θ` it is `G` itself. -/
theorem exists_analyticOnNhd_eqOn_of_mellinInv_isBigO {G : ℂ → ℂ} {φ : ℝ → ℝ}
    {α θ σ₁ σ₂ : ℝ} (hα : α < σ₁) (hσ : σ₁ < σ₂)
    (hG : ∀ s : ℂ, α < s.re → AnalyticAt ℂ G s)
    (hφ : Integrable φ) (hφ0 : Tendsto φ (cocompact ℝ) (𝓝 0))
    (hGφ : ∀ s : ℂ, s.re ∈ Icc σ₁ σ₂ → ‖G s‖ ≤ φ s.im)
    (hO : mellinInv σ₁ G =O[𝓝[>] 0] fun x ↦ x ^ (-θ)) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q {s | θ < s.re} ∧ EqOn G Q {s | max α θ < s.re} := by
  rcases le_or_gt σ₁ θ with hθ | hθ
  · exact ⟨G, fun s hs ↦ hG s (hα.trans_le (hθ.trans hs.le)), fun _ _ ↦ rfl⟩
  set h : ℝ → ℂ := mellinInv σ₁ G
  have hGs : ∀ s : ℂ, s.re ∈ Icc σ₁ σ₂ → AnalyticAt ℂ G s := fun s hs ↦ hG s (hα.trans_le hs.1)
  have hcont {σ : ℝ} (hσ' : σ ∈ Icc σ₁ σ₂) (s : ℂ) (hs : s.re = σ) : ContinuousAt G s :=
    (hGs s (hs ▸ hσ')).continuousAt
  have hvert {σ : ℝ} (hσ' : σ ∈ Icc σ₁ σ₂) : VerticalIntegrable G σ :=
    verticalIntegrable_of_norm_le (hcont hσ') hφ fun s hs ↦ hGφ s (hs ▸ hσ')
  -- Moving the line to `σ₂` and applying Riemann–Lebesgue there gives decay `x^{-σ₂}` at `∞`.
  have hB : Tendsto (fun T ↦ max (φ T) (φ (-T))) atTop (𝓝 0) := by
    simpa using (hφ0.mono_left atTop_le_cocompact).max
      (hφ0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact))
  have htop : h =O[atTop] fun x ↦ x ^ (-σ₂) := by
    refine (mellinInv_isLittleO_atTop G σ₂).isBigO.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with x hx
    simpa using mellinInv_eq_mellinInv_add_sum_residue_of_norm_le (S := ∅) hσ.le hx.le
      (fun z hz _ ↦ hGs z hz) (by simp) (by simp) (hvert ⟨le_rfl, hσ.le⟩)
      (hvert ⟨hσ.le, le_rfl⟩) hB (Eventually.of_forall fun T u hu ↦
        ⟨(hGφ _ (by simpa using hu)).trans (by simp), (hGφ _ (by simpa using hu)).trans (by simp)⟩)
  have hloc : LocallyIntegrableOn h (Ioi 0) :=
    (continuousOn_mellinInv (hvert ⟨le_rfl, hσ.le⟩)).locallyIntegrableOn measurableSet_Ioi
  have hdiff (s : ℂ) (h1 : θ < s.re) (h2 : s.re < σ₂) : AnalyticAt ℂ (mellin h) s :=
    DifferentiableOn.analyticAt (s := {z : ℂ | θ < z.re ∧ z.re < σ₂})
      (fun z hz ↦ (mellin_differentiableAt_of_isBigO_rpow hloc htop hz.2 hO
        hz.1).differentiableWithinAt)
      (((isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_re continuous_const)).mem_nhds ⟨h1, h2⟩)
  -- On the line `re s = σ₁`, the Mellin transform of `h` is `G`.
  have hline (t : ℝ) : mellin h (σ₁ + t * I) = G (σ₁ + t * I) :=
    mellin_mellinInv_eq (by simp) (hvert ⟨le_rfl, hσ.le⟩)
      (continuous_add_mul_I (hcont ⟨le_rfl, hσ.le⟩)).continuousAt
      (mellinConvergent_of_isBigO_rpow hloc htop (by simpa using hσ) hO (by simpa using hθ))
  -- The identity theorem on the strip `max α θ < re s < σ₂` through the point `σ₁`.
  set V : Set ℂ := {s | max α θ < s.re} ∩ {s | s.re < σ₂}
  have hV : IsPreconnected V := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
    |>.isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (σ₁ : ℂ), mellin h z = G z := by
    have hT : Tendsto (fun t : ℝ ↦ (σ₁ : ℂ) + t * I) (𝓝[≠] 0) (𝓝[≠] (σ₁ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((Continuous.tendsto' (by fun_prop) 0 _ (by simp))).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa [Complex.ext_iff] using ht
    exact hT.frequently (Frequently.of_forall hline)
  have heq : EqOn (mellin h) G V :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun s hs ↦ hdiff s ((le_max_right _ _).trans_lt hs.1) hs.2)
      (fun s hs ↦ hG s ((le_max_left _ _).trans_lt hs.1)) hV
      ⟨by simpa using max_lt hα hθ, by simpa using hσ⟩ hfreq
  exact exists_analyticOnNhd_glue ((max_lt hα hθ).trans hσ) hdiff hG fun s h1 h2 ↦ heq ⟨h1, h2⟩

/-- **Zero-free half-planes from the growth of a Mellin inverse.** Let `L` be meromorphic on
`θ < re s`, and let `G` be analytic on `α < re s` with `L * G = W` there, where `W` is analytic
and nonzero on `θ < re s`: so `G` is `W / L` away from the zeros of `L`. Suppose `G` is dominated
on the closed strip `σ₁ ≤ re s ≤ σ₂`, with `α < σ₁ < σ₂`, by an integrable function `φ` of `im s`
tending to `0` at infinity, and the Mellin inverse of `G` on the line `re s = σ₁` is
`O(x^{-θ})` as `x → 0+`. Then `L` is zero-free right of `θ`. -/
theorem zeroFreeRightOf_of_mellinInv_isBigO {L G W : ℂ → ℂ} {φ : ℝ → ℝ} {α θ σ₁ σ₂ : ℝ}
    (hα : α < σ₁) (hσ : σ₁ < σ₂)
    (hL : ∀ s : ℂ, θ < s.re → MeromorphicAt L s)
    (hG : ∀ s : ℂ, α < s.re → AnalyticAt ℂ G s)
    (hW : ∀ s : ℂ, θ < s.re → AnalyticAt ℂ W s) (hW0 : ∀ s : ℂ, θ < s.re → W s ≠ 0)
    (hLGW : ∀ s : ℂ, α < s.re → L s * G s = W s)
    (hφ : Integrable φ) (hφ0 : Tendsto φ (cocompact ℝ) (𝓝 0))
    (hGφ : ∀ s : ℂ, s.re ∈ Icc σ₁ σ₂ → ‖G s‖ ≤ φ s.im)
    (hO : mellinInv σ₁ G =O[𝓝[>] 0] fun x ↦ x ^ (-θ)) :
    ZeroFreeRightOf θ L := by
  obtain ⟨Q, hQ, hGQ⟩ := exists_analyticOnNhd_eqOn_of_mellinInv_isBigO hα hσ hG hφ hφ0 hGφ hO
  -- `L * Q = W` right of `max α θ`, hence near every point of the half-plane `θ < re s`.
  have hp : max α θ < (((max α θ + 1 : ℝ)) : ℂ).re := by simp
  have hLQ : L * Q =ᶠ[𝓝[≠] (((max α θ + 1 : ℝ)) : ℂ)] W :=
    (eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hp) fun w hw ↦ by
      simp only [Pi.mul_apply]
      rw [← hGQ hw, hLGW w ((le_max_left _ _).trans_lt hw)]).filter_mono nhdsWithin_le_nhds
  have hLQm : MeromorphicOn (L * Q) {z : ℂ | θ < z.re} :=
    fun z hz ↦ (hL z hz).mul (hQ z hz).meromorphicAt
  rw [zeroFreeRightOf_iff]
  intro s hs
  exact (hL s hs).meromorphicOrderAt_nonpos_of_mul_eventuallyEq (hQ s hs) (hW s hs) (hW0 s hs)
    (hLQm.eventuallyEq_of_isPreconnected (fun z hz ↦ (hW z hz).meromorphicAt)
      (convex_halfSpace_re_gt θ).isPreconnected ((le_max_right _ _).trans_lt hp) hs hLQ)

end TauCeti
