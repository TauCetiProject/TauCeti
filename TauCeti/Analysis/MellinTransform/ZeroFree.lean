/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.Meromorphic.ZeroFree
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.LineShift
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.Analysis.Meromorphic.Order

/-!
# Zero-free half-planes from Mellin integrals: the continuation principle

Let `G` be analytic on a right half-plane and decay along vertical lines, and let
`h = mellinInv σ₁ G` be its Mellin inverse on a line `re s = σ₁`. Moving the line to the right
shows that `h` decays at `+∞`; if moreover `h(x) = O(x^{-θ})` as `x → 0+` with `θ < σ₁`, the Mellin
transform of `h` converges on the strip `θ < re s < σ₂`, and by Mellin inversion
(`TauCeti.mellin_mellinInv_eq`) it agrees with `G` on the line `re s = σ₁`. The identity theorem
then continues `G` holomorphically to `θ < re s`.

Applied to `G = W / L` with `W` analytic and nonzero, this continues `1 / L` and so excludes zeros
of `L` right of `θ`. For a family of `L`-functions this is the *continuation principle*: suppose
an average `J η` attached to each member has a direct bound `O(Z^{θ + c})`, and is close, up to
`O(Z^{β* + c - σ})` with `σ > 0`, to a Mellin integral whose integrand carries
`exp ((s - 5/6)²) H η / (L η D η)`. Here `β*` is the zero abscissa of the family
(`TauCeti.zeroAbscissa`). Then `β* ≤ θ`: otherwise a zero of some member just left of `β*` would
lie in a half-plane where the two estimates continue `1 / (L η D η)`. The exponents `θ`, `c`, `σ`
are fixed before the member, while the implied constants and the auxiliary factors may depend on
it. This is how a direct estimate for an average over a family of `L`-functions yields a
zero-free half-plane for the whole family.

## Main results

* `TauCeti.exists_analyticOnNhd_eqOn_of_mellinInv_isBigO`: holomorphic continuation of `G` to
  `θ < re s` from the bound `mellinInv σ₁ G x = O(x^{-θ})` as `x → 0+`.
* `TauCeti.zeroFreeRightOf_of_mellinInv_isBigO`: the resulting zero-free half-plane for `L` when
  `L * G` is analytic and nonzero.
* `TauCeti.zeroAbscissa_le_of_isBigO`: the continuation principle for a family.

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

/-- A function analytic at every point of the vertical line `re s = σ` is continuous along it. -/
private theorem continuous_add_mul_I {G : ℂ → ℂ} {σ : ℝ}
    (hG : ∀ s : ℂ, s.re = σ → AnalyticAt ℂ G s) : Continuous fun t : ℝ ↦ G (σ + t * I) :=
  continuous_iff_continuousAt.2 fun t ↦ (hG _ (by simp)).continuousAt.comp (by fun_prop)

/-- A function analytic on the vertical line `re s = σ` and dominated there by an integrable
function of `im s` is integrable on that line. -/
private theorem verticalIntegrable_of_norm_le {G : ℂ → ℂ} {φ : ℝ → ℝ} {σ : ℝ}
    (hG : ∀ s : ℂ, s.re = σ → AnalyticAt ℂ G s) (hφ : Integrable φ)
    (hGφ : ∀ s : ℂ, s.re = σ → ‖G s‖ ≤ φ s.im) : VerticalIntegrable G σ :=
  hφ.mono' (continuous_add_mul_I hG).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by simpa using hGφ (σ + t * I) (by simp))

/-- Under a bound `‖G s‖ ≤ φ (im s)` on the closed strip `σ₁ ≤ re s ≤ σ₂` by an integrable `φ`
tending to `0` at infinity, with `G` analytic on the strip, the Mellin inverses of `G` on the two
boundary lines agree on `(0, ∞)`. -/
private theorem mellinInv_eq_of_norm_le {G : ℂ → ℂ} {φ : ℝ → ℝ} {σ₁ σ₂ x : ℝ} (hσ : σ₁ ≤ σ₂)
    (hx : 0 < x) (hG : ∀ s : ℂ, s.re ∈ Icc σ₁ σ₂ → AnalyticAt ℂ G s)
    (hφ : Integrable φ) (hφ0 : Tendsto φ (cocompact ℝ) (𝓝 0))
    (hGφ : ∀ s : ℂ, s.re ∈ Icc σ₁ σ₂ → ‖G s‖ ≤ φ s.im) :
    mellinInv σ₁ G x = mellinInv σ₂ G x := by
  have hvert {σ : ℝ} (hσ' : σ ∈ Icc σ₁ σ₂) : VerticalIntegrable G σ :=
    verticalIntegrable_of_norm_le (fun s hs ↦ hG s (hs ▸ hσ')) hφ fun s hs ↦ hGφ s (hs ▸ hσ')
  have hdecay : Tendsto (fun q : ℝ × ℝ ↦ G (q.2 + q.1 * I)) (cocompact ℝ ×ˢ 𝓟 (Icc σ₁ σ₂))
      (𝓝 0) :=
    squeeze_zero_norm' (mem_prod_principal.mpr (univ_mem' fun T u hu ↦ by
      simpa using hGφ (u + T * I) (by simpa using hu))) (hφ0.comp tendsto_fst)
  have := mellinInv_eq_sum_residue_add hσ hx ∅ (by simp)
    (fun z hz ↦ (hG z hz.1).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hG z ⟨hz.1.1.le, hz.1.2.le⟩).differentiableAt.differentiableWithinAt)
    (by simp) (hvert ⟨hσ, le_rfl⟩) (hvert ⟨le_rfl, hσ⟩) hdecay
  simpa using this.symm

/-- Gluing two analytic functions along a vertical strip where they agree: if `Q` is analytic on
`θ < re s < σ₂`, `G` is analytic on `α < re s`, and they agree on `max α θ < re s < σ₂` with
`max α θ < σ₂`, then `Q` on `re s < σ₂` and `G` elsewhere define a function analytic on
`θ < re s` that agrees with `G` on `max α θ < re s`. -/
private theorem exists_analyticOnNhd_glue {Q G : ℂ → ℂ} {α θ σ₂ : ℝ} (hασ : max α θ < σ₂)
    (hQ : ∀ s : ℂ, θ < s.re → s.re < σ₂ → AnalyticAt ℂ Q s)
    (hG : ∀ s : ℂ, α < s.re → AnalyticAt ℂ G s)
    (hQG : ∀ s : ℂ, max α θ < s.re → s.re < σ₂ → Q s = G s) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P {s | θ < s.re} ∧ EqOn G P {s | max α θ < s.re} := by
  classical
  refine ⟨fun s ↦ if s.re < σ₂ then Q s else G s, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases lt_or_ge s.re σ₂ with h2 | h2
    · refine (hQ s hs h2).congr ?_
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h2] with z hz
      simp [hz]
    · have hlt : max α θ < s.re := hασ.trans_le h2
      refine (hG s ((le_max_left _ _).trans_lt hlt)).congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hlt] with z hz
      split_ifs with hz2
      · exact (hQG z hz hz2).symm
      · rfl
  · dsimp only
    split_ifs with h2
    · exact (hQG s hs h2).symm
    · rfl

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
  have hGline : ∀ s : ℂ, s.re = σ₁ → AnalyticAt ℂ G s := fun s hs ↦ hGs s ⟨hs.ge, hs.le.trans hσ.le⟩
  have hvert : VerticalIntegrable G σ₁ :=
    verticalIntegrable_of_norm_le hGline hφ fun s hs ↦ hGφ s ⟨hs.ge, hs.le.trans hσ.le⟩
  -- Moving the line to `σ₂` and applying Riemann–Lebesgue there gives decay `x^{-σ₂}` at `∞`.
  have htop : h =O[atTop] fun x ↦ x ^ (-σ₂) :=
    (mellinInv_isLittleO_atTop G σ₂).isBigO.congr'
      ((eventually_gt_atTop 0).mono fun x hx ↦
        (mellinInv_eq_of_norm_le hσ.le hx hGs hφ hφ0 hGφ).symm) EventuallyEq.rfl
  have hloc : LocallyIntegrableOn h (Ioi 0) :=
    (continuousOn_mellinInv hvert).locallyIntegrableOn measurableSet_Ioi
  have hdiff (s : ℂ) (h1 : θ < s.re) (h2 : s.re < σ₂) : AnalyticAt ℂ (mellin h) s :=
    DifferentiableOn.analyticAt (s := {z : ℂ | θ < z.re ∧ z.re < σ₂})
      (fun z hz ↦ (mellin_differentiableAt_of_isBigO_rpow hloc htop hz.2 hO
        hz.1).differentiableWithinAt)
      (((isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_re continuous_const)).mem_nhds ⟨h1, h2⟩)
  -- On the line `re s = σ₁`, the Mellin transform of `h` is `G`.
  have hline (t : ℝ) : mellin h (σ₁ + t * I) = G (σ₁ + t * I) :=
    mellin_mellinInv_eq (by simp) hvert (continuous_add_mul_I hGline).continuousAt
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

/-- If `L * Q` agrees on a punctured neighbourhood of `s` with a function analytic and nonzero at
`s`, where `L` is meromorphic and `Q` analytic at `s`, then `L` has no zero at `s`. -/
private theorem meromorphicOrderAt_nonpos_of_mul_eventuallyEq {L Q W : ℂ → ℂ} {s : ℂ}
    (hL : MeromorphicAt L s) (hQ : AnalyticAt ℂ Q s) (hW : AnalyticAt ℂ W s) (hW0 : W s ≠ 0)
    (hLQ : L * Q =ᶠ[𝓝[≠] s] W) : meromorphicOrderAt L s ≤ 0 := by
  have h0 : meromorphicOrderAt (L * Q) s = 0 := by
    rw [meromorphicOrderAt_congr hLQ]
    exact le_antisymm (hW.meromorphicOrderAt_nonpos_iff.2 hW0) hW.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_mul hL hQ.meromorphicAt] at h0
  by_contra hpos
  have := add_pos_of_pos_of_nonneg (not_le.1 hpos) hQ.meromorphicOrderAt_nonneg
  rw [h0] at this
  exact lt_irrefl _ this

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
  exact meromorphicOrderAt_nonpos_of_mul_eventuallyEq (hL s hs) (hQ s hs) (hW s hs) (hW0 s hs)
    (hLQm.eventuallyEq_of_isPreconnected (fun z hz ↦ (hW z hz).meromorphicAt)
      (convex_halfSpace_re_gt θ).isPreconnected ((le_max_right _ _).trans_lt hp) hs hLQ)

/-- On the strip `2 ≤ re s ≤ 3`, the Gaussian factor `exp ((s - 5/6)²)` is bounded by
`exp ((13/6)² - (im s)²)`. -/
private theorem norm_cexp_sq_le {s : ℂ} (hs : s.re ∈ Icc (2 : ℝ) 3) :
    ‖cexp ((s - 5 / 6) ^ 2)‖ ≤ Real.exp ((13 / 6) ^ 2 - s.im ^ 2) := by
  rw [norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : ((s - 5 / 6) ^ 2).re = (s.re - 5 / 6) ^ 2 - s.im ^ 2 := by
    simp [sq]
  rw [this]
  nlinarith [hs.1, hs.2]

/-- The Gaussian profile `t ↦ exp (a - t²) K` is integrable and tends to `0` at infinity. -/
private theorem integrable_and_tendsto_exp_sub_sq_mul (a K : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (a - t ^ 2) * K) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (a - t ^ 2) * K) (cocompact ℝ) (𝓝 0) := by
  have he (t : ℝ) : Real.exp (a - t ^ 2) * K = Real.exp a * K * Real.exp (-1 * t ^ 2) := by
    rw [neg_one_mul, Real.exp_sub, Real.exp_neg]
    ring
  simp_rw [he]
  refine ⟨(integrable_exp_neg_mul_sq one_pos).const_mul _, ?_⟩
  simpa using (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact one_pos 0).const_mul
    (Real.exp a * K)

/-- **The continuation principle.** Let `L : ι → ℂ → ℂ` be a family each of whose members is
meromorphic on `θ < re s` and analytic and nonzero on `1 < re s`, where `1/2 ≤ θ`. For each `η`
let `D η` and `H η` be analytic and nonzero on `θ < re s`, with `H η / (L η * D η)` bounded on
`2 ≤ re s`, and put

`f η Z = (2πi)⁻¹ ∫_{re s = 2} Z^{s + c} exp ((s - 5/6)²) H η s / (L η s * D η s) ds`.

If, for each `η`, some function `J η` satisfies `J η Z = O(Z^{θ + c})` and
`J η Z - f η Z = O(Z^{β* + c - σ})` as `Z → ∞`, where `β*` is the zero abscissa of the family and
`σ > 0`, then `β* ≤ θ`, so every member is zero-free right of `θ`.

Only `c`, `θ` and `σ` are fixed in advance; the implied constants, `D`, `H` and `J` may depend on
`η`. With `θ = σ₀ + ω`, this says that when `σ₀ < β*` no such data exist with
`0 < ω < β* - σ₀`. The hypotheses on `H` and `D` hold when `D η` is analytic and nonzero on
`0 < re s`, `1 / (L η * D η)` is bounded on `2 ≤ re s`, and `H η` is analytic with
`‖H η s - 1‖ ≤ 1/2` on `σ₀ < re s`. -/
theorem zeroAbscissa_le_of_isBigO {ι : Type*} {L D H : ι → ℂ → ℂ} {J : ι → ℝ → ℂ}
    {θ c σ : ℝ} (hθ : 1 / 2 ≤ θ) (hσ : 0 < σ)
    (hLm : ∀ η s, θ < s.re → MeromorphicAt (L η) s)
    (hL : ∀ η s, 1 < s.re → AnalyticAt ℂ (L η) s) (hL0 : ∀ η s, 1 < s.re → L η s ≠ 0)
    (hD : ∀ η s, θ < s.re → AnalyticAt ℂ (D η) s) (hD0 : ∀ η s, θ < s.re → D η s ≠ 0)
    (hH : ∀ η s, θ < s.re → AnalyticAt ℂ (H η) s) (hH0 : ∀ η s, θ < s.re → H η s ≠ 0)
    (hbdd : ∀ η, ∃ K, ∀ s : ℂ, 2 ≤ s.re → ‖H η s / (L η s * D η s)‖ ≤ K)
    (hJ : ∀ η, J η =O[atTop] fun Z ↦ Z ^ (θ + c))
    (hJf : ∀ η, (fun Z : ℝ ↦ J η Z - (2 * π)⁻¹ * ∫ t : ℝ, (Z : ℂ) ^ ((2 : ℂ) + t * I + c) *
        (cexp ((2 + t * I - 5 / 6) ^ 2) * H η (2 + t * I) / (L η (2 + t * I) * D η (2 + t * I))))
      =O[atTop] fun Z ↦ Z ^ (zeroAbscissa L + c - σ)) :
    zeroAbscissa L ≤ θ := by
  rcases le_or_gt 1 θ with h1 | h1
  · exact (zeroAbscissa_le (by norm_num) fun η ↦
      (zeroFreeRightOf_iff_of_analyticAt (hL η)).2 (hL0 η)).trans h1
  set θ' := max θ (zeroAbscissa L - σ)
  suffices h : ∀ η, ZeroFreeRightOf θ' (L η) by
    rcases le_max_iff.1 (zeroAbscissa_le (hθ.trans (le_max_left _ _)) h) with h' | h'
    · exact h'
    · linarith
  intro η
  obtain ⟨K, hK⟩ := hbdd η
  have hθ1 (s : ℂ) (hs : 1 < s.re) : θ < s.re := h1.trans hs
  have hθ'θ (s : ℂ) (hs : θ' < s.re) : θ < s.re := (le_max_left _ _).trans_lt hs
  -- the exponent comparisons `θ + c ≤ θ' + c` and `β* + c - σ ≤ θ' + c` at `∞`
  have hle {b : ℝ} (hb : b ≤ θ' + c) : (fun Z : ℝ ↦ Z ^ b) =O[atTop] fun Z ↦ Z ^ (θ' + c) :=
    IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun Z hZ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hZ) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hZ) _), one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hZ hb)
  refine zeroFreeRightOf_of_mellinInv_isBigO (α := 1) (σ₁ := 2) (σ₂ := 3)
    (G := fun s ↦ cexp ((s - 5 / 6) ^ 2) * H η s / (L η s * D η s))
    (W := fun s ↦ cexp ((s - 5 / 6) ^ 2) * H η s / D η s)
    (φ := fun t ↦ Real.exp ((13 / 6) ^ 2 - t ^ 2) * K) (by norm_num) (by norm_num)
    (fun s hs ↦ hLm η s (hθ'θ s hs))
    (fun s hs ↦ ((by fun_prop : AnalyticAt ℂ (fun s ↦ cexp ((s - 5 / 6) ^ 2)) s).mul
      (hH η s (hθ1 s hs))).div ((hL η s hs).mul (hD η s (hθ1 s hs)))
      (mul_ne_zero (hL0 η s hs) (hD0 η s (hθ1 s hs))))
    (fun s hs ↦ ((by fun_prop : AnalyticAt ℂ (fun s ↦ cexp ((s - 5 / 6) ^ 2)) s).mul
      (hH η s (hθ'θ s hs))).div (hD η s (hθ'θ s hs)) (hD0 η s (hθ'θ s hs)))
    (fun s hs ↦ div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hH0 η s (hθ'θ s hs)))
      (hD0 η s (hθ'θ s hs)))
    (fun s hs ↦ by field_simp [hL0 η s hs]) ?_ ?_ ?_ ?_
  · exact (integrable_and_tendsto_exp_sub_sq_mul _ K).1
  · exact (integrable_and_tendsto_exp_sub_sq_mul _ K).2
  · intro s hs
    rw [mul_div_assoc, norm_mul]
    exact mul_le_mul (norm_cexp_sq_le hs) (hK s hs.1) (norm_nonneg _) (Real.exp_pos _).le
  · refine mellinInv_isBigO_of_integral_cpow_add_mul_isBigO (c := c) ?_
    refine ((hJ η).trans (hle (by linarith [le_max_left θ (zeroAbscissa L - σ)]))).sub
      ((hJf η).trans (hle (by linarith [le_max_right θ (zeroAbscissa L - σ)])))
      |>.congr_left fun Z ↦ ?_
    simp only [smul_eq_mul, real_smul, ofReal_ofNat]
    ring

end TauCeti
