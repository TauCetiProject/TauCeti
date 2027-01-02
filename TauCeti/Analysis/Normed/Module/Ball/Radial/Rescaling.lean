/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Basic
public import TauCeti.Analysis.Normed.Module.Basic

/-!
# Radial rescaling by a profile

For a profile `ρ : ℝ → ℝ`, the map `x ↦ (ρ ‖x‖ / ‖x‖) • x` of a real normed space keeps the
direction of `x` and gives it the norm `ρ ‖x‖`, provided `ρ 0 = 0` and `ρ` is nonnegative there.
This file records its norm, inverse, continuity, injectivity and surjectivity. Profiles need not
be surjective, unlike in `OrderIso.radialHomeomorph`.

## Main definitions

* `TauCeti.radialMap`: the radial map with a given profile.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised to arbitrary real normed spaces.
-/

public section

noncomputable section

open Set Function Metric

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ ρ' : ℝ → ℝ}

/-- The radial map with profile `ρ`: it sends `x` to `(ρ ‖x‖ / ‖x‖) • x`, the point on the ray of
`x` of norm `ρ ‖x‖` when `ρ 0 = 0` and `ρ ‖x‖ ≥ 0` (`norm_radialMap`). It is the radial rescaling
with profile `r ↦ ρ r / r`. -/
def radialMap (ρ : ℝ → ℝ) (x : E) : E := radialRescale (fun r => ρ r / r) x

theorem radialMap_def (ρ : ℝ → ℝ) (x : E) : radialMap ρ x = (ρ ‖x‖ / ‖x‖) • x := by
  rw [radialMap, radialRescale_apply]

/-- Every radial map fixes the origin. -/
@[simp, grind =]
theorem radialMap_zero (ρ : ℝ → ℝ) : radialMap ρ (0 : E) = 0 :=
  radialRescale_zero _

/-- The radial map gives `x` the norm `ρ ‖x‖`, if that is nonnegative and `ρ 0 = 0`. -/
theorem norm_radialMap (h0 : ρ 0 = 0) {x : E} (hx : 0 ≤ ρ ‖x‖) : ‖radialMap ρ x‖ = ρ ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [radialMap_zero, norm_zero, h0]
  rw [radialMap, norm_radialRescale, abs_of_nonneg (div_nonneg hx (norm_nonneg x)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)]

/-- The radial map sends the point of norm `r > 0` on the ray of `x ≠ 0` to the point of norm
parameter `ρ r` on that ray. -/
theorem radialMap_smul_div (ρ : ℝ → ℝ) {x : E} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    radialMap ρ ((r / ‖x‖) • x) = (ρ r / ‖x‖) • x := by
  have hn : ‖(r / ‖x‖) • x‖ = r := by
    rw [div_eq_mul_inv]
    exact norm_smul_inv_norm' (𝕜 := ℝ) hr.le hx
  rw [radialMap_def, hn, smul_smul]
  congr 1
  have := norm_ne_zero_iff.mpr hx
  field_simp

/-- Radial maps compose through their profiles: if `ρ'` is positive on positive reals and `ρ` is
a left inverse of `ρ'` there, then `radialMap ρ` is a left inverse of `radialMap ρ'`. -/
theorem radialMap_radialMap (hρ : ∀ s, 0 < s → 0 < ρ' s) (hinv : ∀ s, 0 < s → ρ (ρ' s) = s)
    (x : E) : radialMap ρ (radialMap ρ' x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialMap_def ρ' x, radialMap_smul_div ρ hx (hρ _ hn), hinv _ hn, div_self hn.ne', one_smul]

/-- A radial map fixes every point whose norm the profile fixes. -/
theorem radialMap_eq_self {x : E} (h : ρ ‖x‖ = ‖x‖) : radialMap ρ x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact radialMap_zero ρ
  exact radialRescale_of_eq_one (by rw [h, div_self (norm_ne_zero_iff.mpr hx)])

/-- A radial map whose profile vanishes at `0` and increases strictly on the nonnegative reals is
injective. -/
theorem radialMap_injective (h0 : ρ 0 = 0) (hρ : StrictMonoOn ρ (Ici 0)) :
    Injective (radialMap (E := E) ρ) := by
  have hnn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ ρ s := h0 ▸ hρ.monotoneOn self_mem_Ici hs hs
  intro x y hxy
  have hn : ‖x‖ = ‖y‖ := by
    have h := congrArg norm hxy
    rw [norm_radialMap h0 (hnn _ (norm_nonneg x)), norm_radialMap h0 (hnn _ (norm_nonneg y))] at h
    exact hρ.injOn (norm_nonneg x) (norm_nonneg y) h
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero] at hn
    exact (norm_eq_zero.mp hn.symm).symm
  rw [radialMap_def, radialMap_def, hn] at hxy
  have hy : 0 < ‖y‖ := hn ▸ norm_pos_iff.mpr hx
  have hρy : 0 < ρ ‖y‖ := h0 ▸ hρ self_mem_Ici hy.le hy
  exact smul_right_injective _ (div_pos hρy hy).ne' hxy

/-- A radial map whose profile vanishes at `0`, is continuous on the nonnegative reals and is
unbounded there is surjective. -/
theorem radialMap_surjective (h0 : ρ 0 = 0) (hρc : ContinuousOn ρ (Ici 0))
    (hu : ∀ R, ∃ s, 0 ≤ s ∧ R ≤ ρ s) : Surjective (radialMap (E := E) ρ) := by
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, radialMap_zero ρ⟩
  obtain ⟨s, hs, hR⟩ := hu ‖y‖
  obtain ⟨r, hr, hry⟩ := intermediate_value_Icc hs (hρc.mono Icc_subset_Ici_self)
    (show ‖y‖ ∈ Icc (ρ 0) (ρ s) from ⟨h0.le.trans (norm_nonneg _), hR⟩)
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hr0 : 0 < r := by
    rcases hr.1.lt_or_eq with h | h
    · exact h
    rw [← h, h0] at hry
    exact absurd hry hy'.ne
  refine ⟨(r / ‖y‖) • y, ?_⟩
  rw [radialMap_smul_div ρ hy hr0, hry, div_self hy'.ne', one_smul]

end TauCeti

/-- Radial maps depend continuously on a parameter and the point, if the profile evaluated at the
norm of the point does and the profile vanishes at `0` wherever the point does. -/
theorem Continuous.radialMap {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Q] {ρ : Q → ℝ → ℝ} {x : Q → E} (hx : Continuous x)
    (hρ : Continuous fun q => ρ q ‖x q‖) (h0 : ∀ q, x q = 0 → ρ q 0 = 0) :
    Continuous fun q => TauCeti.radialMap (ρ q) (x q) := by
  simp only [TauCeti.radialMap_def]
  refine hρ.div_norm_smul hx fun q hq => ?_
  have hx0 : ‖x q‖ = 0 :=
    (isClosed_eq hx.norm continuous_const).frontier_subset hq
  rw [hx0, h0 q (norm_eq_zero.mp hx0)]
