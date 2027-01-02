/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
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

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ρ ρ' : ℝ → ℝ}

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
  rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
  · rw [radialMap_def, norm_smul, hx0, mul_zero, h0]
  rw [radialMap, norm_radialRescale, abs_of_nonneg (div_nonneg hx (norm_nonneg x)),
    div_mul_cancel₀ _ hx0]

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map sends `(r / ‖x‖) • x`, for `r > 0`, to `(ρ r / ‖x‖) • x`. For `x ≠ 0` the first
is the point of norm `r` on the ray of `x`, and both vanish for `x = 0`. -/
theorem radialMap_div_norm_smul (ρ : ℝ → ℝ) (x : E) {r : ℝ} (hr : 0 < r) :
    radialMap ρ ((r / ‖x‖) • x) = (ρ r / ‖x‖) • x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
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
  rw [radialMap_def ρ' x, radialMap_div_norm_smul ρ x (hρ _ hn), hinv _ hn, div_self hn.ne',
    one_smul]

/-- A radial map fixes every point whose norm the profile fixes. -/
theorem radialMap_eq_self {x : E} (h : ρ ‖x‖ = ‖x‖) : radialMap ρ x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact radialMap_zero ρ
  rw [radialMap_def, h, div_self (norm_ne_zero_iff.mpr hx), one_smul]

/-- The radial map with the identity profile is the identity. -/
@[simp]
theorem radialMap_id : radialMap (id : ℝ → ℝ) = (id : E → E) :=
  funext fun _ => radialMap_eq_self rfl

end Normed

end TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : ℝ → ℝ}

/-- A radial map whose profile maps the positive reals injectively into themselves is injective. -/
theorem Set.InjOn.radialMap_injective (hρ : InjOn ρ (Ioi 0)) (hm : MapsTo ρ (Ioi 0) (Ioi 0)) :
    Injective (TauCeti.radialMap (E := E) ρ) :=
  Function.LeftInverse.injective (g := TauCeti.radialMap (Function.invFunOn ρ (Ioi 0)))
    (TauCeti.radialMap_radialMap (fun _ hs => hm hs) fun _ hs => hρ.leftInvOn_invFunOn hs)

/-- A radial map whose profile is nonnegative at `0` and increases strictly on the nonnegative reals
is injective. -/
theorem StrictMonoOn.radialMap_injective (hρ : StrictMonoOn ρ (Ici 0)) (h0 : 0 ≤ ρ 0) :
    Injective (TauCeti.radialMap (E := E) ρ) :=
  (hρ.injOn.mono Ioi_subset_Ici_self).radialMap_injective
    fun _ hs => h0.trans_lt (hρ self_mem_Ici (mem_Ioi.mp hs).le hs)

/-- A radial map whose profile takes every positive value on the positive reals is surjective. -/
theorem Set.SurjOn.radialMap_surjective (h : SurjOn ρ (Ioi 0) (Ioi 0)) :
    Surjective (TauCeti.radialMap (E := E) ρ) := by
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, TauCeti.radialMap_zero ρ⟩
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨r, hr, hry⟩ := h hy'
  refine ⟨(r / ‖y‖) • y, ?_⟩
  rw [TauCeti.radialMap_div_norm_smul ρ y hr, hry, div_self hy'.ne', one_smul]

/-- A radial map whose profile is continuous on the nonnegative reals, nonpositive at `0` and
unbounded above there is surjective. -/
theorem ContinuousOn.radialMap_surjective (hρc : ContinuousOn ρ (Ici 0)) (h0 : ρ 0 ≤ 0)
    (hu : ∀ R, ∃ s, 0 ≤ s ∧ R ≤ ρ s) : Surjective (TauCeti.radialMap (E := E) ρ) := by
  refine Set.SurjOn.radialMap_surjective fun t ht => ?_
  obtain ⟨s, hs, hR⟩ := hu t
  obtain ⟨r, hr, hrt⟩ := intermediate_value_Ioc hs (hρc.mono Icc_subset_Ici_self)
    ⟨h0.trans_lt (mem_Ioi.mp ht), hR⟩
  exact ⟨r, hr.1, hrt⟩

/-- Radial maps depend continuously on a parameter and the point, if the profile evaluated at the
norm of the point does and the profile vanishes at `0` on the boundary of the set where the point
vanishes. -/
theorem Continuous.radialMap {E Q : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Q] {ρ : Q → ℝ → ℝ} {x : Q → E} (hx : Continuous x)
    (hρ : Continuous fun q => ρ q ‖x q‖) (h0 : ∀ q ∈ frontier {p | ‖x p‖ = 0}, ρ q 0 = 0) :
    Continuous fun q => TauCeti.radialMap (ρ q) (x q) := by
  simp only [TauCeti.radialMap_def]
  refine hρ.div_norm_smul hx fun q hq => ?_
  have hx0 : ‖x q‖ = 0 :=
    (isClosed_eq hx.norm continuous_const).frontier_subset hq
  rw [hx0, h0 q hq]
