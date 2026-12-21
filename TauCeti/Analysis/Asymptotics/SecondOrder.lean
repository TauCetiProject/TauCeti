/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Second-order expansions near a point

Two steps recur when an `Lᵖ` norm is expanded to second order in a small parameter and the
expansions of two norms are compared.

* Roots of expansions: if `F = 1 + G + o(g)` with `G = O(g)` and `g → 0`, then
  `F ^ r = 1 + r G + o(g)` for every real `r`
  (`Asymptotics.IsLittleO.rpow_sub_one_add_mul`). Applied with `r = p⁻¹` to a `p`-th moment
  `1 + a t ^ 2 + o(t ^ 2)`, it expands the `Lᵖ` norm as `1 + a / p * t ^ 2 + o(t ^ 2)`.
* Comparison of coefficients: if `F t = c + a t ^ 2 + o(t ^ 2)` and `G s = c + b s ^ 2 + o(s ^ 2)`
  near `0`, and `G (ρ t) ≤ F t` for small `t`, then `ρ ^ 2 * b ≤ a`
  (`Asymptotics.IsLittleO.sq_mul_le_of_le`). This is how the sharpness of a hypercontractive
  inequality is read off from the second-order expansions of the two norms.
-/

public section

open Asymptotics Filter Topology

namespace Asymptotics.IsLittleO

/-- **First-order expansion of a real power.** If `F = 1 + G + o(g)` with `G = O(g)` and `g → 0`,
then `F ^ r = 1 + r G + o(g)` for every real `r`. -/
theorem rpow_sub_one_add_mul {α : Type*} {l : Filter α} {F G g : α → ℝ}
    (hF : (fun x ↦ F x - (1 + G x)) =o[l] g) (hG : G =O[l] g) (hg : Tendsto g l (𝓝 0))
    (r : ℝ) : (fun x ↦ F x ^ r - (1 + r * G x)) =o[l] g := by
  -- `w = F - 1` is `O(g)` and tends to zero.
  have hw : (fun x ↦ F x - 1) =O[l] g := (hF.isBigO.add hG).congr_left fun x ↦ by ring
  have hw₀ : Tendsto (fun x ↦ F x - 1) l (𝓝 0) := hw.trans_tendsto hg
  -- The power `(1 + w) ^ r` has derivative `r` at `w = 0`.
  have hderiv : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := r) (by simp)
  have hpow : (fun x ↦ (1 + (F x - 1)) ^ r - 1 - (F x - 1) * r) =o[l] g :=
    ((hderiv.isLittleO.comp_tendsto hw₀).trans_isBigO (hw.congr_left fun x ↦ by simp)).congr_left
      fun x ↦ by simp [smul_eq_mul]
  refine (hpow.add (hF.const_mul_left r)).congr_left fun x ↦ ?_
  simp only [add_sub_cancel]
  ring

/-- **Comparison of second-order coefficients.** If `F t = c + a t ^ 2 + o(t ^ 2)` and
`G s = c + b s ^ 2 + o(s ^ 2)` as `t, s → 0`, and `G (ρ t) ≤ F t` for all `t` near `0`, then
`ρ ^ 2 * b ≤ a`. -/
theorem sq_mul_le_of_le {F G : ℝ → ℝ} {a b c ρ : ℝ}
    (hF : (fun t ↦ F t - (c + a * t ^ 2)) =o[𝓝 0] fun t ↦ t ^ 2)
    (hG : (fun s ↦ G s - (c + b * s ^ 2)) =o[𝓝 0] fun s ↦ s ^ 2)
    (h : ∀ᶠ t in 𝓝 0, G (ρ * t) ≤ F t) : ρ ^ 2 * b ≤ a := by
  by_contra! hlt
  set ε := (ρ ^ 2 * b - a) / 2 with hε
  have hε₀ : 0 < ε := by linarith
  have hρt : Tendsto (fun t : ℝ ↦ ρ * t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul ρ).tendsto (0 : ℝ)
  -- The difference of the two expansions at `ρ t` and `t` is `o(t ^ 2)`.
  have he := ((hG.comp_tendsto hρt).trans_isBigO
    (((isBigO_refl (fun t : ℝ ↦ t ^ 2) _).const_mul_left (ρ ^ 2)).congr_left
      fun t ↦ by simp [mul_pow])).sub hF
  obtain ⟨t, ⟨ht, hle⟩, ht₀⟩ := (((he.def hε₀).and h).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : {t : ℝ | t ≠ 0} ∈ 𝓝[≠] 0)).exists
  have hεt : 0 < ε * t ^ 2 := mul_pos hε₀ (pow_pos (abs_pos.2 ht₀) 2 |>.trans_eq (sq_abs t))
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, sq_abs] at ht
  have := (abs_le.1 ht).1
  nlinarith

end Asymptotics.IsLittleO
