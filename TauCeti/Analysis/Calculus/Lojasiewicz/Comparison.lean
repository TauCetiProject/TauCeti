/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# Comparing Łojasiewicz inequalities

A Łojasiewicz inequality with exponent `1 / 2`, `lam * u ≤ g ^ 2` eventually along a filter,
survives replacing `g` by any quantity `h` that dominates a multiple of it. This carries the
inequality between coordinate systems, or from a differential to a gradient, whose norms are
comparable.

A Łojasiewicz gradient inequality `c |p w - p w₀| ^ θ ≤ ‖Dp(w)‖` near `w₀ = Φ x`, with any
exponent, also survives precomposition with a `C¹` map `Φ` whose derivative at `x` has a continuous
right inverse, such as a submersion onto the variables of a local model of `p ∘ Φ`: near a point
where `Φ` is such a map, the differential of `p` is at most a fixed multiple of that of `p ∘ Φ`
(`TauCeti.exists_norm_fderiv_le_mul_norm_fderiv_comp`).

The statements are elementary and need none of the integration theory of the scalar
finite-length argument in `TauCeti.Analysis.Calculus.Lojasiewicz`.

## Main results

* `TauCeti.exists_mul_le_sq_of_eventually_le_mul`: a Łojasiewicz inequality with exponent `1 / 2`
  survives a bounded comparison of the quantities on its right-hand side.
* `TauCeti.exists_mul_abs_sub_rpow_le_norm_fderiv_of_eventuallyEq_comp`: a Łojasiewicz gradient
  inequality for `p` near `Φ x` gives one for `f = p ∘ Φ` near `x`, when `Φ` is `C¹` at `x` with
  derivative having a continuous right inverse.

## References

* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, CNRS, Paris, 1963, 87–89.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Łojasiewicz's inequality with exponent `1 / 2` survives a bounded comparison of slopes.** If
`lam * u y ≤ g y ^ 2` eventually along `l`, for some `lam > 0`, and `0 ≤ g y ≤ K * h y`
eventually, then `lam' * u y ≤ h y ^ 2` eventually, for some `lam' > 0`. This carries the
inequality between coordinate systems, or from a differential to a gradient, whose norms are
comparable. -/
theorem exists_mul_le_sq_of_eventually_le_mul {α : Type*} {l : Filter α} {u g h : α → ℝ} {K : ℝ}
    (hu : ∃ lam > 0, ∀ᶠ y in l, lam * u y ≤ g y ^ 2) (hg : ∀ᶠ y in l, 0 ≤ g y)
    (hgh : ∀ᶠ y in l, g y ≤ K * h y) :
    ∃ lam > 0, ∀ᶠ y in l, lam * u y ≤ h y ^ 2 := by
  obtain ⟨lam, hlam, hu⟩ := hu
  refine ⟨lam / (K ^ 2 + 1), by positivity, ?_⟩
  filter_upwards [hu, hg, hgh] with y hy hgy hghy
  have hK : 0 < K ^ 2 + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  calc lam * u y ≤ g y ^ 2 := hy
    _ ≤ (K * h y) ^ 2 := pow_le_pow_left₀ hgy hghy 2
    _ ≤ h y ^ 2 * (K ^ 2 + 1) := by nlinarith [sq_nonneg (h y)]

/-- **A Łojasiewicz gradient inequality survives precomposition with a submersion.** Let
`f = p ∘ Φ` near `x`, where `Φ` is `C¹` at `x` and its derivative at `x` has a continuous right
inverse, and let `p` be differentiable at `Φ y` for `y` near `x`. If
`c |p w - p (Φ x)| ^ θ ≤ ‖Dp(w)‖` for `w` near `Φ x`, then `c' |f y - f x| ^ θ ≤ ‖Df(y)‖` for `y`
near `x`, for some `c' > 0`. -/
theorem exists_mul_abs_sub_rpow_le_norm_fderiv_of_eventuallyEq_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : F → ℝ} {Φ : E → F} {f : E → ℝ} {x : E} {θ : ℝ} {R : F →L[ℝ] E}
    (hf : f =ᶠ[𝓝 x] p ∘ Φ) (hΦ : ContDiffAt ℝ 1 Φ x)
    (hR : fderiv ℝ Φ x ∘L R = .id ℝ F) (hp : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p (Φ y))
    (hloj : ∃ c > 0, ∀ᶠ w in 𝓝 (Φ x), c * |p w - p (Φ x)| ^ θ ≤ ‖fderiv ℝ p w‖) :
    ∃ c > 0, ∀ᶠ y in 𝓝 x, c * |f y - f x| ^ θ ≤ ‖fderiv ℝ f y‖ := by
  obtain ⟨c, hc, hloj⟩ := hloj
  obtain ⟨K, hK, hKb⟩ := exists_norm_fderiv_le_mul_norm_fderiv_comp hf
    ((hΦ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt one_ne_zero)
    (hΦ.fderiv_right (m := 0) le_rfl).continuousAt hR hp
  refine ⟨c / K, by positivity, ?_⟩
  filter_upwards [hΦ.continuousAt.eventually hloj, hKb, hf] with y h₁ h₂ hy
  rw [div_mul_eq_mul_div, div_le_iff₀ hK, hy, hf.self_of_nhds]
  exact (h₁.trans h₂).trans_eq (mul_comm _ _)

end TauCeti
