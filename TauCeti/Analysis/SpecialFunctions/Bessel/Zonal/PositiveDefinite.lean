/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Growth
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite

/-!
# Positive definiteness of the zonal Bessel kernel

For a real frequency `s`, the radial function `x ↦ Ω_n(s, ‖x‖)` is the characteristic
function of the law of `s ξ` for a uniform unit vector `ξ` in dimension `n ≥ 1`. This gives
positive definiteness, and conversely a positive-definite kernel is bounded by its diagonal.
The distance kernel is also the kernel of the corresponding radial function on the Euclidean
motion group, pulled back along the translation coordinate.

See J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, §16.
-/

public section

open Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In positive dimension the radial zonal Bessel function on a real inner product space
is positive definite exactly when the frequency is real. -/
@[simp]
theorem isPositiveDefiniteSub_besselZonal_iff [Nontrivial E] (lam : ℂ) :
    IsPositiveDefiniteSub (fun x : E => besselZonal (Module.finrank ℝ E) lam ‖x‖) ↔
      lam.im = 0 := by
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  constructor
  · intro h
    refine (bounded_besselZonal_iff hn lam).mp ⟨1, fun r hr => ?_⟩
    obtain ⟨x, rfl⟩ := exists_norm_eq E hr
    simpa [besselZonal_zero_right hn] using h.norm_apply_le_map_zero_re x
  · intro h
    borelize E
    have he : (lam.re : ℂ) = lam := Complex.ext rfl h.symm
    rw [← he]
    simp_rw [← charFun_map_smul_uniformSphereMeasure]
    exact isPositiveDefiniteSub_charFun

end TauCeti
