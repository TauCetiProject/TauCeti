/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Normalized
import TauCeti.Analysis.PDE.Vortex.SpectralGap

/-!
# The uniform spectral gap of `L_x L_x*` over the normalized vortices

For `c ∈ ℂᵐ`, `m ≥ 1`, let `y_c` be the normalized plane vortex whose zero divisor has the
symmetric coordinates `c` (`TauCeti.Vortex.normalizedVortex`), collisions of zeros included. Every
`y_c` is a smooth plane vortex with the degree-`m` end framing, so the spectral gap of `L_x L_x*`,
uniform over all such vortices
(`TauCeti.Vortex.exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint`),
holds along the whole family `c ↦ y_c` with one constant: there is `c > 0`, depending only on `m`,
with `c ∫ |η|² ≤ ∫ |L_{y_a}* η|²` for every `a ∈ ℂᵐ` and every compactly supported `C²` field `η`.
In Taubes's construction of Seiberg–Witten solutions near a pseudoholomorphic curve, this is the
gap of the moving vortices `y_{σ w}` along a moving divisor `σ`.

## Main results

* `exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint_normalizedVortex`:
  the spectral gap of `L_{y_a} L_{y_a}*`, uniform over all divisor coordinates `a`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

open MeasureTheory

namespace TauCeti.Vortex

variable {m : ℕ} {μ : Measure ℂ} [μ.IsAddHaarMeasure]

/-- **Uniform spectral gap of `L_x L_x*` over the normalized vortices.** There is `c > 0`,
depending only on `m ≥ 1`, with `c ∫ |η|² ≤ ∫ |L_{y_a}* η|²` for every divisor coordinate `a` and
every compactly supported `C²` field `η`, where `y_a` is the normalized plane vortex of divisor
coordinates `a`. -/
theorem
    exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint_normalizedVortex
    (hm : 0 < m) :
    ∃ c > 0, ∀ (a : Fin m → ℂ) (η : ℂ → EuclideanSpace ℝ (Fin 4)), ContDiff ℝ 2 η →
      HasCompactSupport η →
      c * ∫ z, ‖η z‖ ^ 2 ∂μ ≤ ∫ z, ‖gaugeFixedAdjoint (normalizedVortex a) η z‖ ^ 2 ∂μ := by
  obtain ⟨c, hc, hgap⟩ :=
    exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint (μ := μ) m
  exact ⟨c, hc, fun a ↦ hgap _ _ (contDiff_normalizedVortex a) (equation_normalizedVortex hm a)
    (tendsto_sectionValue_mul_inv_pow (f := default) one_lt_two
      (normalizedVortex_mem_framedFieldSpace hm default a 2)
      (contDiff_normalizedVortex a).continuous)
    (isZeroMultiplicity_sectionValue_normalizedVortex a)⟩

end TauCeti.Vortex
