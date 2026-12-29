/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Coordinate

import TauCeti.Analysis.Analytic.OfScalars

/-!
# Coefficient uniqueness from a common cusp-tail sum

Two scalar power series in the same positive-width `q`-parameter have identical coefficients if
both complete series sum to the same function eventually at `i∞`. The proof uses that the
`q`-parameter maps the filter at `i∞` onto the punctured neighbourhood of zero. Convergence at one
nonzero `q`-value gives both series positive radius; their analytic sums therefore extend the
punctured equality across zero, where uniqueness of scalar power-series coefficients applies.

## Main result

* `TauCeti.UpperHalfPlane.coeff_eq_of_hasSum_qParam_atImInfty`: same-function coefficient
  uniqueness on a cusp tail.
-/

public section

open Filter UpperHalfPlane
open scoped Topology

namespace TauCeti

/-- **Same-function coefficient uniqueness on a cusp tail.** If two scalar power series in the
same positive-width `q`-parameter both sum to the same function eventually at `i∞`, then their
coefficients agree at every natural index. The hypotheses assert only the two complete sum
identities; they do not supply modularity, a product realization, or convergence of either series
away from the cusp tail. -/
theorem UpperHalfPlane.coeff_eq_of_hasSum_qParam_atImInfty {w : ℝ} (hw : 0 < w)
    {a b : ℕ → ℂ} {F : ℍ → ℂ}
    (ha : ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n ↦ a n * Function.Periodic.qParam w τ ^ n) (F τ))
    (hb : ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n ↦ b n * Function.Periodic.qParam w τ ^ n) (F τ)) :
    a = b := by
  have key : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      HasSum (fun n ↦ a n * z ^ n) (FormalMultilinearSeries.ofScalarsSum (E := ℂ) a z) ∧
        HasSum (fun n ↦ b n * z ^ n) (FormalMultilinearSeries.ofScalarsSum (E := ℂ) a z) := by
    rw [← UpperHalfPlane.map_qParam_atImInfty hw, Filter.eventually_map]
    filter_upwards [ha, hb] with τ hτa hτb
    have hF : FormalMultilinearSeries.ofScalarsSum (E := ℂ) a (Function.Periodic.qParam w τ) =
        F τ := by
      simpa only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul, mul_comm] using
        hτa.tsum_eq
    exact ⟨hF ▸ hτa, hF ▸ hτb⟩
  exact FormalMultilinearSeries.ofScalars_coeff_eq_of_hasSum_nhdsNE
    (key.mono fun _ h ↦ h.1) (key.mono fun _ h ↦ h.2)

end TauCeti

end
