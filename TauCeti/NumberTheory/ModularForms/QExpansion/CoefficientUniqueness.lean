/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate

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
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let q := FormalMultilinearSeries.ofScalars ℂ b
  obtain ⟨τ, hτa, hτb⟩ := (ha.and hb).exists
  have radius_pos {c : ℕ → ℂ}
      (hc : HasSum (fun n ↦ c n * Function.Periodic.qParam w τ ^ n) (F τ)) :
      0 < (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    let z := Function.Periodic.qParam w τ
    refine lt_of_lt_of_le ?_ ((FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_tendsto
      (r := ‖z‖₊) (l := 0) ?_)
    · simpa [z] using
        eNorm_pos.mpr (Function.Periodic.qParam_ne_zero (h := w) (τ : ℂ))
    · simpa [FormalMultilinearSeries.ofScalars_norm] using
        hc.summable.tendsto_atTop_zero.norm
  have hp : 0 < p.radius := radius_pos hτa
  have hq : 0 < q.radius := radius_pos hτb
  have heq_comp :
      (p.sum ∘ fun τ : ℍ ↦ Function.Periodic.qParam w τ) =ᶠ[atImInfty]
        (q.sum ∘ fun τ : ℍ ↦ Function.Periodic.qParam w τ) := by
    filter_upwards [ha, hb] with τ hτa hτb
    simpa [p, q, FormalMultilinearSeries.sum,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hτa.tsum_eq.trans hτb.tsum_eq.symm
  have heq_ne : p.sum =ᶠ[𝓝[≠] 0] q.sum := by
    rw [← UpperHalfPlane.map_qParam_atImInfty hw]
    simpa only [Filter.EventuallyEq, Filter.eventually_map, Function.comp_apply] using heq_comp
  have hpcont : ContinuousAt p.sum 0 := (p.hasFPowerSeriesOnBall hp).analyticAt.continuousAt
  have hqcont : ContinuousAt q.sum 0 := (q.hasFPowerSeriesOnBall hq).analyticAt.continuousAt
  have heq : p.sum =ᶠ[𝓝 (0 : ℂ)] q.sum :=
    (hpcont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hqcont).mp heq_ne
  exact FormalMultilinearSeries.ofScalars_coeff_eq_of_sum_eventuallyEq hp hq heq

end TauCeti

end
