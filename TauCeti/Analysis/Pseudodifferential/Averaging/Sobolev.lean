/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Averaging.Basic
public import TauCeti.Analysis.Pseudodifferential.Integral.Sobolev

/-!
# Averaged symbols as Bochner integrals of Sobolev operators

Let a compact group `G` act on `ℝⁿ` and on the coefficient spaces, and let `a` be a symbol of
order `m` vanishing at positions outside a compact set. The average `avg a = ∫ g • a dμ(g)`
(`TauCeti.Symbol.average`) is the coefficient integral of the transported symbols `g • a`, which
all vanish at positions outside one compact set
(`TauCeti.Symbol.exists_compacts_coefficient_transport_eq_zero`). So the comparison of the
operator of a coefficient integral with the Bochner integral of the operators
(`TauCeti.Symbol.quantizeSobolev_integral_apply`) applies:

`Op(avg a) u = ∫ Op(g • a) u dμ(g)` for every `u ∈ H^s`,

as a Bochner integral in `H^{s - m}`.

## Main results

* `TauCeti.Symbol.quantizeSobolev_average_apply`: the averaged operator is the average of the
  operators of the transported symbols.
* `TauCeti.Symbol.norm_quantizeSobolev_average_le`,
  `TauCeti.Symbol.norm_quantizeSobolev_average_le_of_probability`: a bound `C` on the operator
  norms of `Op(g • a) : H^s → H^{s - m}`, uniform in `g`, gives the bound `μ(G) C` for the
  averaged operator, and `C` for a probability average.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Chapter III, proof of Theorem 9.7,
  p. 214: compact-group averaging of operators.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BesselPotentialSpace

namespace TauCeti.Symbol

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m : ℝ}
  {ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n)} {σ : G →* (V ≃L[ℂ] V)}
  {τ : G →* (W ≃L[ℂ] W)}
  (hρ : Continuous fun g ↦ (ρ g : CoordinateSpace n →L[ℝ] CoordinateSpace n))
  (hσ : Continuous fun g ↦ (σ g : V →L[ℂ] V)) (hτ : Continuous fun g ↦ (τ g : W →L[ℂ] W))
  {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)

include ha in
/-- **The averaged operator is the average of the operators of the transported symbols.** For the
average of a symbol `a` with compact spatial support over a compact group,
`Op(avg a) u = ∫ Op(g • a) u dμ(g)` for every `u ∈ H^s`, as a Bochner integral in
`H^{s - m}`. -/
theorem quantizeSobolev_average_apply (s : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s u =
      ∫ g, (transport (ρ g) (σ g) (τ g) a).quantizeSobolev (ha.transport (ρ g) (σ g) (τ g)) s u
        ∂μ := by
  obtain ⟨L, hL⟩ := exists_compacts_coefficient_transport_eq_zero (σ := σ) (τ := τ) hρ ha
  simp only [average_eq_integral]
  exact quantizeSobolev_integral_apply _ (continuous_iteratedFDeriv_transport hρ hσ hτ a)
    (exists_bound_transport hρ hσ hτ a) hL μ _ s u

include ha in
/-- **Operator-norm control of averages.** If the operators `Op(g • a) : H^s → H^{s - m}` of the
transported symbols have norm at most `C` for every `g`, the averaged operator has norm at most
`μ(G) C`. -/
theorem norm_quantizeSobolev_average_le (s : ℝ) {C : ℝ}
    (hC : ∀ g, ‖(transport (ρ g) (σ g) (τ g) a).quantizeSobolev
      (ha.transport (ρ g) (σ g) (τ g)) s‖ ≤ C) :
    ‖(average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s‖ ≤ μ.real univ * C := by
  obtain ⟨L, hL⟩ := exists_compacts_coefficient_transport_eq_zero (σ := σ) (τ := τ) hρ ha
  simp only [average_eq_integral]
  exact norm_quantizeSobolev_integral_le _ (continuous_iteratedFDeriv_transport hρ hσ hτ a)
    (exists_bound_transport hρ hσ hτ a) hL μ _ s hC

include ha in
/-- **Operator-norm control of averages.** A probability average of a symbol has operator norm
`H^s → H^{s - m}` at most `sup_g ‖Op(g • a)‖`. -/
theorem norm_quantizeSobolev_average_le_of_probability [IsProbabilityMeasure μ] (s : ℝ) {C : ℝ}
    (hC : ∀ g, ‖(transport (ρ g) (σ g) (τ g) a).quantizeSobolev
      (ha.transport (ρ g) (σ g) (τ g)) s‖ ≤ C) :
    ‖(average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s‖ ≤ C := by
  simpa using norm_quantizeSobolev_average_le μ hρ hσ hτ ha s hC

end TauCeti.Symbol
