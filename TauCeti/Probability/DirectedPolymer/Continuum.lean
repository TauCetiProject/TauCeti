/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DirectedPolymer.Environment
public import TauCeti.Probability.StochasticHeatEquation.FourParameterField.Line
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Measure.ContinuousMap

/-!
# The continuum directed random polymer

Let `W` be a space-time white noise on `ℝ × ℝ` and let `Z(x, s; y, t)`, `s < t`, be a four-parameter
field of the stochastic heat equation `∂_t Z = (κ/2) ∂²_x Z + β Z ξ` driven by `W` which is almost
surely continuous and positive. The point-to-point continuum directed random polymer from `(x, s)`
to `(y, t)` is a random probability measure on the continuous paths on `[s, t]`, a measurable
function of the noise. Almost surely, its paths run from `x` to `y`, and their positions at times
`s < s₁ < ⋯ < sₖ < t` have the joint density

`∏_{i ≤ k + 1} Z(xᵢ₋₁, sᵢ₋₁; xᵢ, sᵢ) / Z(x, s; y, t)`,

where `(x₀, s₀) = (x, s)` and `(xₖ₊₁, sₖ₊₁) = (y, t)`. The literature takes `κ = 1`.

The existence of the polymer, and of a continuous and positive field, is not proved here. This file
defines both as predicates and proves that the polymer is almost surely unique. It also shows that
the densities are almost surely a consistent family of probability densities if the field almost
surely satisfies the Chapman–Kolmogorov identity.

## Main definitions

* `TauCeti.IsPolymerEnvironment κ β W P Z`: `Z` is a four-parameter field on the line which is
  almost surely continuous and positive.
* `TauCeti.IsPointToPointPolymer W P Z q Q`: the random measure `Q` is the polymer in the
  environment `Z` between the two space-time points of `q`.

## Main results

* `TauCeti.IsPointToPointPolymer.ae_eq`: two polymers with the same end points in the same
  environment agree almost surely.
* `TauCeti.IsPointToPointPolymer.congr`: a polymer can be changed on a null event of the noise.
* `TauCeti.IsPolymerEnvironment.ae_lintegral_pointToPointDensity_eq_one`,
  `TauCeti.IsPolymerEnvironment.ae_map_removeNth_withDensity_pointToPointDensity`: consistency of
  the densities.

## References

* T. Alberts, K. Khanin, J. Quastel, *The continuum directed random polymer*, J. Stat. Phys. 154
  (2014), arXiv:1202.4403, §5.1 and Theorem 3.1.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti

open DirectedPolymer

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ β : ℝ}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ}
  {Z : ForwardPair ℝ → Ω → ℝ} {q : ForwardPair ℝ}

/-- **Environments of the continuum directed random polymer.** The random field `Z(x, s; y, t)`,
`s < t`, is a four-parameter field on the line of the equation `∂_t Z = (κ/2) ∂²_x Z + β Z ξ` driven
by the white noise `W`, and almost surely it is continuous and positive at all its arguments. -/
structure IsPolymerEnvironment (κ β : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ) (P : Measure Ω)
    (Z : ForwardPair ℝ → Ω → ℝ) : Prop extends IsLineFourParameterField κ β W P Z where
  /-- Almost surely the field is continuous. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun q ↦ Z q ω
  /-- Almost surely the field is positive. -/
  ae_pos : ∀ᵐ ω ∂P, ∀ q, 0 < Z q ω

/-- **The point-to-point continuum directed random polymer.** For `q = (x, s; y, t)`, the random
measure `Q` on the continuous paths on `[s, t]` is the polymer from `(x, s)` to `(y, t)` in the
environment `Z` driven by the noise `W`: it is a probability measure and a measurable function of
the noise, and almost surely its paths run from `x` to `y` and their positions at any times
`s < s₁ < ⋯ < sₖ < t` have the density `TauCeti.DirectedPolymer.pointToPointDensity`. It is meant
for an environment as in `TauCeti.IsPolymerEnvironment`. -/
structure IsPointToPointPolymer
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ) (P : Measure Ω)
    (Z : ForwardPair ℝ → Ω → ℝ) (q : ForwardPair ℝ)
    (Q : Ω → Measure C(Icc q.val.1.2 q.val.2.2, ℝ)) : Prop where
  /-- The random measure is a measurable function of the noise. -/
  measurable : Measurable[isonormalSigma W] Q
  /-- The random measure is a probability measure. -/
  isProbabilityMeasure : ∀ ω, IsProbabilityMeasure (Q ω)
  /-- Almost surely, almost every path has the given end values. -/
  ae_ae_eval_eq : ∀ᵐ ω ∂P, ∀ᵐ π ∂Q ω,
    π ⟨q.val.1.2, left_mem_Icc.2 q.property.le⟩ = q.val.1.1 ∧
      π ⟨q.val.2.2, right_mem_Icc.2 q.property.le⟩ = q.val.2.1
  /-- Almost surely, the positions at any increasing times strictly between the end times have the
  polymer density. -/
  ae_map_eval_eq : ∀ᵐ ω ∂P, ∀ (k : ℕ) (τ : Fin k → Icc q.val.1.2 q.val.2.2), StrictMono τ →
    (∀ i, (τ i : ℝ) ∈ Ioo q.val.1.2 q.val.2.2) →
      (Q ω).map (fun π i ↦ π (τ i)) = volume.withDensity fun u ↦
        (pointToPointDensity (Z · ω) q.val.1 q.val.2 (fun i ↦ τ i) u : ℝ≥0∞)

namespace IsPointToPointPolymer

variable {Q Q' : Ω → Measure C(Icc q.val.1.2 q.val.2.2, ℝ)}

/-- **Uniqueness of the polymer.** Two polymers with the same end points in the same environment
agree almost surely: almost surely they have the same finite-dimensional laws at the times strictly
between the end times. -/
theorem ae_eq (hQ : IsPointToPointPolymer W P Z q Q) (hQ' : IsPointToPointPolymer W P Z q Q') :
    Q =ᵐ[P] Q' := by
  have hD : Dense (Ioo (⟨q.val.1.2, left_mem_Icc.2 q.property.le⟩ : Icc q.val.1.2 q.val.2.2)
      ⟨q.val.2.2, right_mem_Icc.2 q.property.le⟩) := by
    have : Fact (q.val.1.2 < q.val.2.2) := ⟨q.property⟩
    rw [dense_iff_closure_eq, closure_Ioo (Subtype.coe_ne_coe.1 q.property.ne)]
    exact eq_univ_of_forall fun r ↦ ⟨r.property.1, r.property.2⟩
  filter_upwards [hQ.ae_map_eval_eq, hQ'.ae_map_eval_eq] with ω h h'
  have := hQ'.isProbabilityMeasure ω
  exact continuousMap_measure_ext_of_dense_of_strictMono hD fun k τ hτ hmem ↦
    (h k τ hτ hmem).trans (h' k τ hτ hmem).symm

/-- A measurable random probability measure which agrees almost surely with a polymer is a polymer
too. So a polymer is determined almost surely, but not for every noise. -/
theorem congr (hQ : IsPointToPointPolymer W P Z q Q) (hm : Measurable[isonormalSigma W] Q')
    (hp : ∀ ω, IsProbabilityMeasure (Q' ω)) (h : Q =ᵐ[P] Q') :
    IsPointToPointPolymer W P Z q Q' where
  measurable := hm
  isProbabilityMeasure := hp
  ae_ae_eval_eq := by
    filter_upwards [hQ.ae_ae_eval_eq, h] with ω hω h
    rwa [← h]
  ae_map_eval_eq := by
    filter_upwards [hQ.ae_map_eval_eq, h] with ω hω h
    rwa [← h]

/-- The polymer depends on the environment only up to almost sure equality of the whole field. -/
theorem congr_environment {Z' : ForwardPair ℝ → Ω → ℝ} (hQ : IsPointToPointPolymer W P Z q Q)
    (h : ∀ᵐ ω ∂P, ∀ p, Z p ω = Z' p ω) : IsPointToPointPolymer W P Z' q Q where
  __ := hQ
  ae_map_eval_eq := by
    filter_upwards [hQ.ae_map_eval_eq, h] with ω hω h
    rwa [← funext h]

end IsPointToPointPolymer

namespace IsPolymerEnvironment

/-- **The polymer densities are probability densities.** If the environment almost surely satisfies
the Chapman–Kolmogorov identity, then almost surely the point-to-point densities between any two
points `p`, `q` with `p.2 < q.2`, at any increasing times strictly between theirs, have total mass
`1`. -/
theorem ae_lintegral_pointToPointDensity_eq_one (hZ : IsPolymerEnvironment κ β W P Z)
    (hCK : ∀ᵐ ω ∂P, IsChapmanKolmogorov volume (Z · ω)) :
    ∀ᵐ ω ∂P, ∀ (p q : ℝ × ℝ), p.2 < q.2 → ∀ (k : ℕ) (τ : Fin k → ℝ), StrictMono τ →
      (∀ i, τ i ∈ Ioo p.2 q.2) → ∫⁻ u, pointToPointDensity (Z · ω) p q τ u = 1 := by
  filter_upwards [hCK, hZ.ae_pos] with ω h hpos p q hpq k τ hτ hmem
  exact h.lintegral_pointToPointDensity_eq_one hpos
    (hZ.measurable_uncurry.comp measurable_prodMk_right) hpq hτ hmem

/-- **Consistency of the polymer densities.** If the environment almost surely satisfies the
Chapman–Kolmogorov identity, then almost surely, for any two points and at any increasing times
strictly between theirs, integrating out the position at one time gives the density at the other
times. -/
theorem ae_map_removeNth_withDensity_pointToPointDensity (hZ : IsPolymerEnvironment κ β W P Z)
    (hCK : ∀ᵐ ω ∂P, IsChapmanKolmogorov volume (Z · ω)) :
    ∀ᵐ ω ∂P, ∀ (p q : ℝ × ℝ) (k : ℕ) (τ : Fin (k + 1) → ℝ), StrictMono τ →
      (∀ i, τ i ∈ Ioo p.2 q.2) → ∀ i : Fin (k + 1),
        (volume.withDensity fun u ↦ (pointToPointDensity (Z · ω) p q τ u : ℝ≥0∞)).map
            i.removeNth =
          volume.withDensity
            fun u ↦ (pointToPointDensity (Z · ω) p q (i.removeNth τ) u : ℝ≥0∞) := by
  filter_upwards [hCK, hZ.ae_pos] with ω h hpos p q k τ hτ hmem i
  exact h.map_removeNth_withDensity_pointToPointDensity hpos
    (hZ.measurable_uncurry.comp measurable_prodMk_right) hτ hmem i

end IsPolymerEnvironment

end TauCeti
