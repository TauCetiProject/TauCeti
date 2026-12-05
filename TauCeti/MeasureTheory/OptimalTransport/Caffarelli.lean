/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Aleksandrov
import TauCeti.Analysis.Convex.MongeAmpere.StrictConvexity

/-!
# Caffarelli's strict convexity of Brenier potentials

Let `X` be a bounded open set and `Y` a bounded convex set in a finite-dimensional real inner
product space `E` with an additive Haar measure `ρ`, and let `μ = (ρ.restrict X).withDensity f` and
`ν = (ρ.restrict Y).withDensity g` be probability laws with densities pinched between positive
constants, `λ ≤ f ≤ Λ` on `X` and `m ≤ g ≤ M` on `Y`. An optimal quadratic transport map from `μ`
to `ν` is the gradient of a convex potential `u` whose Aleksandrov Monge–Ampère measure is pinched
between `λ / M` and `Λ / m` on every open convex `Ω ⊆ X`
(`TauCeti.exists_mongeAmpereMeasure_ite_bounds_of_isKantorovichOptimalTransportMap`). Caffarelli's
strict convexity theorem (`TauCeti.subsingleton_of_isBounded_of_smul_le_mongeAmpereMeasure`) then
says that `u` is strictly convex on each such `Ω`: an affine function below `u` on `Ω` touches it
on at most one point, as soon as the contact set is compactly contained in `Ω`.

## Main statements

* `TauCeti.exists_ae_eq_gradient_and_subsingleton_of_isKantorovichOptimalTransportMap` — **local
  strict convexity of the Brenier potential** for a convex target.

## References

* L. A. Caffarelli, *The regularity of mappings with a convex potential*, J. Amer. Math. Soc. 5
  (1992), 99–104.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580, Proposition 2.17, p. 16, and
  Theorem 3.3, pp. 25–26.
-/

public section

open MeasureTheory Measure Set
open scoped Gradient NNReal ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure]

/-- **Local strict convexity of the Brenier potential** (Caffarelli). Let `X` be bounded and
open, `Y` bounded and convex, `0 < λ` and `0 < m`, with `λ ≤ f ≤ Λ` almost everywhere on `X` and
`m ≤ g ≤ M` almost everywhere on `Y`, where `μ = (ρ.restrict X).withDensity f` is a probability
measure. Any optimal quadratic transport map `T` from `μ` to `ν = (ρ.restrict Y).withDensity g`
agrees `ρ.restrict X`-almost everywhere with the gradient of a convex `u : E → EReal` (never `⊥`),
finite on a neighbourhood of `X`, that is strictly convex on every open convex `Ω ⊆ X`: if an
affine function `ℓ + c` lies below `u` on `Ω` and its contact set
`{y ∈ Ω | u y = ℓ y + c}` is bounded with closure inside `Ω`, then the contact set has at most one
point. -/
theorem exists_ae_eq_gradient_and_subsingleton_of_isKantorovichOptimalTransportMap
    {X Y : Set E} {f g : E → ℝ≥0∞} {T : E → E} {lam Lam m M : ℝ≥0}
    (hX : IsOpen X) (hXb : Bornology.IsBounded X)
    (hY : Convex ℝ Y) (hYb : Bornology.IsBounded Y)
    (hf : AEMeasurable f (ρ.restrict X)) (hg : Measurable g)
    (hlam : 0 < lam) (hm : 0 < m)
    (hflo : ∀ᵐ x ∂ρ.restrict X, (lam : ℝ≥0∞) ≤ f x)
    (hfhi : ∀ᵐ x ∂ρ.restrict X, f x ≤ Lam)
    (hglo : ∀ᵐ y ∂ρ.restrict Y, (m : ℝ≥0∞) ≤ g y)
    (hghi : ∀ᵐ y ∂ρ.restrict Y, g y ≤ M)
    [IsProbabilityMeasure ((ρ.restrict X).withDensity f)]
    (hT : IsKantorovichOptimalTransportMap (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((ρ.restrict X).withDensity f) ((ρ.restrict Y).withDensity g) T) :
    ∃ u : E → EReal, Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ (∀ x, u x ≠ ⊥) ∧
      (T =ᵐ[ρ.restrict X] ∇ fun x => (u x).toReal) ∧ X ⊆ interior {x | u x ≠ ⊤} ∧
      ∀ Ω : Set E, IsOpen Ω → Convex ℝ Ω → Ω ⊆ X → ∀ (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ),
        (∀ y ∈ Ω, ℓ y + c ≤ (u y).toReal) →
        Bornology.IsBounded {y ∈ Ω | (u y).toReal = ℓ y + c} →
        closure {y ∈ Ω | (u y).toReal = ℓ y + c} ⊆ Ω →
        {y ∈ Ω | (u y).toReal = ℓ y + c}.Subsingleton := by
  obtain ⟨hpos, u, hconv, -, hbot, hTu, -, hXD, -, -, -, hpinch⟩ :=
    exists_mongeAmpereMeasure_ite_bounds_of_isKantorovichOptimalTransportMap hX hXb hY hYb hf hg
      hlam hm hflo hfhi hglo hghi hT
  refine ⟨u, hconv, hbot, hTu, hXD, fun Ω hΩ hΩc hΩX ℓ c hℓ hb hcl => ?_⟩
  classical
  obtain ⟨hlo, hhi⟩ := hpinch Ω hΩ hΩc hΩX
  exact subsingleton_of_isBounded_of_smul_le_mongeAmpereMeasure ρ hΩ hpos hlo hhi hℓ hb hcl

end TauCeti
