/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import TauCeti.Probability.RandomClosedSet.Selection.Expectation
import TauCeti.MeasureTheory.Integral.Lyapunov

/-!
# Convexity of the selection expectation

The selection expectation `E X` of a set-valued map `X` (the closure of the set of means of its
integrable selections, `MeasureTheory.Measure.selectionExpectation`) need not be convex: on a
one-point probability space the deterministic set `{0, 1} ⊆ ℝ` is its own selection expectation.
It is convex in two cases: when `X` is almost surely convex
(`MeasureTheory.Measure.convex_selectionExpectation_of_ae_convex`), and when the underlying
finite measure has no atoms and the values lie in a finite-dimensional space, whatever the
shape of `X`. In the second case the set of means itself is convex: for two integrable
selections `ξ₁, ξ₂` and `t ∈ [0, 1]`, Lyapunov's theorem applied to the integrable map
`ω ↦ (ξ₁ ω, ξ₂ ω)` gives an event `A` with `∫ ω in A, ξᵢ ω ∂P = t • ∫ ω, ξᵢ ω ∂P` for both `i`,
and the selection equal to `ξ₁` on `A` and to `ξ₂` off `A` has mean `t • E ξ₁ + (1 - t) • E ξ₂`.

For an almost surely nonempty, integrably bounded random closed set `Z` of a proper real inner
product space, the selection expectation is nonempty and compact with support function the mean
support function `u ↦ E h_Z(u)` (`MeasureTheory.Measure.selectionExpectation_spec`). In either of
the two cases above it is therefore the unique nonempty compact convex set with that support
function, since a nonempty bounded closed convex set is determined by its support function
(`Set.eq_of_realSupportFunction_eq`).

## Main results

* `MeasureTheory.Measure.convex_image_integral_integrableSelections`: for a finite measure without
  atoms and values in a finite-dimensional real normed space, the set of means of the integrable
  selections of any set-valued map is convex.
* `MeasureTheory.Measure.convex_selectionExpectation_of_noAtoms`: the selection expectation is then
  convex.
* `MeasureTheory.Measure.convex_selectionExpectation`: the selection expectation of an almost
  surely nonempty, integrably bounded random closed set that is almost surely convex, or taken
  for a measure without atoms, is convex, and every nonempty compact convex set whose support
  function is the mean support function equals it. That the selection expectation is itself such a
  set is `MeasureTheory.Measure.selectionExpectation_spec`.

## References

* I. Molchanov, *Theory of Random Sets*, 2nd ed., Springer, Probability Theory and Stochastic
  Modelling 87, 2017, §2.1.2: Example 2.1.23 and Proposition 2.1.25 (ii), p. 238–239,
  Theorem 2.1.30, p. 243, and Theorem 2.1.35, p. 247.
-/

public section

open Set TopologicalSpace

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Ω → Set E}

/-- For a finite measure without atoms and values in a finite-dimensional real normed space, the
set of means of the integrable selections of a set-valued map is convex, whatever the shape of
its values. -/
theorem convex_image_integral_integrableSelections [IsFiniteMeasure P] [NoAtoms P] :
    Convex ℝ ((fun ξ : Ω → E ↦ ∫ ω, ξ ω ∂P) '' P.integrableSelections X) := by
  classical
  rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩ a b ha hb hab
  have hξi := (mem_integrableSelections_iff.1 hξ).1
  have hηi := (mem_integrableSelections_iff.1 hη).1
  -- Lyapunov's theorem for `(ξ, η)` splits off the fraction `a` of both means on one event `B`.
  obtain ⟨B, -, hBm, hB⟩ := (hξi.prodMk hηi).exists_measurableSet_subset_setIntegral_eq_smul
    MeasurableSet.univ (t := a) ⟨ha, hab ▸ le_add_of_nonneg_right hb⟩
  rw [setIntegral_univ, integral_pair hξi.integrableOn hηi.integrableOn, integral_pair hξi hηi,
    Prod.smul_mk, Prod.mk.injEq] at hB
  refine ⟨B.piecewise ξ η, piecewise_mem_integrableSelections hBm.nullMeasurableSet hξ hη, ?_⟩
  dsimp only
  rw [integral_piecewise hBm hξi.integrableOn hηi.integrableOn, setIntegral_compl hBm hηi, hB.1,
    hB.2, eq_sub_of_add_eq' hab, sub_smul, one_smul]

/-- For a finite measure without atoms and values in a finite-dimensional real normed space, the
selection expectation of a set-valued map is convex, whatever the shape of its values. -/
theorem convex_selectionExpectation_of_noAtoms [IsFiniteMeasure P] [NoAtoms P] :
    Convex ℝ (P.selectionExpectation X) := by
  rw [selectionExpectation_def]
  exact convex_image_integral_integrableSelections.closure

end FiniteDimensional

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {Z : Ω → Closeds E}

attribute [local instance] TauCeti.fellMeasurableSpace

/-- **Convexity and uniqueness of the selection expectation.** In a proper real inner product
space, let `Z` be an almost surely nonempty, integrably bounded random closed set, and suppose that
`Z` is almost surely convex or that the finite measure `P` has no atoms. Then the selection
expectation of `Z` is convex, and every nonempty compact convex set whose support function is the
mean support function `u ↦ ∫ ω, h_{Z ω}(u) ∂P` equals it. The existence half, that the selection
expectation is itself nonempty and compact with this support function, is
`MeasureTheory.Measure.selectionExpectation_spec`. -/
theorem convex_selectionExpectation [IsFiniteMeasure P] (hZ : Measurable Z)
    (hne : ∀ᵐ ω ∂P, (Z ω : Set E).Nonempty) (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E))
    (h : (∀ᵐ ω ∂P, Convex ℝ (Z ω : Set E)) ∨ NoAtoms P) :
    Convex ℝ (P.selectionExpectation fun ω ↦ (Z ω : Set E)) ∧
      ∀ K : Set E, IsCompact K → Convex ℝ K → K.Nonempty →
        (∀ u, K.realSupportFunction u = ∫ ω, (Z ω : Set E).realSupportFunction u ∂P) →
        K = P.selectionExpectation fun ω ↦ (Z ω : Set E) := by
  have hconv : Convex ℝ (P.selectionExpectation fun ω ↦ (Z ω : Set E)) := by
    rcases h with h | h
    · exact convex_selectionExpectation_of_ae_convex h
    · have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
      exact convex_selectionExpectation_of_noAtoms
  borelize E
  obtain ⟨hEne, hEc, hEu⟩ := selectionExpectation_spec hZ hne hb
  refine ⟨hconv, fun K hK hKv hKne hKu ↦ ?_⟩
  refine Set.eq_of_realSupportFunction_eq hKne hK.isBounded hK.isClosed hKv hEne hEc.isBounded
    hEc.isClosed hconv (funext fun u ↦ ?_)
  rw [hKu u, (hEu u).2]

end InnerProductSpace

end MeasureTheory.Measure
