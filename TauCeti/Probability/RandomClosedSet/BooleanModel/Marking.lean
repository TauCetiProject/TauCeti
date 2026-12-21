/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.RandomClosedSet.BooleanModel.Basic
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Marking

/-!
# The Boolean model by independent marking

Let `X n`, `n < κ`, be an enumeration of a Poisson process with intensity `Λ`, and let `G n` be
independent marks with common law `Q`, independent of the enumeration `(κ, X)`. Then the pairs
`(X n, G n)`, `n < κ`, form a Poisson process with intensity `Λ ⊗ Q`. For stationary germs in `ℝ^d`
and nonempty compact grains with finite mean parallel volumes this process is a Boolean model.

The proof conditions on the enumeration: given `(κ, X)`, the law of the germ-grain measure is the
independent marking of the occurrences `X n`, `n < κ`, to which the Poisson marking theorem
`TauCeti.Probability.IsPoissonRandomMeasure.bind_optionalTupleMarking` applies.

## Main results

* `TauCeti.isBooleanModel_of_iIndep`: stationary Poisson germs and independent identically
  distributed grains, independent of the germs, form a Boolean model. Independence is stated as a
  product form of the joint law.
* `TauCeti.isBooleanModel_of_indepFun`: the same with independence stated by `IndepFun` and
  `iIndepFun`.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008,
  (9.3)–(9.4), p. 379.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 5.6 and Definition 17.1.
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace TauCeti.Probability
open scoped ENNReal Pointwise

namespace TauCeti

section Model

attribute [local instance] TauCeti.compactsMeasurableSpace

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
  {Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}

/-- **The Boolean model by independent marking.** Stationary Poisson germs with intensity `γ` and
independent grains with common law `Q`, independent of the germs, form a Boolean model when the
mean parallel volumes of the grains are finite. Independence is the product form of the joint law
of the enumerated germs and the sequence of grains. -/
theorem isBooleanModel_of_iIndep [IsProbabilityMeasure Q] (hγ : 0 < γ)
    (hX : ∀ n, Measurable fun ω ↦ X ω n)
    (hG : ∀ n, Measurable fun ω ↦ G ω n)
    (hN : IsPoissonRandomMeasure P
      (fun ω ↦ Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n) else 0)
      (ENNReal.ofReal γ • (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (hind : P.map (fun ω ↦ ((κ ω, X ω), G ω)) =
      (P.map fun ω ↦ (κ ω, X ω)).prod (Measure.infinitePi fun _ : ℕ ↦ Q))
    (hQ : ∀ C : Set (EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) + C) ∂Q < ∞) :
    IsBooleanModel P κ X G γ Q where
  intensity_pos := hγ
  isProbabilityMeasure_grain := inferInstance
  measurable_count := MeasureTheory.measurable_count_of_measurable_sum_dirac hN.measurable
  measurable_germ := hX
  measurable_grain := hG
  poisson := by
    rw [funext (germGrainMeasure_def κ X G)]
    exact isPoissonRandomMeasure_germGrainMeasure hX hG hN hind
  meanVolume_lt_top := hQ

/-- The Boolean model by independent marking, with independence of random variables: the grains
are mutually independent with common law `Q`, and their sequence is independent of the enumerated
germs `(κ, X)`. -/
theorem isBooleanModel_of_indepFun (hγ : 0 < γ)
    (hX : ∀ n, Measurable fun ω ↦ X ω n)
    (hG : ∀ n, Measurable fun ω ↦ G ω n)
    (hN : IsPoissonRandomMeasure P
      (fun ω ↦ Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n) else 0)
      (ENNReal.ofReal γ • (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (hind : IndepFun (fun ω ↦ (κ ω, X ω)) G P) (hiind : iIndepFun (fun n ω ↦ G ω n) P)
    (hlaw : ∀ n, P.map (fun ω ↦ G ω n) = Q)
    (hQ : ∀ C : Set (EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) + C) ∂Q < ∞) :
    IsBooleanModel P κ X G γ Q := by
  have : IsProbabilityMeasure Q := by
    rw [← hlaw 0, Measure.isProbabilityMeasure_map_iff (hG 0).aemeasurable]
    infer_instance
  refine isBooleanModel_of_iIndep hγ hX hG hN ?_ hQ
  have hgerm : Measurable fun ω ↦ (κ ω, X ω) :=
    (MeasureTheory.measurable_count_of_measurable_sum_dirac hN.measurable).prodMk
      (Measurable.of_eval hX)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hgerm.aemeasurable
    (Measurable.of_eval hG).aemeasurable).1 hind]
  congr 1
  simpa only [hlaw] using (iIndepFun_iff_map_fun_eq_infinitePi_map hG).1 hiind

end Model

end TauCeti
