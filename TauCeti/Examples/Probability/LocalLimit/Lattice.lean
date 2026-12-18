/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Lattice
public import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# The span hypothesis of the lattice local limit theorem is needed

For Rademacher summands, with law `Ber(1, -1, p)` on `{-1, 1}`, the conclusion of
`TauCeti.Probability.localLimit_lattice` fails: their law is carried by `1 + 2ℤ`, so it does not
have maximal span one, and `TauCeti.Probability.hasMaximalSpanOne_of_localLimit_lattice` applies
because the summands are bounded, hence square integrable.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval Filter

namespace TauCeti.Examples.LocalLimitLattice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : I}

/-- For identically distributed Rademacher summands, `√n · P(Sₙ = k)` is not uniformly
approximated by the normal density at `(k - n m) / √n`. -/
example (X : ℕ → Ω → ℤ) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlaw : P.map (X 0) = Ber((1 : ℤ), -1, p)) :
    ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |√(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
          gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
            ((k - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ))| ≤ ε := by
  have hreal : HasLaw (fun ω ↦ (X 0 ω : ℝ)) Ber((1 : ℝ), -1, p) P := by
    refine ⟨(measurable_of_countable _).comp_aemeasurable (hident 0).aemeasurable_fst, ?_⟩
    rw [show (fun ω ↦ (X 0 ω : ℝ)) = (Int.cast : ℤ → ℝ) ∘ X 0 from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable
        (hident 0).aemeasurable_fst, hlaw, map_bernoulliMeasure]
    simp
  have hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P :=
    hreal.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_bernoulliMeasure _ _ _ _))
  intro h
  have := hasMaximalSpanOne_of_localLimit_lattice X hident hX h
  rw [hlaw, Measure.hasMaximalSpanOne_bernoulliMeasure_iff] at this
  norm_num at this

end TauCeti.Examples.LocalLimitLattice
