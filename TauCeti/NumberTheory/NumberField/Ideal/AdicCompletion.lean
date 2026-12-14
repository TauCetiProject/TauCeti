/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Valuations of rational primes in adic completions

The valuation of a rational prime in a number field completion is determined by its
ramification index.
-/

public section

open NumberField Ideal

namespace IsDedekindDomain.HeightOneSpectrum

/-- The valuation of a rational prime in a completion above it is `exp (-e)`, where `e`
is the ramification index over the rational integers. -/
theorem valued_natCast_eq_exp_neg_ramificationIdx {K : Type*} [Field K]
    [NumberField K] {p : ℕ} (w : HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver (span {(p : ℤ)})] :
    Valued.v (p : w.adicCompletion K) = WithZero.exp (-(w.asIdeal.ramificationIdx ℤ : ℤ)) := by
  calc
    Valued.v (p : w.adicCompletion K) =
        Valued.v (algebraMap (𝓞 K) (w.adicCompletion K) (p : 𝓞 K)) := by simp only [map_natCast]
    _ = w.valuation K (p : 𝓞 K) := w.valuedAdicCompletion_eq_valuation (K := K) (p : 𝓞 K)
    _ = w.intValuation (p : 𝓞 K) := w.valuation_of_algebraMap (K := K) (p : 𝓞 K)
    _ = _ := w.intValuation_natCast_eq_exp_neg_ramificationIdx

end IsDedekindDomain.HeightOneSpectrum
