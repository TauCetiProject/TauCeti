/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.AlgebraicGeometry.AdicSpace.PatchPresentation

/-!
# Patch clopen polynomial conditions on the valuation spectrum

For a fixed polynomial and point, the integral-coefficient, integral-point, maximal-ideal
value, and unit-derivative conditions form a clopen set. This gives a clopen neighbourhood
of any valuation at which the point is an approximate simple root.

## Main result

* `isClopen_patchTopology_setOf_eval_mem_nonunits_and_valuation_eval_derivative_eq_one`.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Lemma 3.9(1).
-/

public section

open Polynomial

namespace TauCeti.ValuationSpectrum

variable {F : Type*} [Field F]

/-- For a polynomial `p` over the field `F` and a point `x : F`, the valuations of `F`
at which `p` has integral coefficients, `x` is integral, `p(x)` lies in the maximal ideal,
and `p′(x)` has valuation one form a patch clopen set in the valuation spectrum. -/
theorem isClopen_patchTopology_setOf_eval_mem_nonunits_and_valuation_eval_derivative_eq_one
    (p : F[X]) (x : F) :
    @IsClopen (Spv F) (patchTopology F)
      {w : Spv F | (∀ n, p.coeff n ∈ w.valuation.valuationSubring) ∧
        x ∈ w.valuation.valuationSubring ∧
        p.eval x ∈ w.valuation.valuationSubring.nonunits ∧
        w.valuation.valuationSubring.valuation ((derivative p).eval x) = 1} := by
  let _ := patchTopology F
  have hset : {w : Spv F | (∀ n, p.coeff n ∈ w.valuation.valuationSubring) ∧
        x ∈ w.valuation.valuationSubring ∧
        p.eval x ∈ w.valuation.valuationSubring.nonunits ∧
        w.valuation.valuationSubring.valuation ((derivative p).eval x) = 1} =
      (⋂ n ∈ p.support, {w : Spv F | p.coeff n ∈ w.valuation.valuationSubring}) ∩
        {w : Spv F | x ∈ w.valuation.valuationSubring} ∩
        {w : Spv F | p.eval x ∈ w.valuation.valuationSubring.nonunits} ∩
        {w : Spv F | w.valuation.valuationSubring.valuation ((derivative p).eval x) = 1} := by
    ext w
    have hc : (∀ n ∈ p.support, p.coeff n ∈ w.valuation.valuationSubring) ↔
        ∀ n, p.coeff n ∈ w.valuation.valuationSubring := by
      refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
      by_cases hn : n ∈ p.support
      · exact h n hn
      · rw [Polynomial.notMem_support_iff.mp hn]
        exact Subring.zero_mem _
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc, hc]
  rw [hset]
  refine ((IsClopen.inter ?_ ?_).inter ?_).inter ?_
  · exact Set.Finite.isClopen_biInter p.support.finite_toSet fun n _ ↦
      isClopen_patchTopology_setOf_mem_valuationSubring _
  · exact isClopen_patchTopology_setOf_mem_valuationSubring _
  · exact isClopen_patchTopology_setOf_mem_nonunits _
  · exact isClopen_patchTopology_setOf_valuation_eq_one _

end TauCeti.ValuationSpectrum
