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

* `isClopen_patchTopology_setOf_integral_approximate_simple_root`.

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
theorem isClopen_patchTopology_setOf_integral_approximate_simple_root
    (p : F[X]) (x : F) :
    @IsClopen (Spv F) (patchTopology F)
      {w : Spv F | (∀ n, p.coeff n ∈ w.valuation.valuationSubring) ∧
        x ∈ w.valuation.valuationSubring ∧
        p.eval x ∈ w.valuation.valuationSubring.nonunits ∧
        w.valuation.valuationSubring.valuation ((derivative p).eval x) = 1} := by
  classical
  let _ := patchTopology F
  let T := insert x (p.support.image p.coeff)
  have hT : {w : Spv F | (∀ n, p.coeff n ∈ w.valuation.valuationSubring) ∧
        x ∈ w.valuation.valuationSubring} = basicOpenFinset T 1 := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_basicOpenFinset_iff, ← valuation_le_iff, map_one,
      map_zero, not_le, zero_lt_one, and_true, mem_valuationSubring_iff_vle]
    constructor
    · rintro ⟨hp, hx⟩ a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hx
      · obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp ha
        exact hp n
    · intro h
      refine ⟨fun n ↦ ?_, h _ (Finset.mem_insert_self _ _)⟩
      by_cases hn : n ∈ p.support
      · exact h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hn))
      · simp [Polynomial.notMem_support_iff.mp hn]
  convert (isClopen_patchTopology_basicOpenFinset T 1).inter
    ((isClopen_patchTopology_setOf_mem_nonunits (p.eval x)).inter
      (isClopen_patchTopology_setOf_valuation_eq_one ((derivative p).eval x))) using 1
  rw [← hT]
  ext w
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

end TauCeti.ValuationSpectrum
