/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

import TauCeti.LinearAlgebra.Matrix.Charpoly.Block

/-!
# The characteristic polynomial along a direct sum decomposition

If an endomorphism preserves every summand of an internal direct sum decomposition, then its
characteristic polynomial is the product of those of its restrictions to the summands. In a basis
adapted to the decomposition its matrix is block-diagonal. For endomorphisms acting coordinatewise
on a product see `LinearMap.charpoly_piMap`.

The statements and proofs are adapted from `LinearMap.trace_eq_sum_trace_restrict` and
`LinearMap.trace_eq_sum_trace_restrict'` in Mathlib's `Mathlib.Algebra.DirectSum.LinearMap`, by
Oliver Nash.

## Main results

* `LinearMap.charpoly_eq_prod_charpoly_restrict`: the characteristic polynomial along a finite
  direct sum decomposition.
* `LinearMap.charpoly_eq_prod_charpoly_restrict'`: the same for an arbitrary index type and finitely
  many nonzero summands.
-/

public section

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] {ι : Type*} [DecidableEq ι] {N : ι → Submodule R M}
  [∀ i, Module.Free R (N i)] [∀ i, Module.Finite R (N i)]

/-- **The characteristic polynomial along a direct sum decomposition.** If an endomorphism
preserves every summand of a finite internal direct sum decomposition, then its characteristic
polynomial is the product of the characteristic polynomials of its restrictions. -/
theorem charpoly_eq_prod_charpoly_restrict [Fintype ι] (h : DirectSum.IsInternal N)
    {f : Module.End R M} (hf : ∀ i, Set.MapsTo f (N i) (N i)) :
    f.charpoly = ∏ i, (f.restrict (hf i)).charpoly := by
  let b (i : ι) := Module.Free.chooseBasis R (N i)
  rw [← charpoly_toMatrix f (h.collectedBasis b),
    toMatrix_directSum_collectedBasis_eq_blockDiagonal' h h b b hf,
    Matrix.charpoly_blockDiagonal']
  simp only [charpoly_toMatrix]

/-- The characteristic polynomial along a direct sum decomposition with finitely many nonzero
summands, as a product over the nonzero summands. -/
theorem charpoly_eq_prod_charpoly_restrict' (h : DirectSum.IsInternal N)
    (hN : {i | N i ≠ ⊥}.Finite) {f : Module.End R M} (hf : ∀ i, Set.MapsTo f (N i) (N i)) :
    f.charpoly = ∏ i ∈ hN.toFinset, (f.restrict (hf i)).charpoly := by
  let _ : Fintype {i // N i ≠ ⊥} := hN.fintype
  rw [← Finset.prod_coe_sort,
    charpoly_eq_prod_charpoly_restrict (DirectSum.isInternal_ne_bot_iff.mpr h) (hf ·)]
  exact Fintype.prod_equiv hN.subtypeEquivToFinset _ _ fun i ↦ rfl

end LinearMap
