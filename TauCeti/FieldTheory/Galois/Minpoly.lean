/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic

import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.Algebra.Ring.Action.End
import TauCeti.RingTheory.Invariant.Minpoly

/-!
# The minimal polynomial of a primitive element of a Galois extension

Let `L/K` be a finite Galois extension and let `x` generate `L` over `K`. The Galois group acts
freely on `x`, so the conjugates `σ x` for `σ ∈ Gal(L/K)` are exactly the roots of `minpoly K x`,
each once, and

`(minpoly K x).map (algebraMap K L) = ∏ σ : Gal(L/K), (X - C (σ x))`.

The derivative at `x` satisfies

`(minpoly K x)' (x) = ∏_{σ ≠ 1} (x - σ x)`.

These are the primitive-element cases of the formulas for an injective orbit map in
`TauCeti.RingTheory.Invariant.Minpoly`.

This is the form in which the derivative of the minimal polynomial enters the theory of the
different: for a Galois extension of local fields it expresses the different exponent as a sum
of valuations `v (σ x - x)` over the nontrivial automorphisms.

## Main results

* `TauCeti.minpoly_map_eq_prod_X_sub_C_of_adjoin_eq_top`: the minimal polynomial of a primitive
  element is, in `L[X]`, the product of `X - C (σ x)` over the Galois group.
* `TauCeti.aeval_derivative_minpoly_eq_prod_of_adjoin_eq_top`: its derivative at `x` is the
  product of `x - σ x` over the nontrivial automorphisms.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter III, §6 and Chapter IV, §1.
-/

public section

open Polynomial IntermediateField

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- The image in `L[X]` of the minimal polynomial of a primitive element `x` of a finite Galois
extension `L/K` is `∏ σ : Gal(L/K), (X - C (σ x))`. -/
theorem minpoly_map_eq_prod_X_sub_C_of_adjoin_eq_top {x : L} (hx : K⟮x⟯ = ⊤) :
    (minpoly K x).map (algebraMap K L) = ∏ σ : L ≃ₐ[K] L, (X - C (σ x)) := by
  have hinj := smul_left_injective_of_adjoin_singleton_eq_top (G := Gal(L/K))
    (IntermediateField.adjoin_eq_top_iff.mp hx)
  simpa only [_root_.MulSemiringAction.charpoly_eq, AlgEquiv.smul_def] using
    MulSemiringAction.map_minpoly_eq_charpoly_of_smul_left_injective (R := K) (G := Gal(L/K)) hinj

/-- The derivative of the minimal polynomial of a primitive element `x` of a finite Galois
extension, evaluated at `x`, is `∏_{σ ≠ 1} (x - σ x)`. -/
theorem aeval_derivative_minpoly_eq_prod_of_adjoin_eq_top [DecidableEq (L ≃ₐ[K] L)] {x : L}
    (hx : K⟮x⟯ = ⊤) :
    aeval x (derivative (minpoly K x)) =
      ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (x - σ x) := by
  have hinj := smul_left_injective_of_adjoin_singleton_eq_top (G := Gal(L/K))
    (IntermediateField.adjoin_eq_top_iff.mp hx)
  simpa only [AlgEquiv.smul_def] using
    MulSemiringAction.aeval_derivative_minpoly_eq_prod_of_smul_left_injective
      (R := K) (G := Gal(L/K)) hinj

end TauCeti
