/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Flat

import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Invariants over a Dedekind domain and change of coefficients

Let `A` be a comodule algebra over a bialgebra `H`. Each coefficient algebra `S` has a canonical map
from `S ⊗ A^{co H}` to the invariants of `S ⊗ A`
(`TauCeti.ComoduleAlgebra.coinvariantsScalarExtension`). It is an isomorphism for flat `S`. This
file proves that it is injective for all `S` if `R` is a Dedekind domain and `H` and `A` are
flat. It is not surjective in general: for the group of order two that acts on `ℤ[x]` by `x ↦ -x`,
the element `x` is invariant modulo `2`, and it is not the image of an invariant polynomial.

The algebra of invariants of a flat comodule algebra over a Dedekind domain is flat by the instances
of Mathlib, because it is torsion-free.

## Main results

* `TauCeti.ComoduleAlgebra.coinvariantsScalarExtension_injective`: the canonical map is injective.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1 and Theorem VIII.5.2](https://arxiv.org/abs/2102.13459)
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.4.18
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

variable (R H A : Type*) [CommRing R] [IsDedekindDomain R] [Ring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [Module.Flat R A] [ComoduleAlgebra R H A]

/-- **Invariants and change of coefficients.** For a flat bialgebra `H` and a flat comodule algebra
`A` over a Dedekind domain, the canonical map from the scalar extension of the invariants to the
invariants of the scalar extension is injective for every coefficient algebra. -/
theorem coinvariantsScalarExtension_injective [Module.Flat R H] (S : Type*) [CommRing S]
    [Algebra R S] : Function.Injective (coinvariantsScalarExtension R H A S) := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  have hinj : Function.Injective
      ((Subalgebra.toSubmodule (coinvariants R H A)).subtype.lTensor S) := by
    rw [toSubmodule_coinvariants]
    exact Comodule.lTensor_subtype_fixedSubcomodule_injective R H A S
  have h : Subtype.val ∘ coinvariantsScalarExtension R H A S =
      (Subalgebra.toSubmodule (coinvariants R H A)).subtype.lTensor S := by
    funext z
    rw [Function.comp_apply, coe_coinvariantsScalarExtension]
    exact congrFun (Subalgebra.coe_lTensor_val_eq_lTensor_subtype (S := S) (R' := S)
      (coinvariants R H A)) z
  refine Function.Injective.of_comp (f := Subtype.val) ?_
  rw [h]
  exact hinj

end TauCeti.ComoduleAlgebra
