/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Flat

import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Invariants over a Dedekind domain and change of coefficients

Let `A` be a comodule algebra over a bialgebra `H`. Each coefficient algebra `S` has a canonical map
from `S ⊗ A^{co H}` to the invariants of `S ⊗ A`
(`TauCeti.ComoduleAlgebra.coinvariantsScalarExtension`). It is an isomorphism for flat `S`. This
file proves that it is injective for all `S` if `R` is a Dedekind domain and `H` and `A` are
flat. It is not surjective in general: for the group of order two that acts on `ℤ[x]` by `x ↦ -x`,
the element `x` is invariant modulo `2`, and it is not the image of an invariant polynomial.

## Main results

* `TauCeti.ComoduleAlgebra.flat_coinvariants`: the algebra of invariants is flat.
* `TauCeti.ComoduleAlgebra.coinvariantsScalarExtension_injective`: the canonical map is injective.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1 and Theorem VIII.5.2](https://arxiv.org/abs/2102.13459)
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.4.18
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

variable (R H A : Type*) [CommRing R] [IsDedekindDomain R] [CommRing H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [Module.Flat R A] [ComoduleAlgebra R H A]

/-- The algebra of invariants of a flat comodule algebra over a Dedekind domain is flat. -/
instance flat_coinvariants : Module.Flat R (coinvariants R H A) :=
  inferInstanceAs (Module.Flat R (Subalgebra.toSubmodule (coinvariants R H A)))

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
    induction z with
    | tmul s a =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearMap.lTensor_tmul]
      exact congrArg (s ⊗ₜ[R] ·) (Subalgebra.val_apply _ a)
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  refine Function.Injective.of_comp (f := Subtype.val) ?_
  rw [h]
  exact hinj

end TauCeti.ComoduleAlgebra
