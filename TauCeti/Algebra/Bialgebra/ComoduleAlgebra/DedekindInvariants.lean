/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension

/-!
# Invariants over a Dedekind domain and change of coefficients

Let `A` be a comodule algebra over a bialgebra `H`. Each coefficient algebra `S` has a canonical map
from `S ⊗ A^{co H}` to the invariants of `S ⊗ A`
(`TauCeti.ComoduleAlgebra.coinvariantsScalarExtension`). It is an isomorphism for flat `S`. If the
quotient of `A` by the invariants is flat, the map is injective for all `S`
(`TauCeti.ComoduleAlgebra.coinvariantsScalarExtension_injective`). This file proves that the
quotient is flat if `R` is a Dedekind domain and `H` and `A` are flat. The map is not surjective in
general: for the group of order two that acts on `ℤ[x]` by `x ↦ -x`, the element `x` is invariant
modulo `2`, and it is not the image of an invariant polynomial.

The map is an isomorphism for every `S` if also the cokernel of `a ↦ coact a - a ⊗ 1` is flat
(`TauCeti.ComoduleAlgebra.coinvariantsScalarExtensionEquivOfFlatQuotient`). Over a Dedekind domain,
the cokernel is flat if the first Hochschild cohomology `H¹(H, A)` is torsion-free
(`TauCeti.Comodule.flat_quotient_range_coactSubTmulOne`), in particular if `H¹(H, A) = 0`. When `H`
is the coordinate algebra of a reductive group over `ℤ_ℓ`, this gives the base change of rings of
invariants from `ℤ_ℓ` to `𝔽_ℓ`, for which the change of coefficients is not flat.

The algebra of invariants of a flat comodule algebra over a Dedekind domain is flat by the instances
of Mathlib, because it is torsion-free.

## Main results

* `TauCeti.ComoduleAlgebra.flat_quotient_coinvariants`: the quotient by the invariants is flat, so
  `coinvariantsScalarExtension_injective` applies.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1 and Theorem VIII.5.2](https://arxiv.org/abs/2102.13459)
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.4.18
-/

public section

namespace TauCeti.ComoduleAlgebra

variable (R H A : Type*) [CommRing R] [IsDedekindDomain R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [Module.Flat R A] [ComoduleAlgebra R H A]

/-- For a flat bialgebra `H` and a flat comodule algebra `A` over a Dedekind domain, the quotient of
`A` by the invariants is flat. So the canonical map from the scalar extension of the invariants to
the invariants of the scalar extension is injective for every coefficient algebra, by
`coinvariantsScalarExtension_injective`. -/
instance flat_quotient_coinvariants [Module.Flat R H] :
    Module.Flat R (A ⧸ Subalgebra.toSubmodule (coinvariants R H A)) := by
  rw [toSubmodule_coinvariants]
  infer_instance

end TauCeti.ComoduleAlgebra
