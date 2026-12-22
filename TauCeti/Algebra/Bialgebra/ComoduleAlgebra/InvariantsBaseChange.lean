/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.TorsionFree
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Invariants that commute with every change of coefficients

Let `A` be a comodule algebra over a bialgebra `H` over a commutative ring `R`. Neither `A` nor `H`
has to be commutative. The algebra of invariants is the kernel of the first Hochschild differential
`a ↦ coact a - a ⊗ 1`. In `ComoduleAlgebra/ScalarExtension.lean`, the flat-cokernel criterion
shows that the canonical map from `S ⊗ A^{co H}` onto the invariants of `S ⊗ A` is surjective.

For flat `H` and `A` and a flat cokernel, the canonical map is an isomorphism over every
commutative ring (`coinvariantsScalarExtensionEquivOfFlatQuotient`). Over a Dedekind domain, the
cokernel is flat if the first Hochschild cohomology `H¹(H, A)` is torsion-free
(`flat_quotient_range_defect`), and the isomorphism applies. In particular, this holds if
`H¹(H, A) = 0`. When `H` is the coordinate algebra of a reductive group over `ℤ_ℓ`, this is the
base change of rings of invariants from `ℤ_ℓ` to `𝔽_ℓ`, for which the change of coefficients is not
flat.

The kernel and flat-cokernel comparisons in `ScalarExtension.lean`, and the isomorphism there,
allow independent universes for `A` and `H`. The result here inherits the Hochschild cohomology
bound `A : Type (max v w)` for `H : Type v`.

## Main results

* `TauCeti.ComoduleAlgebra.flat_quotient_range_defect`: over a Dedekind domain, the cokernel of
  `a ↦ coact a - a ⊗ 1` is flat, for flat `H` and `A` with torsion-free `H¹`. So the invariants
  commute with every change of coefficients.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1 and Theorem VIII.5.2](https://arxiv.org/abs/2102.13459)
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §4.18.
-/

public section

open scoped TensorProduct

universe u v w

namespace TauCeti

namespace ComoduleAlgebra

open Comodule

/-- Over a Dedekind domain, for flat `H` and `A` with torsion-free `H¹(H, A)`, the cokernel of
`a ↦ coact a - a ⊗ 1` is flat. This is the hypothesis of
`coinvariantsScalarExtensionEquivOfFlatQuotient`, so for every coefficient algebra `S` the canonical
map from `S ⊗ A^{co H}` to the invariants of `S ⊗ A` is an isomorphism of `S`-algebras. -/
theorem flat_quotient_range_defect (R : Type u) (H : Type v) (A : Type (max v w)) [CommRing R]
    [IsDedekindDomain R] [Semiring H] [Bialgebra R H] [Ring A] [Algebra R A] [ComoduleAlgebra R H A]
    [Module.Flat R H] [Module.Flat R A]
    [Module.IsTorsionFree R (Cohomology.cohomology.{u, v, w} R H A 1)] :
    Module.Flat R ((A ⊗[R] H) ⧸ LinearMap.range (defect R H A)) := by
  rw [← hochschildDifferential_zero_eq_defect.{u, v, max v w} R H A]
  have := Cohomology.isTorsionFree_quotient_range_hochschildDifferential_zero.{u, v, w} R H A
  -- The module `hochschildCochains R H A 1` is `A ⊗[R] H` by definition.
  exact inferInstanceAs (Module.Flat R (hochschildCochains.{u, v, max v w} R H A 1 ⧸
    LinearMap.range (hochschildDifferential.{u, v, max v w} R H A 0)))

end ComoduleAlgebra

end TauCeti
