/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.DedekindInvariants
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.TorsionFree

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension

/-!
# Invariants that commute with every change of coefficients

Let `A` be a comodule algebra over a bialgebra `H` over a commutative ring `R`. Neither `A` nor `H`
has to be commutative. The algebra of invariants is the kernel of the first Hochschild differential
`a ↦ coact a - a ⊗ 1`. In `ComoduleAlgebra/ScalarExtension.lean`, the flat-cokernel criterion
shows that the canonical map from `S ⊗ A^{co H}` onto the invariants of `S ⊗ A` is surjective.

For flat `H` and `A` and a flat cokernel, the canonical map is an isomorphism over every
commutative ring (`coinvariantsScalarExtensionEquivOfFlatQuotient`). Over a Dedekind domain, the
cokernel is flat if the first Hochschild cohomology `H¹(H, A)` is torsion-free. Then the canonical
map is an isomorphism. In particular, this holds if `H¹(H, A) = 0`. When `H` is the
coordinate algebra of a reductive group over `ℤ_ℓ`, this is the base change of rings of invariants
from `ℤ_ℓ` to `𝔽_ℓ`, for which the change of coefficients is not flat.

The kernel and flat-cokernel comparisons in `ScalarExtension.lean`, and the isomorphism there,
allow independent universes for `A` and `H`. The results here inherit the Hochschild cohomology
bound `A : Type (max v w)` for `H : Type v`.

## Main results

* `TauCeti.ComoduleAlgebra.coinvariantsScalarExtensionEquivOfIsTorsionFree`: over a Dedekind domain
  the invariants commute with every change of coefficients, for flat `H` and `A` with torsion-free
  `H¹`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1 and Theorem VIII.5.2](https://arxiv.org/abs/2102.13459)
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §4.18.
-/

public section

open scoped TensorProduct

universe u v w x

namespace TauCeti

namespace ComoduleAlgebra

open Comodule

variable (R : Type u) (H : Type v) (A : Type (max v w)) [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A] (S : Type x) [CommRing S] [Algebra R S]

section Dedekind

variable [IsDedekindDomain R] [Module.Flat R H] [Module.Flat R A]

variable [Module.IsTorsionFree R (Cohomology.cohomology.{u, v, w} R H A 1)]

/-- Over a Dedekind domain, for flat `H` and `A` with torsion-free `H¹(H, A)`, the cokernel of
`a ↦ coact a - a ⊗ 1` is flat. -/
private theorem flat_quotient_range_defect :
    Module.Flat R ((A ⊗[R] H) ⧸ LinearMap.range (defect R H A)) := by
  rw [← hochschildDifferential_zero_eq_defect.{u, v, max v w} R H A]
  -- The module `hochschildCochains R H A 1` is `A ⊗[R] H` by definition.
  exact Cohomology.flat_quotient_range_hochschildDifferential_zero.{u, v, w} R H A

/-- **Invariants commute with every change of coefficients over a Dedekind domain.** If `H` and `A`
are flat and `H¹(H, A)` is torsion-free, then for every coefficient algebra `S` the canonical map
from `S ⊗ A^{co H}` to the invariants of `S ⊗ A` is an isomorphism of `S`-algebras. This is
`coinvariantsScalarExtensionEquivOfFlatQuotient`. -/
noncomputable def coinvariantsScalarExtensionEquivOfIsTorsionFree :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    S ⊗[R] coinvariants R H A ≃ₐ[S] coinvariants S (S ⊗[R] H) (S ⊗[R] A) :=
  haveI := flat_quotient_range_defect.{u, v, w} R H A
  coinvariantsScalarExtensionEquivOfFlatQuotient R H A S

/-- The isomorphism is the canonical map induced by the inclusion of the invariants. -/
@[simp]
theorem coe_coinvariantsScalarExtensionEquivOfIsTorsionFree (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (coinvariantsScalarExtensionEquivOfIsTorsionFree.{u, v, w} R H A S z : S ⊗[R] A) =
      Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val z :=
  haveI := flat_quotient_range_defect.{u, v, w} R H A
  coe_coinvariantsScalarExtensionEquivOfFlatQuotient R H A S z

/-- The isomorphism for torsion-free first cohomology agrees with the canonical map. -/
theorem coinvariantsScalarExtensionEquivOfIsTorsionFree_apply
    (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    coinvariantsScalarExtensionEquivOfIsTorsionFree.{u, v, w} R H A S z =
      coinvariantsScalarExtension R H A S z :=
  haveI := flat_quotient_range_defect.{u, v, w} R H A
  coinvariantsScalarExtensionEquivOfFlatQuotient_apply R H A S z

end Dedekind

end ComoduleAlgebra

end TauCeti
