/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem

/-!
# The theorem of the cube on an abelian scheme

Let `A` be an abelian scheme over a locally Noetherian scheme `S`, which may be nonreduced, and let
`c` be a line-bundle class on `A` that is trivial along the zero section, for instance the class of
a line bundle rigidified along the zero section
(`RigidifiedLineBundleClass.lineBundleClassPullback_toLineBundleClass_eq_one`). By the theorem of
the cube
(`TauCeti.AlgebraicGeometry.LineBundleClass.cubeClass_eq_one`) the alternating product of the
pullbacks of `c` along the seven nonempty partial products of three points of `A` is trivial.
Consequently multiplication by an integer `n` satisfies
`[n]^* c = c ^ (n(n+1)/2) · ([-1]^* c) ^ (n(n-1)/2)`, which is `c ^ (n²)` for symmetric `c` and
`c ^ n` for antisymmetric `c`.

A class that is not trivial along the zero section satisfies the same identities up to pullbacks
from `S`; see `TauCeti.AlgebraicGeometry.LineBundleClass.cubeClass_eq` and
`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_zpow_of_cubeClass_eq_one`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.pullback_mul_mul_mul_pullback_mul_pullback_mul_pullback`:
  the seven-term identity, for three points of `A` with values in any scheme over `S`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.pullback_mulBy_left`: the pullback of `c` along `[n]`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.pullback_mulBy_left_of_symmetric` and
  `TauCeti.AlgebraicGeometry.AbelianScheme.pullback_mulBy_left_of_antisymmetric`: the symmetric and
  antisymmetric cases.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Theorem I.1.3.
* D. Mumford, *Abelian Varieties*, §6, Corollary 3.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open LineBundleClass

universe u

variable {S : Scheme.{u}} [IsLocallyNoetherian S] (A : AbelianScheme S)
  {c : LineBundleClass A.toOver.left} (hc : pullback η[A.toOver].left c = 1)

include hc

/-- **The theorem of the cube on an abelian scheme.** For a class `c` trivial along the zero section
and three points `x`, `y`, `z` of `A` with values in a scheme `T` over `S`,
`(x y z)^* c · x^* c · y^* c · z^* c = (x y)^* c · (x z)^* c · (y z)^* c`. The universal case is
that of the three projections `A ×_S A ×_S A ⟶ A`. -/
theorem pullback_mul_mul_mul_pullback_mul_pullback_mul_pullback {T : Over S}
    (x y z : T ⟶ A.toOver) :
    pullback (x * y * z).left c * pullback x.left c * pullback y.left c * pullback z.left c =
      pullback (x * y).left c * pullback (x * z).left c * pullback (y * z).left c :=
  pullback_mul_mul_mul_pullback_mul_pullback_mul_pullback_of_cubeClass_eq_one_of_unit_eq_one
    (cubeClass_eq_one c) hc x y z

/-- **Pullback along multiplication by an integer.** For a class `c` on an abelian scheme that is
trivial along the zero section, `[n]^* c = c ^ (n(n+1)/2) · ([-1]^* c) ^ (n(n-1)/2)`. -/
theorem pullback_mulBy_left (n : ℤ) :
    pullback (A.mulBy n).left c =
      c ^ (n * (n + 1) / 2) * pullback ι[A.toOver].left c ^ (n * (n - 1) / 2) := by
  simp [mulBy_eq_zpow, pullback_zpow_of_cubeClass_eq_one_of_unit_eq_one (cubeClass_eq_one c) hc,
    pullback_inv_point]

/-- **Multiplication by `n` pulls a symmetric class back to its `n²`-th power**, for a class trivial
along the zero section. -/
theorem pullback_mulBy_left_of_symmetric (hsym : pullback ι[A.toOver].left c = c) (n : ℤ) :
    pullback (A.mulBy n).left c = c ^ (n ^ 2) := by
  rw [mulBy_eq_zpow, pullback_zpow_of_cubeClass_eq_one_of_symmetric (cubeClass_eq_one c) hc hsym,
    Over.id_left, pullback_id]

/-- **Multiplication by `n` pulls an antisymmetric class back to its `n`-th power**, for a class
trivial along the zero section. -/
theorem pullback_mulBy_left_of_antisymmetric (hanti : pullback ι[A.toOver].left c = c⁻¹) (n : ℤ) :
    pullback (A.mulBy n).left c = c ^ n := by
  rw [mulBy_eq_zpow, pullback_zpow_of_cubeClass_eq_one_of_antisymmetric (cubeClass_eq_one c) hc
    hanti, Over.id_left, pullback_id]

end TauCeti.AlgebraicGeometry.AbelianScheme
