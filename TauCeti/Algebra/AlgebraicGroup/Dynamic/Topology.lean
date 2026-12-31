/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# The dynamic subgroups are closed

Let `G` be an affine group over `R`, given by a Hopf algebra `H`, and `λ` a cocharacter of `G`.
The dynamic subgroups `P(λ)`, `Z(λ)` and `U(λ)` are represented by closed subgroups of `G`, cut out
by Hopf ideals of `H`. So for a topological `R`-algebra `A` in which points are closed, `P(λ)(A)`,
`Z(λ)(A)` and `U(λ)(A)` are closed subgroups of `G(A)` for the point topology. For a reductive group
over a nonarchimedean local field `E` this says that parabolic subgroups, their unipotent radicals
and their Levi factors are closed subgroups of the locally profinite group `G(E)`.

## Main results

* `BialgHom.isClosed_parabolic`, `BialgHom.isClosed_levi` and `BialgHom.isClosed_unipotent`.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter
open scoped TauCeti.PointTopology

namespace BialgHom

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  [TopologicalSpace A] [T1Space A] (l : H →ₐc[R] LaurentPolynomial R)

/-- The dynamic parabolic `P(λ)(A)` is closed in `G(A)`. -/
theorem isClosed_parabolic : IsClosed (parabolic A l : Set (WithConv (H →ₐ[R] A))) := by
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  exact PointTopology.isClosed_quotientPointsSubgroup A _ _

/-- The dynamic Levi subgroup `Z(λ)(A)` is closed in `G(A)`. -/
theorem isClosed_levi : IsClosed (levi A l : Set (WithConv (H →ₐ[R] A))) := by
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of R A)]
  exact PointTopology.isClosed_quotientPointsSubgroup A _ _

/-- The dynamic unipotent subgroup `U(λ)(A)` is closed in `G(A)`. -/
theorem isClosed_unipotent : IsClosed (unipotent A l : Set (WithConv (H →ₐ[R] A))) := by
  rw [← quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact PointTopology.isClosed_quotientPointsSubgroup A _ _

end BialgHom
