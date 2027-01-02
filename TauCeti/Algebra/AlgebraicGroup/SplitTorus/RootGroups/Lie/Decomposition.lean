/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.Dimension
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.HasRootDatum

/-!
# The Lie algebra of a group with root groups

Let `T` be a split maximal torus in an affine group `G` of finite type over a commutative ring `R`,
with a system of root groups, and suppose that the cotangent space of `G` at the identity is
projective. Then `Lie G` is the direct sum of `Lie T` and the lines spanned by the root vectors
`X_i`. This is the decomposition `TauCeti.SplitMaximalTorus.HasRootDatum.lieLinearEquiv` of `Lie G`
into `Lie T` and the root spaces, for the trivializations of the root spaces given by the root
groups.

The rank of `Lie G` and the relative dimension of `G` need only the root datum of `T`: see
`TauCeti.SplitMaximalTorus.HasRootDatum.finrank_cotangentSpace` and
`TauCeti.SplitMaximalTorus.HasRootDatum.smoothOfRelativeDimension`, which apply by
`TauCeti.SplitMaximalTorus.RootGroups.hasRootDatum`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.lieLinearEquiv`: the decomposition
  `Lie G = Lie T ⊕ ⨁ i, R X_i`, as a linear equivalence that gives the coordinates of a vector of
  `Lie G`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13 (the
  decomposition of the Lie algebra of a split reductive group).
* B. Conrad, *Reductive group schemes*, Definition 5.1.1.
-/

public section

open CategoryTheory Module

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)

/-- **The decomposition of `Lie G`** for a split maximal torus `T` with root groups:
`Lie G = Lie T ⊕ ⨁ i, R X_i`. A pair `(c, a)` of an additive map `c` on the characters of `T` and
a finitely supported family `a` of scalars is sent to the sum of the tangent vector of `T` that
differentiates each character `x` to `c x` and of the multiples `a i • X_i` of the root vectors. -/
noncomputable def lieLinearEquiv : (((ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) × (ι →₀ R)) ≃ₗ[R]
    Dual R (Bialgebra.CotangentSpace R H) :=
  D.hasRootDatum.lieLinearEquiv D.rootSpaceEquiv

theorem lieLinearEquiv_apply (x : ((ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) × (ι →₀ R)) :
    D.lieLinearEquiv x =
      BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom x.1 +
        Finsupp.linearCombination R
          (fun i ↦ Derivation.cotangentLinearEquiv.symm (D.rootVector i)) x.2 := by
  rw [lieLinearEquiv, HasRootDatum.lieLinearEquiv_apply, Finsupp.linearCombination_apply]
  exact congrArg _ (Finsupp.sum_congr fun i _ ↦ D.coe_rootSpaceEquiv_apply i _)

/-- On the first factor, the decomposition is the inclusion of `Lie T`. -/
@[simp]
theorem lieLinearEquiv_apply_mk_zero (c : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) :
    D.lieLinearEquiv (c, 0) =
      BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom c := by
  simp [lieLinearEquiv_apply]

/-- On the coordinate of index `i`, the decomposition gives the multiples of the root vector
`X_i`. -/
@[simp]
theorem lieLinearEquiv_apply_zero_single (i : ι) (a : R) :
    D.lieLinearEquiv (0, Finsupp.single i a) =
      a • Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
  simp [lieLinearEquiv_apply]

/-- The tangent vectors of `T` have no component along the root vectors. -/
@[simp]
theorem lieLinearEquiv_symm_tangentVector (c : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) :
    D.lieLinearEquiv.symm
      (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom c) = (c, 0) := by
  simp [LinearEquiv.symm_apply_eq]

/-- The root vector `X_i` has the coordinate `1` at `i` and zero elsewhere. -/
@[simp]
theorem lieLinearEquiv_symm_rootVector (i : ι) :
    D.lieLinearEquiv.symm (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) =
      (0, Finsupp.single i 1) := by
  simp [LinearEquiv.symm_apply_eq]

end TauCeti.SplitMaximalTorus.RootGroups
