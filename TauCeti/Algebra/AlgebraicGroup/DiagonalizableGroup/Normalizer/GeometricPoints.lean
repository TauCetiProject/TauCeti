/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Normalizer

/-!
# The rational normalizer of a torus and the normalizer of its geometric points

Let `G = Spec H` be an affine group over a field `k` and `D(X) → G` a closed diagonalizable
subgroup, given by a surjective morphism `π : H →ₐc[k] k[X]` of coordinate Hopf algebras. The
rational normalizer `BialgHom.normalizerPoints π hπ` consists of the rational points of `G` whose
conjugation fixes the subgroup scheme `D(X)`.

Suppose that `D(X)` is reduced and of finite type, as a torus of finite rank is. Then a rational
point normalizes the subgroup scheme `D(X)` exactly when its image normalizes the group `D(X)(K)`
of points with values in an algebraically closed extension `K` of `k`. In particular, over an
algebraically closed field the rational normalizer is the normalizer, in the group `G(k)`, of the
group `D(X)(k)` of rational points: the Weyl group `BialgHom.weylGroup` of a maximal torus `T` is
then the quotient of the normalizer of `T(k)` in `G(k)` that acts faithfully on the characters.

The points must be taken in an algebraically closed field. Over the field with two elements the
diagonal torus of `GL₂` has a single rational point, which every rational point of `GL₂`
normalizes, while the rational normalizer consists of the two permutation matrices
(`TauCeti.GeneralLinear.map_normalizerPoints_diagonalTorusCoordinateMap`).

## Main declarations

* `BialgHom.mem_normalizerPoints_iff_mapValue_mem_normalizer`: a rational point normalizes a
  reduced closed diagonalizable subgroup of finite type exactly when its image normalizes the
  points of the subgroup with values in an algebraically closed extension.
* `BialgHom.normalizerPoints_eq_normalizer`: over an algebraically closed field, the rational
  normalizer is the normalizer of the group of rational points.
* `BialgHom.quotientPointsSubgroup_normalizerHopfIdeal_eq_normalizer`: over an algebraically
  closed field, the rational points of the closed normalizer `BialgHom.normalizerHopfIdeal` form
  the normalizer of the group of rational points.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.j and §21.1.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §8.10.
-/

public section

open TauCeti WithConv

namespace BialgHom

universe u v w x

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [CommGroup X] (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
  [Algebra.FiniteType k (MonoidAlgebra k X)] [IsReduced (MonoidAlgebra k X)]

/-- **Normalizing a torus is detected on geometric points.** Let `D(X) → G` be a reduced closed
diagonalizable subgroup of finite type of an affine group over a field `k`, and let `K` be an
algebraically closed extension of `k`. A rational point `g` of `G` normalizes the subgroup scheme
`D(X)` exactly when the image of `g` in `G(K)` normalizes the group of `K`-points of `D(X)`. -/
theorem mem_normalizerPoints_iff_mapValue_mem_normalizer (K : Type x) [Field K] [Algebra k K]
    [IsAlgClosed K] (g : WithConv (H →ₐ[k] k)) :
    g ∈ normalizerPoints π hπ ↔
      AlgHom.mapValue (Algebra.ofId k K) g ∈
        Subgroup.normalizer ((BialgHom.mapDomain (A := K) π).range : Set _) := by
  have : Algebra.FiniteType k (H ⧸ (HopfIdeal.kerOfSurjective π hπ).toIdeal) :=
    Algebra.FiniteType.equiv ‹_› (HopfIdeal.kerLiftBialgEquiv π hπ).symm.toAlgEquiv
  have : IsReduced (H ⧸ (HopfIdeal.kerOfSurjective π hπ).toIdeal) :=
    HopfIdeal.isReduced_quotient_kerOfSurjective π hπ
  rw [mem_normalizerPoints,
    ← HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π hπ (CommAlgCat.of k K)]
  exact HopfIdeal.conjugate_eq_self_iff_mapValue_mem_normalizer
    (H := _root_.CommHopfAlgCat.of k H) (HopfIdeal.kerOfSurjective π hπ) K g

/-- **Over an algebraically closed field, the rational normalizer of a torus is the normalizer of
its rational points.** For a reduced closed diagonalizable subgroup `D(X) → G` of finite type
over an algebraically closed field `k`, the rational points of `G` normalizing the subgroup scheme
`D(X)` form the normalizer of the group `D(X)(k)` in `G(k)`. -/
theorem normalizerPoints_eq_normalizer [IsAlgClosed k] :
    normalizerPoints π hπ =
      Subgroup.normalizer ((BialgHom.mapDomain (A := k) π).range : Set _) := by
  ext g
  simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] using
    mem_normalizerPoints_iff_mapValue_mem_normalizer π hπ k g

/-- **The rational points of the normalizer of a torus are the normalizer of its rational
points.** For a reduced closed diagonalizable subgroup `D(X) → G` of finite type over an
algebraically closed field `k`, the group of rational points of the closed normalizer
`BialgHom.normalizerHopfIdeal` is the normalizer of the group `D(X)(k)` in `G(k)`. -/
theorem quotientPointsSubgroup_normalizerHopfIdeal_eq_normalizer {k H X : Type u} [Field k]
    [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommGroup X] (π : H →ₐc[k] MonoidAlgebra k X)
    (hπ : Function.Surjective π) [Algebra.FiniteType k (MonoidAlgebra k X)]
    [IsReduced (MonoidAlgebra k X)] :
    CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
        (normalizerHopfIdeal π hπ) (CommAlgCat.of k k) =
      Subgroup.normalizer ((BialgHom.mapDomain (A := k) π).range : Set _) := by
  rw [quotientPointsSubgroup_normalizerHopfIdeal,
    universalNormalizerPoints_base_eq_normalizerPoints π hπ, normalizerPoints_eq_normalizer]

end BialgHom
