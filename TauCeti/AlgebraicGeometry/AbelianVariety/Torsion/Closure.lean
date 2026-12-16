/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.PointSubgroupClosure
public import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Divisibility

/-!
# Closures of prime-to-characteristic and `ℓ`-power torsion (`ℓ` invertible) of abelian varieties

Let `A` be an abelian variety over an algebraically closed field `K`. The subgroup
`A.primeToCharTorsion` of rational points killed by some `n` that is nonzero in `K` (in
characteristic zero, the whole torsion subgroup), and the `ℓ`-primary component of the rational
points for a prime `ℓ` that is nonzero in `K`, are divisible groups. By
`AbelianVariety.range_pointSubgroupClosureIdentityComponentι_of_forall_exists_pow_eq` their Zariski
closures are connected: each is the image of the abelian subvariety
`A.pointSubgroupClosureIdentityComponent H`. In particular each of these subgroups is dense in
`A` exactly when that abelian subvariety has the dimension of `A`.

This is the first half of the proof that `A.primeToCharTorsion` is dense, Milne, *Abelian
Varieties* (2022), §12, lemma on torsion density: the dimension of the abelian subvariety is then
compared with that of `A` by counting its `ℓ ^ r`-torsion points.

## Main results

* `AbelianVariety.range_pointSubgroupClosureIdentityComponentι_primeToCharTorsion` and
  `AbelianVariety.range_pointSubgroupClosureIdentityComponentι_primaryComponent`: the closures of
  these torsion subgroups are images of abelian subvarieties.
* `AbelianVariety.dense_primeToCharTorsion_iff` and `AbelianVariety.dense_primaryComponent_iff`:
  these torsion subgroups are dense if and only if the identity component of their closure has
  the dimension of `A`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] (A : AbelianVariety K)

/-- **The closure of the prime-to-characteristic torsion is connected.** Over an algebraically
closed field, the Zariski closure of `A.primeToCharTorsion` is the image of the abelian subvariety
`A.pointSubgroupClosureIdentityComponent A.primeToCharTorsion`. -/
theorem range_pointSubgroupClosureIdentityComponentι_primeToCharTorsion :
    Set.range (Hom.toSchemeHom (A.pointSubgroupClosureIdentityComponentι A.primeToCharTorsion)) =
      closure (Over.pointValue '' (A.primeToCharTorsion :
        Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) :=
  range_pointSubgroupClosureIdentityComponentι_of_forall_exists_pow_eq
    fun _ hx _ hn ↦ exists_mem_primeToCharTorsion_pow_eq hx hn

/-- Over an algebraically closed field, `A.primeToCharTorsion` is dense exactly when the identity
component of its closure has the dimension of `A`. -/
theorem dense_primeToCharTorsion_iff :
    Dense (Over.pointValue '' (A.primeToCharTorsion :
        Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) ↔
      (A.pointSubgroupClosureIdentityComponent A.primeToCharTorsion).dim = A.dim :=
  dense_iff_dim_pointSubgroupClosureIdentityComponent_eq
    fun _ hx _ hn ↦ exists_mem_primeToCharTorsion_pow_eq hx hn

/-- **The closure of the `ℓ`-power torsion is connected.** Over an algebraically closed field in
which the prime `ℓ` is nonzero, the Zariski closure of the `ℓ`-power torsion points is the image of
the abelian subvariety cut out by the identity component of that closure. -/
theorem range_pointSubgroupClosureIdentityComponentι_primaryComponent {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓK : (ℓ : K) ≠ 0) :
    Set.range (Hom.toSchemeHom (A.pointSubgroupClosureIdentityComponentι
        (CommGroup.primaryComponent _ ℓ))) =
      closure (Over.pointValue ''
        (CommGroup.primaryComponent (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) ℓ :
          Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) :=
  range_pointSubgroupClosureIdentityComponentι_of_forall_exists_pow_eq
    fun _ hx _ hn ↦ exists_mem_primaryComponent_pow_eq hℓK hx hn

/-- Over an algebraically closed field in which the prime `ℓ` is nonzero, the `ℓ`-power torsion
points are dense exactly when the identity component of their closure has the dimension of
`A`. -/
theorem dense_primaryComponent_iff {ℓ : ℕ} [Fact ℓ.Prime] (hℓK : (ℓ : K) ≠ 0) :
    Dense (Over.pointValue ''
        (CommGroup.primaryComponent (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) ℓ :
          Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) ↔
      (A.pointSubgroupClosureIdentityComponent (CommGroup.primaryComponent _ ℓ)).dim = A.dim :=
  dense_iff_dim_pointSubgroupClosureIdentityComponent_eq
    fun _ hx _ hn ↦ exists_mem_primaryComponent_pow_eq hℓK hx hn

end TauCeti.AlgebraicGeometry.AbelianVariety
