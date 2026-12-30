/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.GenericFiber
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralQuotient
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Generation

/-!
# Central quotients of the Chevalley group schemes over `ℤ`

Let `D` be a Chevalley datum, with group scheme `G_D` over `ℤ` and split torus `T_D = D(X)`, where
`X = ℤʳ`. Let `p : Y →* X` be a homomorphism of commutative groups. The kernel of `T_D → D(Y)` is
the finite diagonalizable group `D(X ⧸ p(Y))` when `p` has finite cokernel. We show that this
subgroup is central in `G_D` exactly when `p(Y)` contains every root. In that case `p(Y)` has finite
index (`finite_quotient_of_weightCharacter_coordinateRoot_mem`), and `G_D → G_D ⧸ D(X ⧸ p(Y))` is a
central isogeny of flat affine group schemes over `ℤ`. If `p` is injective, the quotient contains
the split torus `D(Y)` (`TauCeti.DiagonalizableGroup.quotientTorusMap`), and the root subgroups of
`G_D` map isomorphically to root subgroups of the quotient, with the same roots, now viewed in `Y`.

For the simply connected datum, `p(Y)` runs through the lattices between the root lattice and the
weight lattice. The kernels are group schemes over `ℤ`, such as `μₙ`, which are not étale at the
primes dividing their orders. By `TauCeti.CommHopfAlgCat.coinvariantsBaseChangeIsoOfFinite`, the
quotient commutes with base change to every commutative ring.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.isCentral_centralKernel_iff`: `D(X ⧸ p(Y))` is central
  exactly when `p(Y)` contains the roots.
* `TauCeti.DynkinType.ChevalleyDatum.isCentralIsogeny_coinvariantsι_centralKernel`: the quotient is
  a central isogeny.
* `TauCeti.DynkinType.ChevalleyDatum.surjective_coinvariantsι_comp_rootSubgroupCoordinateMap`,
  `hasConjugationWeight_coinvariantsι_comp_rootSubgroupCoordinateMap`: the root subgroups of the
  quotient.

## References

* B. Conrad, *Reductive group schemes*, §3.3 and Theorem 6.1.16(1).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4, and Exposé XXV.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3.
-/

public section

open CategoryTheory TauCeti.DiagonalizableGroup

namespace TauCeti.DynkinType.ChevalleyDatum

-- The scalar action of `ℤ` on the coordinate algebra is that of its algebra structure.
attribute [local instance high] Algebra.toModule

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

variable {Y : Type} [CommGroup Y] (p : Y →* Multiplicative (Fin t.rank →₀ ℤ))

/-- The closed subgroup scheme `D(X ⧸ p(Y))` of `G_D`: the kernel of the homomorphism `T_D → D(Y)`
given by `p : Y →* X`, for `X` the character group of the torus `T_D`. It is central when `p(Y)`
contains the roots (`isCentral_centralKernel_iff`). -/
noncomputable abbrev centralKernel : HopfIdeal ℤ D.coordinateHopfAlgebra :=
  latticeKernel (X := Multiplicative (Fin t.rank →₀ ℤ)) D.torusCoordinateMap.hom
    D.torusCoordinateMap_surjective p

/-- `D(X ⧸ p(Y))` is finite over `ℤ` when `p` has finite cokernel. -/
instance moduleFinite_quotient_centralKernel
    [Finite (Multiplicative (Fin t.rank →₀ ℤ) ⧸ p.range)] :
    Module.Finite ℤ (D.coordinateHopfAlgebra ⧸ (D.centralKernel p).toIdeal) :=
  moduleFinite_quotient_latticeKernel _ _ p

/-- The coordinate algebra of `D(X ⧸ p(Y))` is a free `ℤ`-module. -/
instance moduleFree_quotient_centralKernel :
    Module.Free ℤ (D.coordinateHopfAlgebra ⧸ (D.centralKernel p).toIdeal) :=
  moduleFree_quotient_latticeKernel _ _ p

/-- **The subgroup `D(X ⧸ p(Y))` of the torus is central in `G_D` exactly when `p(Y)` contains
every root.** -/
theorem isCentral_centralKernel_iff :
    (D.centralKernel p).IsCentral ↔
      ∀ γ, SplitTorus.weightCharacter (D.coordinateRoot γ) ∈ p.range :=
  ⟨fun h γ ↦ mem_range_of_isCentral_latticeKernel _ _ p
      (D.hasConjugationWeight_rootSubgroupCoordinateMap γ)
      (D.rootSubgroupCoordinateMap_surjective γ) h,
    isCentral_latticeKernel _ _ p D.hasConjugationWeight_rootSubgroupCoordinateMap
      fun _ _ ↦ D.hopfIdeal_eq_bot_of_forall_le_ker_rootSubgroupCoordinateMap⟩

variable {p} [Finite (Multiplicative (Fin t.rank →₀ ℤ) ⧸ p.range)]

/-- **The quotient of `G_D` by `D(X ⧸ p(Y))` is a central isogeny** when `p(Y)` contains the
roots. The finiteness hypothesis then holds by
`finite_quotient_of_weightCharacter_coordinateRoot_mem`. -/
theorem isCentralIsogeny_coinvariantsι_centralKernel (h : (D.centralKernel p).IsCentral) :
    CommHopfAlgCat.IsCentralIsogeny (CommHopfAlgCat.coinvariantsι h.isNormal) :=
  CommHopfAlgCat.isCentralIsogeny_coinvariantsι_of_finite h

/-- **Root subgroups embed in the central quotients**: the composite
`𝔾ₐ → G_D → G_D ⧸ D(X ⧸ p(Y))` with a root subgroup is a closed immersion over `ℤ`. -/
theorem surjective_coinvariantsι_comp_rootSubgroupCoordinateMap (h : (D.centralKernel p).IsCentral)
    (γ : Fin t.numRoots) :
    Function.Surjective
      (CommHopfAlgCat.coinvariantsι h.isNormal ≫ D.rootSubgroupCoordinateMap γ).hom :=
  surjective_coinvariantsι_comp_of_hasConjugationWeight _ _ p h.isNormal
    (D.hasConjugationWeight_rootSubgroupCoordinateMap γ)
    (mt SplitTorus.weightCharacter_eq_one_iff.mp (D.coordinateRoot_ne_zero γ))
    (D.rootSubgroupCoordinateMap_surjective γ)

/-- **The roots of a central quotient.** If the character `β` of `D(Y)` is the root `γ`, viewed in
`Y`, then the torus `D(Y)` of `G_D ⧸ D(X ⧸ p(Y))` acts on the image of the root subgroup of `γ`
through `β`. -/
theorem hasConjugationWeight_coinvariantsι_comp_rootSubgroupCoordinateMap
    (hp : Function.Injective p) (h : (D.centralKernel p).IsCentral)
    {γ : Fin t.numRoots} {β : Y} (hβ : p β = SplitTorus.weightCharacter (D.coordinateRoot γ)) :
    letI := (CommHopfAlgCat.coinvariants h.isNormal).hopfAlgebra
    (CommHopfAlgCat.coinvariantsι h.isNormal ≫
      D.rootSubgroupCoordinateMap γ).hom.HasConjugationWeight
      (quotientTorusMap _ _ p hp h.isNormal).hom β :=
  hasConjugationWeight_quotientTorusMap _ _ p hp h.isNormal
    (hβ ▸ D.hasConjugationWeight_rootSubgroupCoordinateMap γ)

end TauCeti.DynkinType.ChevalleyDatum
