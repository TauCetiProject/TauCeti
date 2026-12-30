/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Quotient
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Flat
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Generation

/-!
# Central quotients of the Chevalley group schemes over `ℤ`

Let `D` be a Chevalley datum, with group scheme `G_D` over `ℤ` and split torus `T_D = D(X)`, where
`X = ℤʳ`. Let `p : Y →* X` be a homomorphism of commutative groups. The kernel of `T_D → D(Y)` is
the finite diagonalizable group `D(X ⧸ p(Y))` when `p` has finite cokernel. We show that this
subgroup is central in `G_D` exactly when it is normal, and exactly when `p(Y)` contains every root.
In that case `p(Y)` has finite index
(`finite_quotient_range_of_isNormal_torusLatticeKernel`), and `G_D → G_D ⧸ D(X ⧸ p(Y))` is a
central isogeny of flat affine group schemes over `ℤ`. If `p` is injective, the quotient contains
the split torus `D(Y)` (`BialgHom.quotientDiagonalizableMap`), and the root subgroups of `G_D` map
isomorphically to root subgroups of the quotient, with the same roots, now viewed in `Y`.

For the simply connected datum, `p(Y)` runs through the lattices between the root lattice and the
weight lattice. The kernels are group schemes over `ℤ`, such as `μₙ`, which are not étale at the
primes dividing their orders. By `TauCeti.CommHopfAlgCat.coinvariantsBaseChangeIsoOfFinite`, the
quotient commutes with base change to every commutative ring.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.isCentral_torusLatticeKernel_iff`,
  `TauCeti.DynkinType.ChevalleyDatum.isNormal_torusLatticeKernel_iff`: `D(X ⧸ p(Y))` is central, or
  just normal, exactly when `p(Y)` contains the roots.
* `TauCeti.DynkinType.ChevalleyDatum.isCentralIsogeny_coinvariantsι_torusLatticeKernel`: the
  quotient is a central isogeny.
* `TauCeti.DynkinType.ChevalleyDatum.surjective_coinvariantsι_comp_rootSubgroupCoordinateMap`,
  `hasConjugationWeight_coinvariantsι_comp_rootSubgroupCoordinateMap`: the root subgroups of the
  quotient.

## References

* B. Conrad, *Reductive group schemes*, §3.3 and Theorem 6.1.16(1).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4, and Exposé XXV.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3.
-/

public section

open CategoryTheory

namespace TauCeti.DynkinType.ChevalleyDatum

-- The scalar action of `ℤ` on the coordinate algebra is that of its algebra structure.
attribute [local instance high] Algebra.toModule

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

variable {Y : Type} [CommGroup Y] (p : Y →* Multiplicative (Fin t.rank →₀ ℤ))

/-- The closed subgroup scheme `D(X ⧸ p(Y))` of `G_D`: the kernel of the homomorphism `T_D → D(Y)`
given by `p : Y →* X`, for `X` the character group of the torus `T_D`. It is central when `p(Y)`
contains the roots (`isCentral_torusLatticeKernel_iff`). -/
noncomputable abbrev torusLatticeKernel : HopfIdeal ℤ D.coordinateHopfAlgebra :=
  D.torusCoordinateMap.hom.diagonalizableKernel (X := Multiplicative (Fin t.rank →₀ ℤ))
    D.torusCoordinateMap_surjective p

/-- **The subgroup `D(X ⧸ p(Y))` of the torus is central in `G_D` exactly when `p(Y)` contains
every root.** -/
theorem isCentral_torusLatticeKernel_iff :
    (D.torusLatticeKernel p).IsCentral ↔
      ∀ γ, SplitTorus.weightCharacter (D.coordinateRoot γ) ∈ p.range :=
  ⟨fun h γ ↦ BialgHom.mem_range_of_isNormal_diagonalizableKernel _ _ p
      (D.hasConjugationWeight_rootSubgroupCoordinateMap γ)
      (D.rootSubgroupCoordinateMap_surjective γ) h.isNormal,
    BialgHom.isCentral_diagonalizableKernel _ _ p D.hasConjugationWeight_rootSubgroupCoordinateMap
      fun _ _ h ↦ D.hopfIdeal_eq_bot_of_simpleRoot_le_ker
        (fun _ ↦ h _) fun _ ↦ h _⟩

/-- **The subgroup `D(X ⧸ p(Y))` of the torus is normal in `G_D` exactly when `p(Y)` contains every
root.** So it is central as soon as it is normal (`isCentral_torusLatticeKernel_iff`). -/
theorem isNormal_torusLatticeKernel_iff :
    (D.torusLatticeKernel p).IsNormal ↔
      ∀ γ, SplitTorus.weightCharacter (D.coordinateRoot γ) ∈ p.range :=
  ⟨fun h γ ↦ BialgHom.mem_range_of_isNormal_diagonalizableKernel _ _ p
      (D.hasConjugationWeight_rootSubgroupCoordinateMap γ)
      (D.rootSubgroupCoordinateMap_surjective γ) h,
    fun h ↦ ((D.isCentral_torusLatticeKernel_iff p).mpr h).isNormal⟩

variable {p}

/-- If `D(X ⧸ p(Y))` is normal in `G_D`, for instance central, then `p` has finite cokernel, because
`p(Y)` contains the roots. -/
theorem finite_quotient_range_of_isNormal_torusLatticeKernel
    (h : (D.torusLatticeKernel p).IsNormal) :
    Finite (Multiplicative (Fin t.rank →₀ ℤ) ⧸ p.range) :=
  D.finite_quotient_of_weightCharacter_coordinateRoot_simpleIndex_mem fun _ ↦
    (D.isNormal_torusLatticeKernel_iff p).mp h _

/-- **The quotient of `G_D` by `D(X ⧸ p(Y))` is a central isogeny** when `D(X ⧸ p(Y))` is normal,
that is, when `p(Y)` contains the roots (`isNormal_torusLatticeKernel_iff`). -/
theorem isCentralIsogeny_coinvariantsι_torusLatticeKernel
    (h : (D.torusLatticeKernel p).IsNormal) :
    -- The quotient is formed for a finite kernel, and finiteness follows from normality.
    haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
    CommHopfAlgCat.IsCentralIsogeny (CommHopfAlgCat.coinvariantsι h) :=
  haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
  CommHopfAlgCat.isCentralIsogeny_coinvariantsι_of_finite
    ((D.isCentral_torusLatticeKernel_iff p).mpr ((D.isNormal_torusLatticeKernel_iff p).mp h))

/-- **Root subgroups embed in the central quotients**: the composite
`𝔾ₐ → G_D → G_D ⧸ D(X ⧸ p(Y))` with a root subgroup is a closed immersion over `ℤ`. -/
theorem surjective_coinvariantsι_comp_rootSubgroupCoordinateMap
    (h : (D.torusLatticeKernel p).IsNormal) (γ : Fin t.numRoots) :
    haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
    Function.Surjective
      (CommHopfAlgCat.coinvariantsι h ≫ D.rootSubgroupCoordinateMap γ).hom :=
  haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
  BialgHom.surjective_coinvariantsι_diagonalizableKernel_comp _ _ p h
    (D.rootSubgroupCoordinateMap_surjective γ)

/-- **The roots of a central quotient.** If the character `β` of `D(Y)` is the root `γ`, viewed in
`Y`, then the torus `D(Y)` of `G_D ⧸ D(X ⧸ p(Y))` acts on the image of the root subgroup of `γ`
through `β`. -/
theorem hasConjugationWeight_coinvariantsι_comp_rootSubgroupCoordinateMap
    (hp : Function.Injective p) (h : (D.torusLatticeKernel p).IsNormal)
    {γ : Fin t.numRoots} {β : Y} (hβ : p β = SplitTorus.weightCharacter (D.coordinateRoot γ)) :
    haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
    letI := (CommHopfAlgCat.coinvariants h).hopfAlgebra
    (CommHopfAlgCat.coinvariantsι h ≫
      D.rootSubgroupCoordinateMap γ).hom.HasConjugationWeight
      (BialgHom.quotientDiagonalizableMap _ _ p hp h).hom β :=
  haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
  BialgHom.hasConjugationWeight_quotientDiagonalizableMap _ _ p hp h
    (hβ ▸ D.hasConjugationWeight_rootSubgroupCoordinateMap γ)

end TauCeti.DynkinType.ChevalleyDatum
