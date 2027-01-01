/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.RootGroups
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Coinvariants
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.HopfBaseChange
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Central.Quotient
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Flat
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Cover
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Reductive
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Generation
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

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
primes dividing their orders. The quotient represents the fppf quotient, and it commutes with base
change to every commutative ring.

If `Q` is a root datum with a morphism to the root datum of `D`, where both have the same rank, then
such a quotient is a split reductive group scheme over `ℤ` with root datum `Q`. The morphism is
injective on characters, as the root datum of `D` is semisimple. For a lattice between the root
lattice and `X`, the root datum `Q` and the morphism are constructed in
`TauCeti.LinearAlgebra.RootSystem.Sublattice` (`RootPairing.comapWeight`,
`RootPairing.comapWeightHom`).

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.isCentral_torusLatticeKernel_iff`,
  `TauCeti.DynkinType.ChevalleyDatum.isNormal_torusLatticeKernel_iff`: `D(X ⧸ p(Y))` is central, or
  just normal, exactly when `p(Y)` contains the roots.
* `TauCeti.DynkinType.ChevalleyDatum.isCentralIsogeny_coinvariantsι_torusLatticeKernel`: the
  quotient is a central isogeny.
* `TauCeti.DynkinType.ChevalleyDatum.isShortExact_coinvariantsι_mkQuotient_torusLatticeKernel`: the
  sequence `1 → D(X ⧸ p(Y)) → G_D → G_D ⧸ D(X ⧸ p(Y)) → 1` is exact.
* `TauCeti.DynkinType.ChevalleyDatum.torusLatticeKernelFppfQuotientIso`,
  `TauCeti.DynkinType.ChevalleyDatum.torusLatticeKernelQuotientBaseChangeIso`: the quotient
  represents the fppf quotient and commutes with base change.
* `TauCeti.DynkinType.ChevalleyDatum.coinvariantsι_comp_rootSubgroupCoordinateMap_surjective`,
  `hasConjugationWeight_coinvariantsι_comp_rootSubgroupCoordinateMap`: the root subgroups of the
  quotient.
* `TauCeti.DynkinType.ChevalleyDatum.exists_reductive_rootGroups`: a split reductive group scheme
  over `ℤ` with root datum `Q`, and a central isogeny to it from `G_D` that is compatible with the
  tori and the root groups.

## References

* B. Conrad, *Reductive group schemes*, §3.3, Theorem 6.1.16(1) and §6.3.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4, and Exposé XXV.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3.
-/

public section

open CategoryTheory

namespace TauCeti.DynkinType.ChevalleyDatum

-- The scalar action of `ℤ` on the coordinate algebra is that of its algebra structure.
attribute [local instance high] Algebra.toModule

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

variable {Y : Type*} [CommGroup Y] (p : Y →* Multiplicative (Fin t.rank →₀ ℤ))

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
  BialgHom.isCentral_diagonalizableKernel_iff _ _ p D.hasConjugationWeight_rootSubgroupCoordinateMap
    D.rootSubgroupCoordinateMap_surjective fun _ _ h ↦
      D.hopfIdeal_eq_bot_of_le_ker_simpleRoot (fun _ ↦ h _) fun _ ↦ h _

/-- **The subgroup `D(X ⧸ p(Y))` of the torus is normal in `G_D` exactly when `p(Y)` contains every
root.** So it is central as soon as it is normal (`isCentral_torusLatticeKernel_iff`). -/
theorem isNormal_torusLatticeKernel_iff :
    (D.torusLatticeKernel p).IsNormal ↔
      ∀ γ, SplitTorus.weightCharacter (D.coordinateRoot γ) ∈ p.range :=
  BialgHom.isNormal_diagonalizableKernel_iff _ _ p D.hasConjugationWeight_rootSubgroupCoordinateMap
    D.rootSubgroupCoordinateMap_surjective fun _ _ h ↦
      D.hopfIdeal_eq_bot_of_le_ker_simpleRoot (fun _ ↦ h _) fun _ ↦ h _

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
    CommHopfAlgCat.IsCentralIsogeny (CommHopfAlgCat.coinvariantsι h) :=
  haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
  CommHopfAlgCat.isCentralIsogeny_coinvariantsι_of_finite
    ((D.isCentral_torusLatticeKernel_iff p).mpr ((D.isNormal_torusLatticeKernel_iff p).mp h))

/-- **The kernel of `G_D → G_D ⧸ D(X ⧸ p(Y))` is `D(X ⧸ p(Y))`** when `D(X ⧸ p(Y))` is normal. -/
@[simp]
theorem kernelHopfIdeal_coinvariantsι_torusLatticeKernel
    (h : (D.torusLatticeKernel p).IsNormal) :
    CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.coinvariantsι h) = D.torusLatticeKernel p :=
  haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
  CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_of_finite h

/-- **The sequence `1 → D(X ⧸ p(Y)) → G_D → G_D ⧸ D(X ⧸ p(Y)) → 1` is exact** over `ℤ` when
`D(X ⧸ p(Y))` is normal. -/
theorem isShortExact_coinvariantsι_mkQuotient_torusLatticeKernel
    (h : (D.torusLatticeKernel p).IsNormal) :
    CommHopfAlgCat.IsShortExact (CommHopfAlgCat.coinvariantsι h)
      (_root_.CommHopfAlgCat.mkQuotient D.coordinateHopfAlgebra (D.torusLatticeKernel p)) :=
  haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
  CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient_of_finite h

/-- **The fppf quotient of `G_D` by `D(X ⧸ p(Y))`** is represented by the affine group scheme
`G_D ⧸ D(X ⧸ p(Y))` over `ℤ` when `D(X ⧸ p(Y))` is normal. -/
noncomputable def torusLatticeKernelFppfQuotientIso (h : (D.torusLatticeKernel p).IsNormal) :
    CommHopfAlgCat.fppfQuotientSheaf D.coordinateHopfAlgebra (D.torusLatticeKernel p) h ≅
      CommHopfAlgCat.pointsFppfGroupObject (CommHopfAlgCat.coinvariants h) :=
  haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
  CommHopfAlgCat.coinvariantsFppfQuotientIsoOfFinite h

/-- The isomorphism `torusLatticeKernelFppfQuotientIso` carries the projection from `G_D` to the
fppf quotient to the projection `G_D → G_D ⧸ D(X ⧸ p(Y))`. -/
@[reassoc (attr := simp)]
theorem fppfQuotientProjection_comp_torusLatticeKernelFppfQuotientIso_hom
    (h : (D.torusLatticeKernel p).IsNormal) :
    CommHopfAlgCat.fppfQuotientProjection D.coordinateHopfAlgebra (D.torusLatticeKernel p) h ≫
        (D.torusLatticeKernelFppfQuotientIso h).hom =
      CommHopfAlgCat.pointsFppfGroupObjectMap (CommHopfAlgCat.coinvariantsι h) :=
  haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
  CommHopfAlgCat.fppfQuotientProjection_comp_coinvariantsFppfQuotientIsoOfFinite_hom h

section BaseChange

variable (h : (D.torusLatticeKernel p).IsNormal) (S : Type*) [CommRing S]

include h in
/-- After base change to any commutative ring `S`, the group scheme `G_D` is faithfully flat over
its quotient by `D(X ⧸ p(Y))`. -/
theorem faithfullyFlat_coinvariants_baseChangeHopfIdeal_torusLatticeKernel :
    Module.FaithfullyFlat
      (CommHopfAlgCat.baseChangeHopfIdeal (K := S) (D.torusLatticeKernel p)).coinvariants
      (CommHopfAlgCat.baseChange (K := S) D.coordinateHopfAlgebra) :=
  (CommHopfAlgCat.coinvariantsι h).faithfullyFlat_coinvariants_baseChange_of_kernelHopfIdeal_eq
    (D.isShortExact_coinvariantsι_mkQuotient_torusLatticeKernel h).faithfullyFlat
    (D.kernelHopfIdeal_coinvariantsι_torusLatticeKernel h) S

/-- **The quotient of `G_D` by `D(X ⧸ p(Y))` commutes with base change** to every commutative ring
`S`: `(G_D ⧸ D(X ⧸ p(Y)))_S ≅ (G_D)_S ⧸ D(X ⧸ p(Y))_S` when `D(X ⧸ p(Y))` is normal. -/
noncomputable def torusLatticeKernelQuotientBaseChangeIso :
    haveI := D.faithfullyFlat_coinvariants_baseChangeHopfIdeal_torusLatticeKernel h S
    CommHopfAlgCat.baseChange (K := S) (CommHopfAlgCat.coinvariants h) ≅
      CommHopfAlgCat.coinvariants (CommHopfAlgCat.isNormal_baseChangeHopfIdeal (K := S) h) :=
  (CommHopfAlgCat.coinvariantsι h).coinvariantsBaseChangeIsoOfKernelEq
    (D.isShortExact_coinvariantsι_mkQuotient_torusLatticeKernel h).faithfullyFlat
    (D.kernelHopfIdeal_coinvariantsι_torusLatticeKernel h) S

/-- The isomorphism `torusLatticeKernelQuotientBaseChangeIso` is compatible with the projections
from the base change of `G_D`. -/
@[reassoc (attr := simp)]
theorem torusLatticeKernelQuotientBaseChangeIso_hom_comp_coinvariantsι :
    haveI := D.faithfullyFlat_coinvariants_baseChangeHopfIdeal_torusLatticeKernel h S
    (D.torusLatticeKernelQuotientBaseChangeIso h S).hom ≫
        CommHopfAlgCat.coinvariantsι
          (CommHopfAlgCat.isNormal_baseChangeHopfIdeal (K := S) h) =
      CommHopfAlgCat.baseChangeMap (K := S) (CommHopfAlgCat.coinvariantsι h) :=
  (CommHopfAlgCat.coinvariantsι h).coinvariantsBaseChangeIsoOfKernelEq_hom_comp_coinvariantsι
    (D.isShortExact_coinvariantsι_mkQuotient_torusLatticeKernel h).faithfullyFlat
    (D.kernelHopfIdeal_coinvariantsι_torusLatticeKernel h) S

/-- The inverse of `torusLatticeKernelQuotientBaseChangeIso` is compatible with the projections from
the base change of `G_D`. -/
@[reassoc (attr := simp)]
theorem torusLatticeKernelQuotientBaseChangeIso_inv_comp_baseChangeMap :
    haveI := D.faithfullyFlat_coinvariants_baseChangeHopfIdeal_torusLatticeKernel h S
    (D.torusLatticeKernelQuotientBaseChangeIso h S).inv ≫
        CommHopfAlgCat.baseChangeMap (K := S) (CommHopfAlgCat.coinvariantsι h) =
      CommHopfAlgCat.coinvariantsι
        (CommHopfAlgCat.isNormal_baseChangeHopfIdeal (K := S) h) :=
  (CommHopfAlgCat.coinvariantsι h).coinvariantsBaseChangeIsoOfKernelEq_inv_comp_baseChangeMap
    (D.isShortExact_coinvariantsι_mkQuotient_torusLatticeKernel h).faithfullyFlat
    (D.kernelHopfIdeal_coinvariantsι_torusLatticeKernel h) S

end BaseChange

/-- **Root subgroups embed in the central quotients**: the composite
`𝔾ₐ → G_D → G_D ⧸ D(X ⧸ p(Y))` with a root subgroup is a closed immersion over `ℤ`. -/
theorem coinvariantsι_comp_rootSubgroupCoordinateMap_surjective
    (h : (D.torusLatticeKernel p).IsNormal) (γ : Fin t.numRoots) :
    Function.Surjective
      (CommHopfAlgCat.coinvariantsι h ≫ D.rootSubgroupCoordinateMap γ).hom :=
  haveI := D.finite_quotient_range_of_isNormal_torusLatticeKernel h
  BialgHom.coinvariantsι_diagonalizableKernel_comp_surjective _ _ p h
    (D.rootSubgroupCoordinateMap_surjective γ)

/-- **The roots of a central quotient.** If the character `β` of `D(Y)` is the root `γ`, viewed in
`Y`, then the torus `D(Y)` of `G_D ⧸ D(X ⧸ p(Y))` acts on the image of the root subgroup of `γ`
through `β`. -/
theorem hasConjugationWeight_coinvariantsι_comp_rootSubgroupCoordinateMap
    {Y : Type} [CommGroup Y] {p : Y →* Multiplicative (Fin t.rank →₀ ℤ)}
    (hp : Function.Injective p) (h : (D.torusLatticeKernel p).IsNormal)
    {γ : Fin t.numRoots} {β : Y} (hβ : p β = SplitTorus.weightCharacter (D.coordinateRoot γ)) :
    letI := (CommHopfAlgCat.coinvariants h).hopfAlgebra
    (CommHopfAlgCat.coinvariantsι h ≫
      D.rootSubgroupCoordinateMap γ).hom.HasConjugationWeight
      (BialgHom.quotientDiagonalizableMap _ _ p hp h).hom β := by
  rw [_root_.CommHopfAlgCat.hom_comp]
  exact BialgHom.hasConjugationWeight_quotientDiagonalizableMap _ _ p hp h
    (hβ ▸ D.hasConjugationWeight_rootSubgroupCoordinateMap γ)

/-- **Split reductive groups over `ℤ` for the root data that map to a Chevalley datum.** Let `Q` be
a root datum with a morphism `φ` to the root datum of the Chevalley datum `D`, where both have the
same rank. Then there are a reductive group scheme over `ℤ`, a split maximal torus of it with a
system of root groups for `Q`, and a central isogeny `f` to it from the group scheme of `D`. The
isogeny restricts to the homomorphism of tori given by `φ` and has the same kernel, and the root
groups for `Q` are those of `D` followed by `f`. -/
theorem exists_reductive_rootGroups {ι Y : Type*} [AddCommGroup Y]
    {Q : RootDatum ι (ULift.{0} (Fin t.rank) →₀ ℤ) Y} (φ : Q.Hom D.coordinateRootDatum) :
    ∃ (K : FiniteTypeCommHopfAlgCat.{0, 0} ℤ) (T : SplitMaximalTorus ℤ K.obj t.rank)
      (f : K.obj ⟶ D.coordinateHopfAlgebra), reductiveCommHopfAlgPropertyOver ℤ K ∧
        CommHopfAlgCat.IsCentralIsogeny f ∧
        CommHopfAlgCat.kernelHopfIdeal f = D.splitMaximalTorus.torusKernel φ ∧
        (MonoidAlgebra.mapDomainBialgHom ℤ φ.weightMap.toAddMonoidHom.toMultiplicative).comp
          T.coordinateMap.hom = D.splitMaximalTorus.coordinateMap.hom.comp f.hom ∧
        ∃ E : T.RootGroups Q, ∀ i, E.rootHom i = f ≫ D.rootGroups.rootHom (φ.indexEquiv i) :=
  have hφ : Function.Injective φ.weightMap :=
    φ.injective_weightMap_of_finite_quotient_rootSpan rfl <|
      D.coordinateRootDatum.finite_quotient_rootSpan_of_corootKer_eq_bot
        D.corootKer_coordinateRootDatum
  ⟨_, _, _,
    D.rootGroups.reductiveCommHopfAlgPropertyOver_centralQuotient
      (fun k _ _ _ ↦
        D.reductiveCommHopfAlgPropertyOver_coordinateHopfAlgebra.connectedSpace_baseChange k) φ hφ,
    D.rootGroups.isCentralIsogeny_centralQuotientι _ φ hφ,
    D.rootGroups.kernelHopfIdeal_centralQuotientι _ φ hφ,
    D.rootGroups.mapDomainBialgHom_comp_centralQuotientTorus_coordinateMap _ φ hφ,
    D.rootGroups.centralQuotientRootGroups _ φ hφ,
    D.rootGroups.centralQuotientRootGroups_rootHom _ φ hφ⟩

end TauCeti.DynkinType.ChevalleyDatum
