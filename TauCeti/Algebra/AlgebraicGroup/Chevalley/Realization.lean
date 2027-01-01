/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.RootGroups
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Central.Quotient
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Cover
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Reductive

/-!
# Split groups over `ℤ` from central quotients of Chevalley groups

Let `D` be a Chevalley datum, with group scheme `G_D` over `ℤ` and root datum `P`, and let `Q → P`
be a morphism of root data of the same rank that is injective on characters. We show that `Q` is the
root datum of a split reductive group scheme over `ℤ`, namely of the quotient of `G_D` by the finite
central subgroup of its torus whose character group is the cokernel of `Q → P` on characters.

If `D` is simply connected, so that the characters are the weight lattice, then the character
lattice of `Q` can be any lattice between the root lattice and the weight lattice.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.exists_reductive_rootGroups`: a split reductive group scheme
  over `ℤ` with root datum `Q`, and a central isogeny to it from `G_D`.

## References

* B. Conrad, *Reductive group schemes*, Theorem 6.1.16(1) and §6.3.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4, and Exposé XXV,
  Théorème 1.1.
-/

public section

open CategoryTheory

namespace TauCeti.DynkinType.ChevalleyDatum

-- Match tensor products to the `ℤ`-algebra structure used by scalar extension.
attribute [local instance high] Algebra.toModule

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- **Split reductive groups over `ℤ` for the root data that map to a Chevalley datum.** Let `Q` be
a root datum with a morphism `φ` to the root datum of the Chevalley datum `D` that is injective on
characters, where both have the same rank. Then there are a reductive group scheme over `ℤ`, a split
maximal torus of it with a system of root groups for `Q`, and a central isogeny to it from the group
scheme of `D`. The kernel of the isogeny is that of the homomorphism of tori given by `φ`. -/
theorem exists_reductive_rootGroups {ι Y : Type*} [AddCommGroup Y]
    {Q : RootDatum ι (ULift.{0} (Fin t.rank) →₀ ℤ) Y} (φ : Q.Hom D.coordinateRootDatum)
    (hφ : Function.Injective φ.weightMap) :
    ∃ (K : FiniteTypeCommHopfAlgCat.{0, 0} ℤ) (T : SplitMaximalTorus ℤ K.obj t.rank)
      (f : K.obj ⟶ D.coordinateHopfAlgebra), reductiveCommHopfAlgPropertyOver ℤ K ∧
        Nonempty (T.RootGroups Q) ∧ CommHopfAlgCat.IsCentralIsogeny f ∧
        CommHopfAlgCat.kernelHopfIdeal f = D.splitMaximalTorus.torusKernel φ :=
  ⟨_, _, _,
    D.rootGroups.reductiveCommHopfAlgPropertyOver_centralQuotient
      D.connectedSpace_tensorProduct_coordinateHopfAlgebra φ hφ,
    ⟨D.rootGroups.centralQuotientRootGroups _ φ hφ⟩,
    D.rootGroups.isCentralIsogeny_centralQuotientι _ φ hφ,
    D.rootGroups.kernelHopfIdeal_centralQuotientι _ φ hφ⟩

end TauCeti.DynkinType.ChevalleyDatum
