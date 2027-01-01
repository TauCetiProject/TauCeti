/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Coordinate
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight.Torus

/-!
# The torus of a Chevalley datum acts on the root subgroups through the roots

Let `D` be a Chevalley datum with group scheme `G_D` over `ℤ`. Its torus acts on the root subgroup
`x_γ : 𝔾ₐ → G_D` of a root `γ` by `t x_γ(a) t⁻¹ = x_γ(γ(t) a)`. We state this for the homomorphisms
of Hopf algebras `D.torusCoordinateMap : ℤ[G_D] → ℤ[T_D]` and
`D.rootSubgroupCoordinateMap γ : ℤ[G_D] → ℤ[𝔾ₐ]`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.hasConjugationWeight_rootSubgroupCoordinateMap`: the torus
  acts on a root subgroup through the root.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, 1.1.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- **The torus of a Chevalley datum acts on a root subgroup through the root.** -/
theorem hasConjugationWeight_rootSubgroupCoordinateMap (γ : Fin t.numRoots) :
    (D.rootSubgroupCoordinateMap γ).hom.HasConjugationWeight D.torusCoordinateMap.hom
      (SplitTorus.weightCharacter (D.coordinateRoot γ)) := by
  refine BialgHom.hasConjugationWeight_weightCharacter_iff_forall.2 fun A _ _ s a ↦
    ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).injective ?_
  simpa only [map_mul, D.mulEquiv_mapDomain_torusCoordinateMap A,
    D.mulEquiv_mapDomain_rootSubgroupCoordinateMap _ A, MulEquiv.apply_symm_apply] using
    mul_inv_eq_iff_eq_mul.mp (D.torusPoints_conj_rootSubgroupPoints γ A s a)

end TauCeti.DynkinType.ChevalleyDatum
