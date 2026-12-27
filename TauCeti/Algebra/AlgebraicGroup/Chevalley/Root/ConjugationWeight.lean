/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Coordinate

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
  refine BialgHom.hasConjugationWeight_iff_forall.2 fun A _ _ s a ↦ ?_
  -- The criterion takes commutative semirings `A` over `ℤ`, and `pointsPresentation` rings.
  let : CommRing A := (algebraMap ℤ A).commSemiringToCommRing
  apply ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).injective
  have h := D.torusPoints_conj_rootSubgroupPoints γ A (SplitTorus.pointsMulEquiv s) a
  rw [mul_inv_eq_iff_eq_mul, ← SplitTorus.charOfPoint_weightCharacter,
    DiagonalizableGroup.charOfPoint_apply_coe] at h
  rw [map_mul, map_mul, mulEquiv_mapDomain_torusCoordinateMap,
    mulEquiv_mapDomain_rootSubgroupCoordinateMap, mulEquiv_mapDomain_rootSubgroupCoordinateMap,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, h]

end TauCeti.DynkinType.ChevalleyDatum
