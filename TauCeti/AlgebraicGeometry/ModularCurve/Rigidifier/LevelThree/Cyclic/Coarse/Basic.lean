/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.InvariantQuotient
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.InvariantDescent
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.LocalOrbits

/-!
# The classifying map to the coarse cyclic-level curve

Over a base on which 3 and N are invertible, the projection on the marked family descends
to every elliptic curve with a cyclic subgroup of order N. Its target is universal for
natural maps to arbitrary schemes.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics
  Studies 108, Princeton University Press, 1985, §8.1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ}
  (h₃ : ∀ b : B, (3 : B.residueField b) ≠ 0)
  (hN : ∀ b : B, (N : B.residueField b) ≠ 0)

include hN in
/-- The invariant projection takes the same value on two classifying maps of one cyclic subgroup. -/
private theorem comp_cyclicInvariantProjection_eq {W : EllObj B}
    (k l : W ⟶ gammaOneLevelThreeFamily B N)
    (h : (gammaZero B N).map k.op (gammaOneLevelThreeCyclic B N) =
      (gammaZero B N).map l.op (gammaOneLevelThreeCyclic B N)) :
    k.base ≫ cyclicInvariantProjection B N = l.base ≫ cyclicInvariantProjection B N :=
  comp_eq_of_gammaOneLevelThreeAction_comp_eq
    (fun _ ↦ W.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)) _
    (fun g ↦ by
      rw [← gammaOneLevelThreeBaseAction_asIso_hom, cyclicInvariantProjection,
        InvariantQuotient.asIso_hom_projection]) k l h

/-- Over a base where 3 and N are invertible, the classifying map of an elliptic family with
a cyclic subgroup of order N to the invariant quotient. -/
noncomputable def toCyclicInvariantQuotient {X : EllObj B} (a : (gammaZero B N).obj (op X)) :
    X.base ⟶ cyclicInvariantQuotient B N :=
  descInvariant (cyclicInvariantProjection B N)
    (comp_cyclicInvariantProjection_eq hN)
    (fun _ a ↦ isFppfLocallyPullback_gammaOneLevelThreeCyclic h₃ a) X a

/-- Pulling back a family composes its classifying map with the base morphism. -/
@[simp]
theorem toCyclicInvariantQuotient_map {W X : EllObj B} (p : W ⟶ X)
    (a : (gammaZero B N).obj (op X)) :
    toCyclicInvariantQuotient h₃ hN ((gammaZero B N).map p.op a) =
      p.base ≫ toCyclicInvariantQuotient h₃ hN a :=
  (descInvariant_naturality _ (comp_cyclicInvariantProjection_eq hN) _ p a).symm

/-- The universal marked family maps by the invariant-ring projection. -/
@[simp]
theorem toCyclicInvariantQuotient_universal :
    toCyclicInvariantQuotient h₃ hN (gammaOneLevelThreeCyclic B N) =
      cyclicInvariantProjection B N :=
  descInvariant_self _ (comp_cyclicInvariantProjection_eq hN) _

/-- When 3 and N are invertible on B, every scheme-valued natural invariant of elliptic curves
with a cyclic subgroup of order N factors uniquely through the classifying map. -/
theorem existsUnique_toCyclicInvariantQuotient_desc {T : Scheme.{u}}
    (t : ∀ X : EllObj B, (gammaZero B N).obj (op X) → (X.base ⟶ T))
    (ht : ∀ {W X : EllObj B} (p : W ⟶ X) (a : (gammaZero B N).obj (op X)),
      p.base ≫ t X a = t W ((gammaZero B N).map p.op a)) :
    ∃! d : cyclicInvariantQuotient B N ⟶ T, ∀ (X : EllObj B) (a : (gammaZero B N).obj (op X)),
      toCyclicInvariantQuotient h₃ hN a ≫ d = t X a := by
  obtain ⟨d, hd, huniq⟩ := InvariantQuotient.existsUnique_projection_comp_eq
    (hasInvariantAffineCover_gammaOneLevelThreeBaseAction B N)
    (t _ (gammaOneLevelThreeCyclic B N)) (fun g ↦ by
      rw [gammaOneLevelThreeBaseAction_asIso_hom, ht, gammaZero_map_gammaOneLevelThreeAction])
  refine ⟨d, ?_, ?_⟩
  · apply gammaZero_invariant_ext_of_levelThree h₃
      (t := fun _ a ↦ toCyclicInvariantQuotient h₃ hN a ≫ d) (u := t) _ (fun p ↦ ht p)
    · simpa only [toCyclicInvariantQuotient_universal] using hd
    · intro W X p a
      rw [toCyclicInvariantQuotient_map, Category.assoc]
  · intro d' hd'
    exact huniq d' (by
      simpa only [toCyclicInvariantQuotient_universal] using hd' _ (gammaOneLevelThreeCyclic B N))

/-- The classifying map is a morphism over the base. -/
@[reassoc (attr := simp)]
theorem toCyclicInvariantQuotient_structureMap {X : EllObj B}
    (a : (gammaZero B N).obj (op X)) :
    toCyclicInvariantQuotient h₃ hN a ≫ cyclicInvariantStructureMap B N = X.structureMap := by
  apply gammaZero_invariant_ext_of_levelThree h₃
    (fun _ a ↦ toCyclicInvariantQuotient h₃ hN a ≫ cyclicInvariantStructureMap B N)
    (fun X _ ↦ X.structureMap) _ (fun p _ ↦ p.base_structureMap) _ X a
  · intro W X p a
    rw [toCyclicInvariantQuotient_map, Category.assoc]
  · rw [toCyclicInvariantQuotient_universal, cyclicInvariantProjection, cyclicInvariantStructureMap,
      InvariantQuotient.projection_desc]

end TauCeti.AlgebraicGeometry.ModuliProblem
