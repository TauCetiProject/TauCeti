/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.Coarse.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Geometric points of the coarse cyclic moduli scheme

When 3 and N are invertible on the base, two cyclic pairs over a separably closed field
give the same quotient point precisely when they are isomorphic over the identity.
Over an algebraically closed field every quotient point comes from a cyclic pair.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics
  Studies 108, Princeton University Press, 1985, §8.1.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {K : Type u} [Field K] {N : ℕ}
  (h₃ : ∀ b : B, (3 : B.residueField b) ≠ 0)
  {b : Spec (.of K) ⟶ B} {E F : EllipticCurveGeom (Spec (.of K))}

variable (hN : ∀ b : B, (N : B.residueField b) ≠ 0)

/-- When 3 and N are invertible on B, two cyclic pairs over a separably closed field have
the same classifying point exactly when an isomorphism over the identity carries one subgroup
to the other. -/
theorem toCyclicInvariantQuotient_eq_iff_exists_iso [IsSepClosed K]
    (a : (gammaZero B N).obj (op (⟨_, b, E⟩ : EllObj B)))
    (c : (gammaZero B N).obj (op (⟨_, b, F⟩ : EllObj B))) :
    toCyclicInvariantQuotient h₃ hN a = toCyclicInvariantQuotient h₃ hN c ↔
    ∃ e : (⟨_, b, E⟩ : EllObj B) ≅ (⟨_, b, F⟩ : EllObj B),
      e.hom.base = 𝟙 _ ∧ (gammaZero B N).map e.hom.op c = a := by
  let X : EllObj B := ⟨_, b, E⟩
  let Y : EllObj B := ⟨_, b, F⟩
  constructor
  · intro h
    have hK : ((3 : ℕ) : K) ≠ 0 :=
      (Spec.natCast_residueField_ne_zero_iff default).mp
        (b.natCast_residueField_ne_zero_iff.mpr (h₃ _))
    have h3 : (3 : K) ≠ 0 := by simpa using hK
    have hn : (N : K) ≠ 0 :=
      (Spec.natCast_residueField_ne_zero_iff default).mp
        (b.natCast_residueField_ne_zero_iff.mpr (hN _))
    obtain ⟨f, hf⟩ := exists_hom_gammaOneLevelThreeFamily_of_isSepClosed h3 hn a
    obtain ⟨g, hg⟩ := exists_hom_gammaOneLevelThreeFamily_of_isSepClosed h3 hn c
    have H : f.base ≫ cyclicInvariantProjection B N = g.base ≫ cyclicInvariantProjection B N := by
      rw [← toCyclicInvariantQuotient_universal h₃ hN, ← toCyclicInvariantQuotient_map,
        ← toCyclicInvariantQuotient_map, hf, hg]
      exact h
    obtain ⟨k, hk⟩ := InvariantQuotient.exists_comp_eq_of_comp_projection_eq
      (hasInvariantAffineCover_gammaOneLevelThreeBaseAction B N) H
    rw [gammaOneLevelThreeBaseAction_asIso_hom] at hk
    let σ := (gammaOneLevelThreeAction B N k).asIso.hom
    have hb : (𝟙 (Spec (.of K))) ≫ g.base = (f ≫ σ).base := by
      rw [Category.id_comp, EllObj.comp_base]
      exact hk.symm
    let m : X ⟶ Y := EllObj.Hom.lift g (f ≫ σ) (𝟙 _) hb
    have hm : m.base = 𝟙 _ := EllObj.Hom.lift_base _ _ _ _
    have : IsIso m := (EllObj.isIso_iff_isIso_base X m).mpr (by rw [hm]; infer_instance)
    refine ⟨asIso m, hm, ?_⟩
    rw [asIso_hom]
    rw [← hg, ← Functor.map_comp_apply, ← op_comp, EllObj.Hom.lift_comp, op_comp,
      Functor.map_comp_apply, gammaZero_map_gammaOneLevelThreeAction, hf]
  · rintro ⟨e, he, ha⟩
    rw [← ha, toCyclicInvariantQuotient_map, he, Category.id_comp]

/-- When 3 and N are invertible on B, every point of the quotient over an algebraically
closed field classifies an elliptic curve with a cyclic subgroup over that field. -/
theorem exists_cyclicPair_toCyclicInvariantQuotient_eq [IsAlgClosed K]
    (p : Spec (.of K) ⟶ cyclicInvariantQuotient B N) :
    ∃ (E : EllipticCurveGeom (Spec (.of K)))
      (a : (gammaZero B N).obj (op (⟨_, p ≫ cyclicInvariantStructureMap B N, E⟩ : EllObj B))),
      toCyclicInvariantQuotient h₃ hN a = p := by
  obtain ⟨q, hq⟩ := ((cyclicInvariantProjection B N).exists_comp_eq_iff_mem_range p).mpr
    (Surjective.surj _)
  let V := gammaOneLevelThreeFamily B N
  have e : p ≫ cyclicInvariantStructureMap B N = q ≫ V.structureMap := by
    rw [← hq, Category.assoc, cyclicInvariantProjection_cyclicInvariantStructureMap]
  rw [e]
  let k := V.baseChangeFunctorHom (Over.mk q)
  refine ⟨V.curve.baseChange q, (gammaZero B N).map k.op (gammaOneLevelThreeCyclic B N), ?_⟩
  -- Unfolding EllObj.baseChangeFunctor identifies the displayed triple with the functor
  -- object required to match toCyclicInvariantQuotient_map.
  change toCyclicInvariantQuotient h₃ hN ((gammaZero B N).map k.op _) = p
  rw [toCyclicInvariantQuotient_map, toCyclicInvariantQuotient_universal]
  -- The base of the family pulled back along q is definitionally Spec K.
  simp only [k, EllObj.baseChangeFunctorHom_base, Over.mk_hom]
  exact hq

end TauCeti.AlgebraicGeometry.ModuliProblem
