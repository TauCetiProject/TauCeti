/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.Coarse.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.FieldPoints
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Geometric points of the coarse cyclic moduli scheme

Over an algebraically closed field of characteristic different from three, every cyclic
subgroup admits a generator and a full level-three marking. When 3 and N are invertible
on the base, the geometric points of the quotient classify cyclic pairs up to isomorphism.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics
  Studies 108, Princeton University Press, 1985, §8.1.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K] {N : ℕ}
  (h₃ : ∀ b : B, (3 : B.residueField b) ≠ 0)
  {b : Spec (.of K) ⟶ B} {E F : EllipticCurveGeom (Spec (.of K))}

/-- Over an algebraically closed field of characteristic different from three, a cyclic
subgroup admits a lift to the universal family with generator and level-three basis. -/
theorem exists_hom_gammaOneLevelThreeFamily_of_isAlgClosed (h : (3 : K) ≠ 0)
    (a : (gammaZero B N).obj (op (⟨_, b, E⟩ : EllObj B))) :
    ∃ f : (⟨_, b, E⟩ : EllObj B) ⟶ gammaOneLevelThreeFamily B N,
      (gammaZero B N).map f.op (gammaOneLevelThreeCyclic B N) = a := by
  let X : EllObj B := ⟨_, b, E⟩
  obtain ⟨P, hP, hI⟩ := (gammaZeroEquiv X a).property.exists_generator_of_isAlgClosed
  obtain ⟨φ, hφ⟩ := E.exists_isFiberwiseInjective (N := 3) (by simpa using h)
  let u : (gammaOne B N ⊗ gammaNaive B 3).obj (op X) :=
    ⟨(gammaOneEquiv X).symm ⟨P, hP⟩, (naiveLevelEquiv X).symm ⟨φ, hφ⟩⟩
  refine ⟨(gammaOneLevelThreeRepresentableBy B N).homEquiv.symm u, ?_⟩
  rw [← gammaOneToGammaZero_app_gammaOneLevelThreeRepresentableBy_homEquiv_fst,
    Equiv.apply_symm_apply]
  apply (gammaZeroEquiv X).injective
  apply Subtype.ext
  rw [gammaZeroEquiv_gammaOneToGammaZero_app]
  simpa only [u, Equiv.apply_symm_apply] using hI.symm

variable (hN : ∀ b : B, (N : B.residueField b) ≠ 0)

/-- When 3 and N are invertible on B, two geometric cyclic pairs have the same classifying
point exactly when an isomorphism over the identity carries one subgroup to the other. -/
theorem toCyclicInvariantQuotient_eq_iff_exists_iso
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
    obtain ⟨f, hf⟩ := exists_hom_gammaOneLevelThreeFamily_of_isAlgClosed h3 a
    obtain ⟨g, hg⟩ := exists_hom_gammaOneLevelThreeFamily_of_isAlgClosed h3 c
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
theorem exists_cyclicPair_toCyclicInvariantQuotient_eq
    (p : Spec (.of K) ⟶ cyclicInvariantQuotient B N) :
    ∃ (E : EllipticCurveGeom (Spec (.of K)))
      (a : (gammaZero B N).obj (op (⟨_, p ≫ cyclicInvariantStructureMap B N, E⟩ : EllObj B))),
      toCyclicInvariantQuotient h₃ hN a = p := by
  obtain ⟨q, hq⟩ := ((cyclicInvariantProjection B N).exists_comp_eq_iff_mem_range p).mpr
    (Surjective.surj _)
  let V := gammaOneLevelThreeFamily B N
  have e : p ≫ cyclicInvariantStructureMap B N = q ≫ V.structureMap := by
    rw [← hq, Category.assoc, cyclicInvariantProjection, cyclicInvariantStructureMap,
      InvariantQuotient.projection_desc]
  rw [e]
  let k := V.baseChangeFunctorHom (Over.mk q)
  refine ⟨V.curve.baseChange q, (gammaZero B N).map k.op (gammaOneLevelThreeCyclic B N), ?_⟩
  -- Unfolding EllObj.baseChangeFunctor identifies the displayed triple with the functor
  -- object required to match toCyclicInvariantQuotient_map.
  change toCyclicInvariantQuotient h₃ hN ((gammaZero B N).map k.op _) = p
  rw [toCyclicInvariantQuotient_map, toCyclicInvariantQuotient_universal,
    EllObj.baseChangeFunctorHom_base]
  exact hq

end TauCeti.AlgebraicGeometry.ModuliProblem
