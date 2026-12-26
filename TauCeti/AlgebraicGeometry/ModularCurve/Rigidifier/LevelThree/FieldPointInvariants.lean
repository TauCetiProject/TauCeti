/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Geometry
public import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced

/-!
# Testing cyclic-subgroup invariants over a fixed algebraically closed field

Over a base on which `3` and `N` are invertible, one algebraically closed field, faithfully flat
over the base, detects equality of natural invariants of cyclic subgroups of order `N`
(`ModuliProblem.gammaZero_invariant_ext_of_fieldPoints`). By the level-three rigidification it is
enough to compare the invariants on the universal curve with a point of exact order `N` and a
basis of its three-torsion. Its base is smooth, so its fibre over the field is reduced, and
morphisms out of a reduced scheme of finite type over an algebraically closed field are
determined by the rational points.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite Topology

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B T : Scheme.{u}} {N : ℕ}

/-- Over a base on which `3` and `N` are invertible, scheme-valued natural invariants of cyclic
subgroups of order `N` are determined by their values on curves over a single faithfully flat
algebraically closed field over the base. -/
theorem gammaZero_invariant_ext_of_fieldPoints
    {K : Type u} [Field K] [IsAlgClosed K] (v : Spec (.of K) ⟶ B) [Flat v] [Surjective v]
    (h₃ : ∀ b : B, (3 : B.residueField b) ≠ 0) (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (t u : ∀ X : EllObj B, (gammaZero B N).obj (op X) → (X.base ⟶ T))
    (ht : ∀ {W X : EllObj B} (p : W ⟶ X) (a : (gammaZero B N).obj (op X)),
      p.base ≫ t X a = t W ((gammaZero B N).map p.op a))
    (hu : ∀ {W X : EllObj B} (p : W ⟶ X) (a : (gammaZero B N).obj (op X)),
      p.base ≫ u X a = u W ((gammaZero B N).map p.op a))
    (h : ∀ (E : EllipticCurveGeom (Spec (.of K)))
      (c : (gammaZero B N).obj (op (⟨_, v, E⟩ : EllObj B))),
        t ⟨_, v, E⟩ c = u ⟨_, v, E⟩ c)
    (X : EllObj B) (a : (gammaZero B N).obj (op X)) : t X a = u X a := by
  apply gammaZero_invariant_ext_of_levelThree h₃ t u ht hu _ X a
  let U := gammaOneLevelThreeFamily B N
  let c := gammaOneLevelThreeCyclic B N
  let Z := pullback U.structureMap v
  let b : Z ⟶ Spec (.of K) := pullback.snd _ _
  let π : Z ⟶ U.base := pullback.fst _ _
  have : Smooth U.structureMap := (smoothOfRelativeDimension_gammaOneLevelThreeFamily_structureMap
    B N fun _ ↦ (EllObj.universalLevelThree B).structureMap.natCast_residueField_ne_zero_iff.mpr
      (hN _)).smooth
  have : Smooth b := inferInstanceAs (Smooth (pullback.snd U.structureMap v))
  have : IsReduced Z := b.isReduced_of_smooth
  have : Epi π := Flat.epi_of_flat_of_surjective (pullback.fst U.structureMap v)
  apply (cancel_epi π).mp
  apply Scheme.Hom.ext_of_rationalPoints b
  intro p hp
  -- the rational point `p` of the fibre is a point of `U.base` over `v`, along which `U` pulls back
  have hπ : (p ≫ π) ≫ U.structureMap = v := by
    simpa [π, b, pullback.condition] using congrArg (· ≫ v) hp
  let g : Over.mk v ⟶ (EllObj.forget B).obj U := Over.homMk (p ≫ π) hπ
  have hg : (U.baseChangeHom g).base = p ≫ π :=
    (U.baseChangeHom_base g).trans (Over.homMk_left _ _)
  have htu : (U.baseChangeHom g).base ≫ t U c = (U.baseChangeHom g).base ≫ u U c := by
    rw [ht, hu]
    exact h _ _
  rw [← Category.assoc, ← Category.assoc]
  exact (congrArg (· ≫ t U c) hg.symm).trans (htu.trans (congrArg (· ≫ u U c) hg))

end TauCeti.AlgebraicGeometry.ModuliProblem
