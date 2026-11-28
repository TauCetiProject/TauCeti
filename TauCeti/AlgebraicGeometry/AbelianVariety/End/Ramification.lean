/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Power
import TauCeti.AlgebraicGeometry.TangentSpace.NontrivialLift

/-!
# Ramification of multiplication on an abelian variety

When an integer vanishes in the ground field, multiplication by that integer kills each
infinitesimal point at the identity. In positive dimension such a point can differ from the
constant identity point, so multiplication is not formally unramified.

## References

* [Stacks Project, Tag 0BFH](https://stacks.math.columbia.edu/tag/0BFH).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open GroupScheme
open scoped Hom

universe u

variable {K : Type u} [Field K]

/-- Multiplication by an integer that vanishes in the ground field is not formally unramified
on a positive-dimensional abelian variety. In particular it is not étale. -/
theorem not_formallyUnramified_mulBy_of_intCast_eq_zero
    (A : AbelianVariety K) (hA : 0 < A.dim) {n : ℤ} (hn : (n : K) = 0) :
    ¬ FormallyUnramified (Hom.toSchemeHom (A.mulBy n)) := by
  intro h
  let := h
  have hd : 0 < Module.finrank K A.TangentSpace := Nat.pos_of_ne_zero fun hzero ↦
    (ne_of_gt hA) (by simpa only [hzero, Nat.cast_zero] using (finrank_tangentSpace_eq_dim A).symm)
  obtain ⟨x, hx, hxOver, hxNe⟩ :=
    exists_ne_trivial_dualNumber_lift A.toOver.hom hd
      A.zeroSection (zeroSection_comp_toOver_hom A)
  let point : tangentTest K K ⟶ A.toOver := Over.homMk x hxOver
  have hpoint : tangentTestReduction K K ≫ point = 1 := by
    apply Over.OverMorphism.ext
    rw [CategoryTheory.Hom.one_def]
    simp only [Over.comp_left, Over.toUnit_left, Over.mk_hom, tangentTestReduction_left]
    exact hx.trans (Category.id_comp _).symm
  let forgetEnd : (A ⟶ A) →* (A.toOver ⟶ A.toOver) :=
    { toFun := Hom.toOverHom
      map_one' := Hom.toOverHom_one
      map_mul' := Hom.toOverHom_mul }
  have hpointComp : point ≫ Hom.toOverHom (A.mulBy n) = 1 := by
    have hmap : Hom.toOverHom (𝟙 A ^ n) = Hom.toOverHom (𝟙 A) ^ n :=
      map_zpow forgetEnd (𝟙 A) n
    rw [mulBy_eq_zpow, hmap, Hom.toOverHom_id, GrpObj.comp_zpow, Category.comp_id]
    exact zpow_eq_one_of_tangentTestReduction_comp_eq_one point hpoint hn
  have hComp := congrArg Over.Hom.left
    (hpointComp.trans (MonObj.one_comp (X := tangentTest K K) (Hom.toOverHom (A.mulBy n))).symm)
  have hReduction := congrArg Over.Hom.left
    (hpoint.trans (MonObj.comp_one (M := A.toOver) (tangentTestReduction K K)).symm)
  have hEq : point.left = (1 : tangentTest K K ⟶ A.toOver).left :=
    FormallyUnramified.hom_ext (tangentTestReduction K K).left
      (IsFirstOrderThickening.isNilpotent_ker _) _ hReduction hComp
  refine hxNe (hEq.trans ?_)
  rw [CategoryTheory.Hom.one_def]
  simp only [Over.comp_left, Over.toUnit_left]
  rfl

end TauCeti.AlgebraicGeometry.AbelianVariety
