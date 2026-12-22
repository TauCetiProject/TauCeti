/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.Derivation
import TauCeti.AlgebraicGeometry.TangentSpace.SplitSquareZero
import TauCeti.AlgebraicGeometry.TangentSpace.NontrivialLift

/-!
# Ramification of power maps on smooth group schemes

When an integer vanishes in the base ring, the corresponding power map sends each first-order
point at the identity to the constant identity point. For smooth group schemes of positive
relative dimension over a local ring this obstructs formal unramifiedness.
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

/-- Over a local ring, the power map of a smooth group scheme of positive relative dimension
is not formally unramified if its exponent vanishes in the base ring. -/
theorem not_formallyUnramified_zpow_id_left_of_intCast_eq_zero {R : Type u} [CommRing R]
    [IsLocalRing R] (G : Over (Spec (.of R))) [GrpObj G] {d : ℕ} [SmoothOfRelativeDimension d G.hom]
    (hd : 0 < d) {n : ℤ} (hn : (n : R) = 0) : ¬ FormallyUnramified (𝟙 G ^ n).left := by
  intro h
  let := h
  have he : η[G].left ≫ G.hom = 𝟙 (Spec (.of R)) := by
    simpa only [Over.tensorUnit_hom] using η[G].w
  obtain ⟨x, hx, hxOver, hxNe⟩ := exists_ne_trivial_dualNumber_lift G.hom hd η[G].left he
  let point : tangentTest R R ⟶ G := Over.homMk x hxOver
  have hpoint : tangentTestReduction R R ≫ point = 1 := by
    apply Over.OverMorphism.ext
    rw [CategoryTheory.Hom.one_def]
    simp only [Over.comp_left, Over.toUnit_left, Over.mk_hom, tangentTestReduction_left]
    exact hx.trans (Category.id_comp _).symm
  have hReduction := congrArg Over.Hom.left
    (hpoint.trans (MonObj.comp_one (M := G) (tangentTestReduction R R)).symm)
  have hpointComp : point ≫ 𝟙 G ^ n = 1 := by
    rw [GrpObj.comp_zpow, Category.comp_id]
    let i := (tangentTestReduction R R).left
    let t := (tangentTest R R).hom
    have hzero : i.app ⊤ (n : Γ((tangentTest R R).left, ⊤)) = 0 := by
      -- Use the global-sections form of the map to identify its target ring.
      change i.appTop (n : Γ((tangentTest R R).left, ⊤)) = 0
      rw [map_intCast]
      simpa only [map_intCast, map_zero] using congrArg (Scheme.ΓSpecIso (.of R)).inv hn
    let p : infinitesimalPoints G i t := ⟨point, mem_infinitesimalPoints_iff_left.mpr hReduction⟩
    exact congrArg Subtype.val
      (zpow_infinitesimalPoints_eq_one_of_app_intCast_eq_zero i t G hzero p)
  have hOneComp : (1 : tangentTest R R ⟶ G) ≫ 𝟙 G ^ n = 1 := by
    rw [GrpObj.comp_zpow, Category.comp_id, one_zpow]
  have hComp := congrArg Over.Hom.left (hpointComp.trans hOneComp.symm)
  have hEq : point.left = (1 : tangentTest R R ⟶ G).left :=
    FormallyUnramified.hom_ext (tangentTestReduction R R).left
      (IsFirstOrderThickening.isNilpotent_ker _) _ hReduction hComp
  refine hxNe (hEq.trans ?_)
  rw [CategoryTheory.Hom.one_def, Over.comp_left, Over.toUnit_left]
  rfl

end TauCeti.GroupScheme
