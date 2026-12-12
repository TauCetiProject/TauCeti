/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Power
import TauCeti.AlgebraicGeometry.TangentSpace.NontrivialLift

/-!
# Ramification of power maps on smooth group schemes

When an integer vanishes in the base ring, the corresponding power map sends each first-order
point at the identity to the constant identity point. For smooth group schemes of positive
relative dimension over a local ring this obstructs formal unramifiedness. When the index
vanishes on the base, formal unramifiedness of the power map forces the structure morphism
to be formally unramified.
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

/-- Over a local ring, the power map of a smooth group scheme of positive relative dimension
is not formally unramified if its exponent vanishes in the base ring. -/
theorem not_formallyUnramified_zpow_of_intCast_eq_zero {R : Type u} [CommRing R] [IsLocalRing R]
    (G : Over (Spec (.of R))) [GrpObj G] {d : ℕ} [SmoothOfRelativeDimension d G.hom]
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
  have hpointComp : point ≫ 𝟙 G ^ n = 1 := by
    rw [GrpObj.comp_zpow, Category.comp_id]
    exact zpow_eq_one_of_tangentTestReduction_comp_eq_one point hpoint hn
  have hOneComp : (1 : tangentTest R R ⟶ G) ≫ 𝟙 G ^ n = 1 := by
    rw [GrpObj.comp_zpow, Category.comp_id, one_zpow]
  have hComp := congrArg Over.Hom.left (hpointComp.trans hOneComp.symm)
  have hReduction := congrArg Over.Hom.left
    (hpoint.trans (MonObj.comp_one (M := G) (tangentTestReduction R R)).symm)
  have hEq : point.left = (1 : tangentTest R R ⟶ G).left :=
    FormallyUnramified.hom_ext (tangentTestReduction R R).left
      (IsFirstOrderThickening.isNilpotent_ker _) _ hReduction hComp
  refine hxNe (hEq.trans ?_)
  rw [CategoryTheory.Hom.one_def, Over.comp_left, Over.toUnit_left]
  rfl

/-- When the index vanishes on the base, formal unramifiedness of multiplication forces
the structure morphism of the group scheme to be formally unramified. -/
theorem formallyUnramified_hom_of_formallyUnramified_zpow_left {S : Scheme.{u}}
    (G : Over S) [CommGrpObj G] {n : ℤ} (hn : (n : Γ(S, ⊤)) = 0)
    [FormallyUnramified (𝟙 G ^ n).left] : FormallyUnramified G.hom := by
  refine FormallyUnramified.of_hom_ext G.hom fun R R₀ φ hφ hker x y hred hbase ↦ ?_
  let i := Spec.map φ
  have : IsFirstOrderThickening i := (IsFirstOrderThickening.SpecMap_iff φ hφ).2
    (by rwa [← pow_two])
  let h := y ≫ G.hom
  let x' : Over.mk h ⟶ G := Over.homMk x hbase
  let y' : Over.mk h ⟶ G := Over.homMk y
  let ρ : (Over.mk h ⟶ G) →* (Over.mk (i ≫ h) ⟶ G) :=
    ((yonedaMonObj G).map (Quiver.Hom.op (Over.homMk i))).hom
  have H : ρ x' = ρ y' := by
    let j : Over.mk (i ≫ h) ⟶ Over.mk h := Over.homMk i
    calc
      ρ x' = j ≫ x' := yonedaMonObj_map_homMk_apply G i h x'
      _ = j ≫ y' := Over.OverMorphism.ext hred
      _ = ρ y' := (yonedaMonObj_map_homMk_apply G i h y').symm
  have hdmem : x' / y' ∈ infinitesimalPoints G i h := by
    rw [infinitesimalPoints_eq_ker]
    exact (ρ.div_mem_ker_iff).2 H
  let d : infinitesimalPoints G i h := ⟨x' / y', hdmem⟩
  have hn' : (n : Γ(Spec R, ⊤)) = 0 := by
    simpa only [map_intCast, map_zero] using congrArg h.appTop.hom hn
  have hd : (x' / y') ^ n = 1 :=
    congrArg Subtype.val (zpow_infinitesimalPoints_eq_one i h G hn' d)
  have he : x' ^ n = y' ^ n := by rwa [div_zpow, div_eq_one] at hd
  refine FormallyUnramified.hom_ext i (IsFirstOrderThickening.isNilpotent_ker i)
    (𝟙 G ^ n).left hred ?_
  calc
    x ≫ (𝟙 G ^ n).left = (x' ^ n).left := (Over.zpow_left x' n).symm
    _ = (y' ^ n).left := congrArg Over.Hom.left he
    _ = y ≫ (𝟙 G ^ n).left := Over.zpow_left y' n

end TauCeti.GroupScheme
