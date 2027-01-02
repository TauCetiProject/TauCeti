/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Infinitesimal points of a group scheme

The reduction map on points is the monoid-valued Yoneda restriction. Its kernel consists
of points that restrict to the unit and is preserved by commutative squares of test schemes
and by homomorphisms of group schemes. The pullback adjunction identifies the infinitesimal
points before and after base change
(`TauCeti.GroupScheme.homEquiv_symm_mem_infinitesimalPoints_iff`).

## Main definitions

* `TauCeti.GroupScheme.infinitesimalPoints`: the subgroup of points whose restriction along
  a given morphism is the unit.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.GroupScheme

universe u

variable {T T' S : Scheme.{u}}

/-- If the unit point over `Y` factors through an open `U` of `G`, so does the unit point over
every `X` with a morphism `q : X ⟶ Y` over `S`. -/
theorem preimage_one_left_eq_top_of_hom {G : Over S} [MonObj G] {X Y : Over S} (q : X ⟶ Y)
    {U : G.left.Opens} (h : (1 : Y ⟶ G).left ⁻¹ᵁ U = ⊤) : (1 : X ⟶ G).left ⁻¹ᵁ U = ⊤ := by
  rw [← q.left_comp_one_left, Scheme.Hom.comp_preimage, h, Scheme.Hom.preimage_top]

section Subgroup

variable (G : Over S) (i : T ⟶ T') (h : T' ⟶ S)

local notation "P" => Over.mk h
local notation "P₀" => Over.mk (i ≫ h)
local notation "j" => (Over.homMk i : P₀ ⟶ P)

variable [GrpObj G]

/-- The subgroup of points of `G` over `h` whose restriction along `i` is the unit. -/
noncomputable def infinitesimalPoints : Subgroup (P ⟶ G) :=
  ((yonedaMonObj G).map (Quiver.Hom.op j)).hom.ker

/-- Infinitesimal points form the kernel of the monoid-valued Yoneda restriction. -/
theorem infinitesimalPoints_eq_ker :
    infinitesimalPoints G i h = ((yonedaMonObj G).map (Quiver.Hom.op j)).hom.ker :=
  (rfl)

variable {G i h}

/-- A point is infinitesimal for `i` exactly when its restriction along `i` is the unit. -/
@[simp]
theorem mem_infinitesimalPoints_iff {y : P ⟶ G} :
    y ∈ infinitesimalPoints G i h ↔ j ≫ y = 1 := by
  rw [infinitesimalPoints_eq_ker]
  refine (MonoidHom.mem_ker (f := _) (x := y)).trans ?_
  have hrestrict : ((yonedaMonObj G).map (Quiver.Hom.op j)).hom y = j ≫ y :=
    yonedaMonObj_map_hom_apply G (Quiver.Hom.op j) y
  exact ⟨fun hy ↦ hrestrict.symm.trans hy, fun hy ↦ hrestrict.trans hy⟩

/-- A quotient belongs to the reduction kernel exactly when the two points restrict equally. -/
@[simp high]
theorem div_mem_infinitesimalPoints_iff {x y : P ⟶ G} :
    x / y ∈ infinitesimalPoints G i h ↔ j ≫ x = j ≫ y := by
  rw [mem_infinitesimalPoints_iff, GrpObj.comp_div, div_eq_one]

/-- An infinitesimal point is characterized by equality with the underlying unit morphism
after restriction along `i`. -/
theorem mem_infinitesimalPoints_iff_left {y : P ⟶ G} :
    y ∈ infinitesimalPoints G i h ↔
      i ≫ y.left = i ≫ (1 : P ⟶ G).left := by
  rw [mem_infinitesimalPoints_iff, ← MonObj.comp_one j]
  exact ⟨fun h ↦ congr(($h).left), fun h ↦ Over.OverMorphism.ext h⟩

/-- A homomorphism of group schemes maps infinitesimal points to infinitesimal points. -/
theorem infinitesimalPoints_le_comap {H : Over S} [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    infinitesimalPoints G i h ≤ (infinitesimalPoints H i h).comap (IsMonHom.monoidHom f _) := by
  intro y hy
  rw [Subgroup.mem_comap, IsMonHom.monoidHom_apply, mem_infinitesimalPoints_iff] at *
  rw [← Category.assoc, hy, MonObj.one_comp]

end Subgroup

open scoped CategoryTheory.Obj in
/-- **Base change of infinitesimal points.** A point of the base change of `G` along `s` over
`t` is infinitesimal for `i` exactly when the corresponding point of `G` over `t ≫ s` is. -/
theorem homEquiv_symm_mem_infinitesimalPoints_iff (s : T ⟶ S) {G : Over S} [GrpObj G]
    {T₀ T₁ : Scheme.{u}} {i : T₀ ⟶ T₁} {t : T₁ ⟶ T}
    {y : Over.mk t ⟶ (Over.pullback s).obj G} :
    ((Over.mapPullbackAdj s).homEquiv (Over.mk t) G).symm y ∈ infinitesimalPoints G i (t ≫ s) ↔
      y ∈ infinitesimalPoints ((Over.pullback s).obj G) i t := by
  -- The statement reads a point from `(Over.map s).obj (Over.mk t)` as one from
  -- `Over.mk (t ≫ s)`, by definition (`Over.map_obj_left`, `Over.map_obj_hom`).
  rw [mem_infinitesimalPoints_iff_left, mem_infinitesimalPoints_iff_left]
  rw [Over.mapPullbackAdj_homEquiv_symm_left, ← Over.pullback_one_left_fst]
  let j : Over.mk (i ≫ t) ⟶ Over.mk t := Over.homMk i
  refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [reassoc_of% hy]⟩
  -- `IsPullback.of_hasPullback` is about `pullback G.hom s` and `pullback.snd G.hom s`. These are
  -- the source and the structure morphism of `(Over.pullback s).obj G` by definition
  -- (`Over.pullback_obj_left`, `Over.pullback_obj_hom`).
  have hj : j ≫ y = j ≫ 1 := Over.hom_ext_of_isPullback (.of_hasPullback G.hom s) <| by
    simpa only [j, Over.comp_left, Over.homMk_left, Category.assoc] using hy
  simpa only [j, Over.comp_left, Over.homMk_left] using congrArg Over.Hom.left hj

/-- Restriction along `q` carries infinitesimal points for `i` to infinitesimal points for `i'`
when `q` and `k` give a commutative square from `i'` to `i`. -/
theorem comp_mem_infinitesimalPoints {G : Over S} [GrpObj G] {X X' Y Y' : Scheme.{u}}
    {t : X ⟶ S} {t' : Y ⟶ S} {i : X' ⟶ X} {i' : Y' ⟶ Y} {k : Y' ⟶ X'}
    {y : Over.mk t ⟶ G} (hy : y ∈ infinitesimalPoints G i t) (q : Over.mk t' ⟶ Over.mk t)
    (hsq : i' ≫ q.left = k ≫ i) : q ≫ y ∈ infinitesimalPoints G i' t' := by
  rw [mem_infinitesimalPoints_iff_left] at hy ⊢
  rw [Over.comp_left, ← q.left_comp_one_left, reassoc_of% hsq, reassoc_of% hsq, hy]

/-- If `i` is surjective on points and the unit point factors through `U`, then every point
that is infinitesimal for `i` also factors through `U`. -/
theorem preimage_left_eq_top_of_mem_infinitesimalPoints {G : Over S} [GrpObj G]
    {X X' : Scheme.{u}} {t : X ⟶ S} {i : X' ⟶ X} [Surjective i] {U : G.left.Opens}
    (hU : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ U = ⊤) {y : Over.mk t ⟶ G}
    (hy : y ∈ infinitesimalPoints G i t) : y.left ⁻¹ᵁ U = ⊤ := by
  refine (i.preimage_eq_top_iff_of_surjective (y.left ⁻¹ᵁ U)).mp ?_
  rw [← Scheme.Hom.comp_preimage, mem_infinitesimalPoints_iff_left.1 hy,
    Scheme.Hom.comp_preimage, hU, Scheme.Hom.preimage_top]

end TauCeti.GroupScheme
