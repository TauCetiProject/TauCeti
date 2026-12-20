/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Torsor
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.Derivation
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Formally unramified multiplication on commutative group schemes

When an integer is invertible on the base, multiplication by that integer on a commutative
group scheme is formally unramified.
Across a first-order thickening, the correction to a lift of the underlying point is the unique
integer root of the discrepancy in the reduction kernel.

## References

* [Stacks Project, Section 37.6](https://stacks.math.columbia.edu/tag/02H7), especially
  Definition 37.6.1 and Lemma 37.6.2, for uniqueness of lifts across first-order thickenings.
* [Stacks Project, Lemma 39.9.9](https://stacks.math.columbia.edu/tag/0BFH): its étaleness result
  implies formal unramifiedness for prime-to-characteristic multiplication on nonzero abelian
  varieties over a field.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite TopologicalSpace
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

universe u

local notation "j[" i ", " h "]" => (Over.homMk i : Over.mk (i ≫ h) ⟶ Over.mk h)

private theorem existsUnique_root_over {T T' S : Scheme.{u}} (i : T ⟶ T')
    [IsFirstOrderThickening i] (h : T' ⟶ S) (G : Over S) [CommGrpObj G]
    {n : ℤ} (hn : IsUnit (n : Γ(T', ⊤)))
    {x : Over.mk (i ≫ h) ⟶ G} {b y : Over.mk h ⟶ G} :
    j[i, h] ≫ b = x → j[i, h] ≫ y = x ^ n →
      ∃! z : Over.mk h ⟶ G, j[i, h] ≫ z = x ∧ z ^ n = y := by
  let r : (Over.mk h ⟶ G) →* (Over.mk (i ≫ h) ⟶ G) := ((yonedaMonObj G).map j[i, h].op).hom
  have hr : Function.Bijective (fun k : r.ker ↦ k ^ n) := by
    have hker : r.ker = infinitesimalPoints G i h := (infinitesimalPoints_eq_ker G i h).symm
    rw [hker]
    exact bijective_zpow_infinitesimalPoints_of_isUnit i h G hn
  have happly (l : Over.mk h ⟶ G) : r l = j[i, h] ≫ l :=
    yonedaMonObj_map_hom_apply G j[i, h].op l
  simpa only [happly] using
    (MonoidHom.existsUnique_map_eq_and_zpow_eq_of_bijective_ker_zpow r hr
      (x := x) (b := b) (y := y))

private theorem existsUnique_root_over_of_thickeningLift {T T' S : Scheme.{u}} (i : T ⟶ T')
    [IsFirstOrderThickening i] (G : Over S) [CommGrpObj G]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) (x : T ⟶ G.left) (y : T' ⟶ G.left)
    (w : x ≫ (𝟙 G ^ n).left = i ≫ y)
    (b : ThickeningLift i x G.hom (y ≫ G.hom)) :
    ∃! l : Over.mk (y ≫ G.hom) ⟶ G,
      j[i, y ≫ G.hom] ≫ l = Over.homMk x ((𝟙 G ^ n).comp_hom_eq_of_comm w) ∧
        l ^ n = Over.homMk y := by
  let z : Over.mk (i ≫ y ≫ G.hom) ⟶ G := Over.homMk x ((𝟙 G ^ n).comp_hom_eq_of_comm w)
  let y' : Over.mk (y ≫ G.hom) ⟶ G := Over.homMk y
  let e := ThickeningLift.equivOverHom i (y ≫ G.hom) z
  have hy : j[i, y ≫ G.hom] ≫ y' = z ^ n :=
    Over.OverMorphism.ext (w.symm.trans (z.left_comp_zpow_left n))
  have hn' : IsUnit (n : Γ(T', ⊤)) := by
    simpa only [map_intCast] using hn.map (y ≫ G.hom).appTop.hom
  exact existsUnique_root_over i (y ≫ G.hom) G hn' (e b).property hy

/-- A lift over the base gives existence and uniqueness of lifts through the power map at an
invertible integer. -/
theorem nonempty_and_subsingleton_thickeningLift_zpow {T T' S : Scheme.{u}} (i : T ⟶ T')
    [IsFirstOrderThickening i] (G : Over S) [CommGrpObj G]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) (x : T ⟶ G.left) (y : T' ⟶ G.left)
    (w : x ≫ (𝟙 G ^ n).left = i ≫ y) (b : ThickeningLift i x G.hom (y ≫ G.hom)) :
    Nonempty (ThickeningLift i x (𝟙 G ^ n).left y) ∧
      Subsingleton (ThickeningLift i x (𝟙 G ^ n).left y) := by
  let h := y ≫ G.hom
  let x' : Over.mk (i ≫ h) ⟶ G := Over.homMk x ((𝟙 G ^ n).comp_hom_eq_of_comm w)
  let y' : Over.mk h ⟶ G := Over.homMk y
  let e := ThickeningLift.equivOverHomOver i h x' (𝟙 G ^ n) y'
  have hroots : ∃! l : Over.mk h ⟶ G, j[i, h] ≫ l = x' ∧ l ≫ 𝟙 G ^ n = y' := by
    simpa only [GrpObj.comp_zpow, Category.comp_id] using
      existsUnique_root_over_of_thickeningLift i G hn x y w b
  have h := (unique_iff_subsingleton_and_nonempty _).mp
    ((unique_subtype_iff_existsUnique _).mpr hroots)
  exact ⟨e.nonempty_congr.mpr h.2, e.subsingleton_congr.mpr h.1⟩

private theorem subsingleton_thickeningLift_zpow {T T' S : Scheme.{u}} (i : T ⟶ T')
    [IsFirstOrderThickening i] (G : Over S) [CommGrpObj G]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) (x : T ⟶ G.left) (y : T' ⟶ G.left) :
    Subsingleton (ThickeningLift i x (𝟙 G ^ n).left y) := by
  refine ⟨fun p q ↦ ?_⟩
  have w : x ≫ (𝟙 G ^ n).left = i ≫ y := by
    rw [← p.comp_hom, Category.assoc, p.hom_comp]
  exact (nonempty_and_subsingleton_thickeningLift_zpow i G hn x y w
    ⟨p.hom, p.comp_hom, (𝟙 G ^ n).comp_hom_eq_of_comp_left_eq p.hom_comp⟩).2.elim p q

/-- Multiplication by an integer invertible on the base is formally unramified on every
commutative group scheme. -/
theorem formallyUnramified_zpow_id_left_of_isUnit {S : Scheme.{u}} (G : Over S) [CommGrpObj G]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) : FormallyUnramified (𝟙 G ^ n).left := by
  apply FormallyUnramified.of_hom_ext
  intro R R' φ hφ hker g₁ g₂ h₁ h₂
  have := IsFirstOrderThickening.SpecMap_of_ker_sq_eq_bot hφ hker
  exact congrArg ThickeningLift.hom ((subsingleton_thickeningLift_zpow (Spec.map φ) G hn
    (Spec.map φ ≫ g₁) (g₁ ≫ (𝟙 G ^ n).left)).elim ⟨g₁, rfl, rfl⟩ ⟨g₂, h₁.symm, h₂.symm⟩)

end TauCeti.GroupScheme
