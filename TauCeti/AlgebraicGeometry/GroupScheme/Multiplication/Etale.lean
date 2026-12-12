/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
public import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.Basic
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Sheaf

/-!
# Étale multiplication on smooth commutative group schemes

When an integer is invertible on the base, multiplication by that integer on a smooth
commutative group scheme is étale. Across a first-order thickening, the correction to any
local lift is the unique integer root of the discrepancy in the reduction kernel.

## References

* [Stacks Project, Lemma 39.9.9](https://stacks.math.columbia.edu/tag/0BFH), the field case.
* [Stacks Project, Tag 02HM](https://stacks.math.columbia.edu/tag/02HM), the infinitesimal criterion.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite TopologicalSpace
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

universe u

local notation "j[" i ", " h "]" => (Over.homMk i : Over.mk (i ≫ h) ⟶ Over.mk h)

-- The restriction on the underlying monoids is Mathlib's monoid-valued Yoneda map.
local notation "ρ[" i ", " h ", " G "]" =>
  MonCat.Hom.hom (CategoryTheory.Functor.map (yonedaMonObj G) (Quiver.Hom.op j[i, h]))

private theorem over_of_mulBy_square {T T' S : Scheme.{u}} {i : T ⟶ T'}
    {G : Over S} [GrpObj G] {n : ℤ} {x : T ⟶ G.left} {y : T' ⟶ G.left}
    (w : x ≫ (𝟙 G ^ n).left = i ≫ y) : x ≫ G.hom = i ≫ y ≫ G.hom := by
  calc
    x ≫ G.hom = (x ≫ (𝟙 G ^ n).left) ≫ G.hom := by rw [Category.assoc, Over.w]
    _ = i ≫ y ≫ G.hom := by rw [w, Category.assoc]

private theorem over_of_mulBy_lift {T' S : Scheme.{u}}
    {G : Over S} [GrpObj G] {n : ℤ} {l y : T' ⟶ G.left}
    (w : l ≫ (𝟙 G ^ n).left = y) : l ≫ G.hom = y ≫ G.hom := by
  rw [← w, Category.assoc, Over.w]

private theorem existsUnique_root_over {T T' S : Scheme.{u}} (i : T ⟶ T')
    [IsFirstOrderThickening i] (h : T' ⟶ S) (G : Over S) [CommGrpObj G]
    {n : ℤ} (hn : IsUnit (n : Γ(T', ⊤)))
    {x : Over.mk (i ≫ h) ⟶ G} {b y : Over.mk h ⟶ G}
    (hb : ρ[i, h, G] b = x) (hy : ρ[i, h, G] y = x ^ n) :
    ∃! z : Over.mk h ⟶ G, ρ[i, h, G] z = x ∧ z ^ n = y := by
  let r : (Over.mk h ⟶ G) →* (Over.mk (i ≫ h) ⟶ G) := ρ[i, h, G]
  have hr : Function.Bijective (fun k : r.ker ↦ k ^ n) := by
    have hker : r.ker = infinitesimalPoints G i h := (infinitesimalPoints_eq_ker G i h).symm
    rw [hker]
    exact bijective_zpow_infinitesimalPoints i h G hn
  exact MonoidHom.existsUnique_zpow_eq_of_bijective_ker r hr hb hy

private theorem existsUnique_root_over_of_thickeningLift {T T' S : Scheme.{u}} (i : T ⟶ T')
    [IsFirstOrderThickening i] (G : Over S) [CommGrpObj G]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) (x : T ⟶ G.left) (y : T' ⟶ G.left)
    (w : x ≫ (𝟙 G ^ n).left = i ≫ y)
    (b : ThickeningLift i x G.hom (y ≫ G.hom)) :
    ∃! l : Over.mk (y ≫ G.hom) ⟶ G,
      ρ[i, y ≫ G.hom, G] l = Over.homMk x (over_of_mulBy_square w) ∧
        l ^ n = Over.homMk y := by
  let z : Over.mk (i ≫ y ≫ G.hom) ⟶ G := Over.homMk x (over_of_mulBy_square w)
  let y' : Over.mk (y ≫ G.hom) ⟶ G := Over.homMk y
  let e := ThickeningLift.equivOverHom i (y ≫ G.hom) z
  have hb : ρ[i, y ≫ G.hom, G] (e b).val = z :=
    (yonedaMonObj_map_homMk_apply G i (y ≫ G.hom) (e b).val).trans (e b).property
  have hy : ρ[i, y ≫ G.hom, G] y' = z ^ n := by
    have hcomp : j[i, y ≫ G.hom] ≫ y' = z ^ n := by
      apply Over.OverMorphism.ext
      simpa only [Over.comp_left, Over.homMk_left, y'] using
        w.symm.trans (Over.zpow_left z n).symm
    exact (yonedaMonObj_map_homMk_apply G i (y ≫ G.hom) y').trans hcomp
  have hn' : IsUnit (n : Γ(T', ⊤)) := by
    simpa only [map_intCast] using hn.map (y ≫ G.hom).appTop.hom
  exact existsUnique_root_over i (y ≫ G.hom) G hn' hb hy

private def rootLiftEquiv {T T' S : Scheme.{u}} (i : T ⟶ T') (G : Over S) [GrpObj G]
    {n : ℤ} (x : T ⟶ G.left) (y : T' ⟶ G.left) (w : x ≫ (𝟙 G ^ n).left = i ≫ y) :
    {l : Over.mk (y ≫ G.hom) ⟶ G //
      ρ[i, y ≫ G.hom, G] l = Over.homMk x (over_of_mulBy_square w) ∧
        l ^ n = Over.homMk y} ≃
    {l : T' ⟶ G.left // i ≫ l = x ∧ l ≫ (𝟙 G ^ n).left = y} where
  toFun l :=
    ⟨l.val.left, by
      have hl := (yonedaMonObj_map_homMk_apply G i (y ≫ G.hom) l.val).symm.trans l.property.1
      simpa only [Over.comp_left, Over.homMk_left] using congrArg Over.Hom.left hl, by
      rw [← Over.zpow_left]
      exact congrArg Over.Hom.left l.property.2⟩
  invFun l :=
    let e := ThickeningLift.equivOverHom i (y ≫ G.hom) (Over.homMk x (over_of_mulBy_square w))
    let b := e ⟨l.val, by simpa only [Over.homMk_left] using l.property.1,
      over_of_mulBy_lift l.property.2⟩
    ⟨b.val, (yonedaMonObj_map_homMk_apply G i (y ≫ G.hom) b.val).trans b.property, by
      apply Over.OverMorphism.ext
      rw [Over.zpow_left, ThickeningLift.equivOverHom_apply_val_left]
      exact l.property.2⟩
  left_inv l := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    dsimp only
    rw [ThickeningLift.equivOverHom_apply_val_left]
  right_inv l := by
    apply Subtype.ext
    dsimp only
    rw [ThickeningLift.equivOverHom_apply_val_left]

private theorem existsUnique_thickeningLift_zpow {T T' S : Scheme.{u}} (i : T ⟶ T')
    [IsFirstOrderThickening i] (G : Over S) [CommGrpObj G]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) (x : T ⟶ G.left) (y : T' ⟶ G.left)
    (w : x ≫ (𝟙 G ^ n).left = i ≫ y) (b : ThickeningLift i x G.hom (y ≫ G.hom)) :
    Nonempty (ThickeningLift i x (𝟙 G ^ n).left y) ∧
      Subsingleton (ThickeningLift i x (𝟙 G ^ n).left y) := by
  obtain ⟨l, hl, hu⟩ := (rootLiftEquiv i G x y w).existsUnique_subtype_congr.mp
    (existsUnique_root_over_of_thickeningLift i G hn x y w b)
  exact ⟨⟨⟨l, hl.1, hl.2⟩⟩, ⟨fun p q ↦ ThickeningLift.ext
    ((hu p.hom ⟨p.comp_hom, p.hom_comp⟩).trans (hu q.hom ⟨q.comp_hom, q.hom_comp⟩).symm)⟩⟩

private theorem subsingleton_thickeningLift_zpow {T T' S : Scheme.{u}} (i : T ⟶ T')
    [IsFirstOrderThickening i] (G : Over S) [CommGrpObj G]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) (x : T ⟶ G.left) (y : T' ⟶ G.left) :
    Subsingleton (ThickeningLift i x (𝟙 G ^ n).left y) := by
  refine ⟨fun p q ↦ ?_⟩
  have w : x ≫ (𝟙 G ^ n).left = i ≫ y := by
    rw [← p.comp_hom, Category.assoc, p.hom_comp]
  exact (existsUnique_thickeningLift_zpow i G hn x y w
    ⟨p.hom, p.comp_hom, over_of_mulBy_lift p.hom_comp⟩).2.elim p q

/-- Multiplication by an integer invertible on the base of a smooth commutative group
scheme is formally étale. -/
theorem formallyEtale_zpow_left_of_isUnit {S : Scheme.{u}} (G : Over S) [CommGrpObj G]
    [Smooth G.hom] {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    FormallyEtale (𝟙 G ^ n).left := by
  constructor
  intro T T' _ i _ x y w
  let f := (𝟙 G ^ n).left
  have hbase : x ≫ G.hom = i ≫ y ≫ G.hom := over_of_mulBy_square w
  have hw (U : T'.Opens) :
      ((i ⁻¹ᵁ U).ι ≫ x) ≫ f = i ∣_ U ≫ U.ι ≫ y := by
    rw [Category.assoc, w, morphismRestrict_ι_assoc]
  have hlocal (t : T') : ∃ U : T'.Opens, t ∈ U ∧ Nonempty ((liftPresheaf i x f y).obj (op U)) := by
    obtain ⟨U, ht, hb⟩ := exists_thickeningLift_restrict (i := i) (a := x) (f := G.hom)
      (y ≫ G.hom) hbase t
    rw [← Category.assoc] at hb
    obtain ⟨b⟩ := hb
    exact ⟨U, ht, (existsUnique_thickeningLift_zpow (i ∣_ U) G hn _ _ (hw U) b).1⟩
  obtain ⟨⟨l⟩, hs⟩ := ThickeningLift.nonempty_and_subsingleton_of_locally_nonempty hlocal
    (fun U ↦ subsingleton_thickeningLift_zpow (i ∣_ U) G hn _ _)
  exact ⟨l.hom, ⟨l.comp_hom, l.hom_comp⟩,
    fun q hq ↦ congrArg ThickeningLift.hom (hs.elim ⟨q, hq.1, hq.2⟩ l)⟩

/-- Multiplication by an integer invertible on the base of a smooth commutative group
scheme is étale. -/
theorem etale_zpow_left_of_isUnit {S : Scheme.{u}} (G : Over S) [CommGrpObj G]
    [Smooth G.hom] {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    Etale (𝟙 G ^ n).left := by
  have := formallyEtale_zpow_left_of_isUnit G hn
  have : LocallyOfFinitePresentation ((𝟙 G ^ n).left ≫ G.hom) := by
    rw [Over.w]
    infer_instance
  have := locallyOfFinitePresentation_of_comp (𝟙 G ^ n).left G.hom
  exact etale_of_formallyEtale _

/-- Multiplication by an integer nonzero in the ground field of a smooth commutative group
scheme is étale. -/
theorem etale_zpow_of_intCast_ne_zero {K : Type u} [Field K]
    (G : CommGrp (Over (Spec (.of K)))) [Smooth G.X.hom] {n : ℤ} (hn : (n : K) ≠ 0) :
    Etale (𝟙 G.X ^ n).left :=
  etale_zpow_left_of_isUnit G.X (by
    simpa only [map_intCast] using
      (isUnit_iff_ne_zero.mpr hn).map (Scheme.ΓSpecIso (.of K)).inv.hom)

end TauCeti.GroupScheme
