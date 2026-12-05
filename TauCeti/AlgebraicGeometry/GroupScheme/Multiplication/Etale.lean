/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Sheaf
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Étale multiplication on smooth commutative group schemes

When an integer is invertible on the base, multiplication by that integer on a smooth
commutative group scheme is étale. Across a first-order thickening, the correction to any
local lift is the unique integer root of the discrepancy in the reduction kernel.
For a proper group scheme the multiplication and its torsion kernel are finite, and
multiplication is surjective if the geometric fibres are connected.
If the integer vanishes on the base and multiplication is formally unramified, then the
structure morphism is formally unramified.

## References

* [Stacks Project, Lemma 39.9.9](https://stacks.math.columbia.edu/tag/0BFH), the field case.
* [Stacks Project, Tag 02HM](https://stacks.math.columbia.edu/tag/02HM), the infinitesimal criterion.
* [Stacks Project, Tag 02LS](https://stacks.math.columbia.edu/tag/02LS), finiteness for proper
  locally quasi-finite morphisms.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite TopologicalSpace
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

universe u

local notation "ρ[" i ", " h ", " G "]" =>
  GrpCat.Hom.hom (CategoryTheory.Functor.map (yonedaGrpObj G)
    (Quiver.Hom.op (Over.homMk i : Over.mk (i ≫ h) ⟶ Over.mk h)))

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
  have hr : Function.Bijective (fun k : r.ker ↦ k ^ n) :=
    bijective_zpow_yonedaGrpObj_map_ker i h G hn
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
  have hb : ρ[i, y ≫ G.hom, G] (e b).val = z := by
    rw [yonedaGrpObj_map_apply]
    exact (e b).property
  have hy : ρ[i, y ≫ G.hom, G] y' = z ^ n := by
    rw [yonedaGrpObj_map_apply]
    apply Over.OverMorphism.ext
    simpa only [Over.comp_left, Over.homMk_left, y'] using
      w.symm.trans (Over.zpow_left z n).symm
  have hn' : IsUnit (n : Γ(T', ⊤)) := by
    simpa only [map_intCast] using hn.map (y ≫ G.hom).appTop.hom
  exact existsUnique_root_over i (y ≫ G.hom) G hn' hb hy

private theorem nonempty_thickeningLift_zpow {T T' S : Scheme.{u}} (i : T ⟶ T')
    [IsFirstOrderThickening i] (G : Over S) [CommGrpObj G]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) (x : T ⟶ G.left) (y : T' ⟶ G.left)
    (w : x ≫ (𝟙 G ^ n).left = i ≫ y)
    (hbase : Nonempty (ThickeningLift i x G.hom (y ≫ G.hom))) :
    Nonempty (ThickeningLift i x (𝟙 G ^ n).left y) := by
  obtain ⟨b⟩ := hbase
  obtain ⟨l, ⟨hl₁, hl₂⟩, -⟩ := existsUnique_root_over_of_thickeningLift i G hn x y w b
  have hl₁' : i ≫ l.left = x := by
    rw [yonedaGrpObj_map_apply] at hl₁
    simpa only [Over.comp_left, Over.homMk_left] using congrArg Over.Hom.left hl₁
  have hl₂' : l.left ≫ (𝟙 G ^ n).left = y := by
    rw [← Over.zpow_left]
    exact congrArg Over.Hom.left hl₂
  exact ⟨⟨l.left, hl₁', hl₂'⟩⟩

private theorem subsingleton_thickeningLift_zpow {T T' S : Scheme.{u}} (i : T ⟶ T')
    [IsFirstOrderThickening i] (G : Over S) [CommGrpObj G]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) (x : T ⟶ G.left) (y : T' ⟶ G.left) :
    Subsingleton (ThickeningLift i x (𝟙 G ^ n).left y) := by
  refine ⟨fun p q ↦ ?_⟩
  have w : x ≫ (𝟙 G ^ n).left = i ≫ y := by
    rw [← p.comp_hom, Category.assoc, p.hom_comp]
  let z : Over.mk (i ≫ y ≫ G.hom) ⟶ G := Over.homMk x (over_of_mulBy_square w)
  let e := ThickeningLift.equivOverHom i (y ≫ G.hom) z
  have hp (r : ThickeningLift i x (𝟙 G ^ n).left y) : r.hom ≫ G.hom = y ≫ G.hom :=
    over_of_mulBy_lift r.hom_comp
  obtain ⟨l, -, huniq⟩ :=
    existsUnique_root_over_of_thickeningLift i G hn x y w ⟨p.hom, p.comp_hom, hp p⟩
  have hq (r : ThickeningLift i x (𝟙 G ^ n).left y) :
      (e ⟨r.hom, r.comp_hom, hp r⟩).val = l := by
    refine huniq _ ⟨?_, ?_⟩
    · rw [yonedaGrpObj_map_apply]
      exact (e ⟨r.hom, r.comp_hom, hp r⟩).property
    · apply Over.OverMorphism.ext
      rw [Over.zpow_left, ThickeningLift.equivOverHom_apply_val_left]
      exact r.hom_comp
  apply ThickeningLift.ext
  simpa only [e, ThickeningLift.equivOverHom_apply_val_left] using
    congrArg Over.Hom.left ((hq p).trans (hq q).symm)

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
    refine ⟨U, ht, nonempty_thickeningLift_zpow (i ∣_ U) G hn _ _ (hw U) ?_⟩
    rwa [Category.assoc]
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

/-- The scheme-theoretic torsion of a smooth commutative group scheme is étale over the
base when its index is invertible. -/
theorem etale_torsion_hom_of_isUnit {S : Scheme.{u}} (G : CommGrp (Over S)) [Smooth G.X.hom]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) : Etale (torsion G n).X.hom := by
  rw [torsion_eq_kernel]
  apply Grp.etale_kernel_hom ((CommGrp.forget₂Grp (Over S)).map (n : End G).asHom)
  rw [CommGrp.forget₂Grp_map_hom, CommGrp.intCast_hom_hom_hom]
  exact etale_zpow_left_of_isUnit G.X hn

/-- Multiplication by an invertible integer on a proper smooth commutative group scheme
is finite. -/
theorem isFinite_zpow_left_of_isUnit {S : Scheme.{u}} (G : Over S) [CommGrpObj G]
    [Smooth G.hom] [IsProper G.hom] {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    IsFinite (𝟙 G ^ n).left := by
  let f := (𝟙 G ^ n).left
  have : IsProper f := inferInstance
  have : Etale f := etale_zpow_left_of_isUnit G hn
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- The torsion kernel of a proper smooth commutative group scheme is finite over the base
when its index is invertible. -/
theorem isFinite_torsion_hom_of_isUnit {S : Scheme.{u}} (G : CommGrp (Over S))
    [Smooth G.X.hom] [IsProper G.X.hom] {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    IsFinite (torsion G n).X.hom := by
  rw [torsion_eq_kernel]
  let f := (CommGrp.forget₂Grp (Over S)).map (n : End G).asHom
  have : IsFinite f.hom.hom.left := by
    dsimp only [f]
    rw [CommGrp.forget₂Grp_map_hom, CommGrp.intCast_hom_hom_hom]
    exact isFinite_zpow_left_of_isUnit G.X hn
  exact isFinite_kernel_hom (f := f)

/-- Multiplication by an invertible integer on a proper smooth commutative group scheme
with geometrically connected fibres is surjective. -/
theorem surjective_zpow_left_of_isUnit {S : Scheme.{u}} (G : Over S) [CommGrpObj G]
    [Smooth G.hom] [IsProper G.hom] [GeometricallyConnected G.hom]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) : Surjective (𝟙 G ^ n).left := by
  let f := (𝟙 G ^ n).left
  let p := G.hom
  have : Etale f := etale_zpow_left_of_isUnit G hn
  have : IsProper f := inferInstance
  have hC : IsClopen (Set.range f) := by
    rw [← Set.image_univ]
    exact ⟨f.isClosedMap _ isClosed_univ, f.isOpenMap _ isOpen_univ⟩
  have he : η[G] ≫ 𝟙 G ^ n = η[G] := by
    rw [GrpObj.comp_zpow, Category.comp_id, MonObj.one_eq_one, one_zpow]
  have hη : η[G].left ≫ p = 𝟙 S := η[G].w
  have H : η[G].left ≫ f = η[G].left := congrArg Over.Hom.left he
  refine f.surjective_of_isClopen_range p (fun _ ↦ inferInstance) hC fun s ↦ ?_
  obtain ⟨t, ht⟩ : η[G].left s ∈ Set.range (p.fiberι s) := by
    rw [p.range_fiberι, Set.mem_preimage, Set.mem_singleton_iff, ← Scheme.Hom.comp_apply, hη]
    -- The identity scheme morphism acts by the identity on the underlying space.
    rfl
  exact ⟨t, η[G].left s, by rw [ht, ← Scheme.Hom.comp_apply, H]⟩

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
  let ρ : (Over.mk h ⟶ G) →* (Over.mk (i ≫ h) ⟶ G) := ρ[i, h, G]
  have H : ρ x' = ρ y' := by
    let j : Over.mk (i ≫ h) ⟶ Over.mk h := Over.homMk i
    calc
      ρ x' = j ≫ x' := yonedaGrpObj_map_apply j x'
      _ = j ≫ y' := Over.OverMorphism.ext hred
      _ = ρ y' := (yonedaGrpObj_map_apply j y').symm
  let d : ρ.ker :=
    ⟨x' / y', MonoidHom.mem_ker.mpr (by rw [map_div, H, div_self'])⟩
  have hn' : (n : Γ(Spec R, ⊤)) = 0 := by
    simpa only [map_intCast, map_zero] using congrArg h.appTop.hom hn
  have hd : (x' / y') ^ n = 1 :=
    congrArg Subtype.val (zpow_yonedaGrpObj_map_ker_eq_one i h G hn' d)
  have he : x' ^ n = y' ^ n := by rwa [div_zpow, div_eq_one] at hd
  refine FormallyUnramified.hom_ext i (IsFirstOrderThickening.isNilpotent_ker i)
    (𝟙 G ^ n).left hred ?_
  calc
    x ≫ (𝟙 G ^ n).left = (x' ^ n).left := (Over.zpow_left x' n).symm
    _ = (y' ^ n).left := congrArg Over.Hom.left he
    _ = y ≫ (𝟙 G ^ n).left := Over.zpow_left y' n

end TauCeti.GroupScheme
