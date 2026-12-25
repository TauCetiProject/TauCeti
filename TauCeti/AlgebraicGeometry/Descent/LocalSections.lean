/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Epi
public import TauCeti.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Descending morphisms along local sections

A morphism admitting Zariski local sections is an epimorphism. A morphism out of
a reduced scheme descends along it if it identifies all field-valued points in
the same fibre.

## Main results

* `Scheme.Hom.comp_eq_of_field_points`: field-point agreement implies agreement after
  composition with maps from a reduced scheme.
* `Scheme.Hom.existsUnique_comp_eq_of_openCover_sections_of_field_points`: descent by
  field-valued fibre equality for a reduced source.
* `CategoryTheory.Over.Hom.existsUnique_comp_eq_of_openCover_sections_of_field_points`:
  the same factorization for morphisms of schemes over a fixed base.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u v

variable {X Y Z : Scheme.{u}}

/-- If `g` identifies field-valued points in the same fibre of `p`, then it identifies
two maps from any reduced scheme with the same composite with `p`. -/
theorem comp_eq_of_field_points (p : X ⟶ Y) (g : X ⟶ Z)
    (h : ∀ (K : Type u) [Field K] (a b : Spec (.of K) ⟶ X),
      a ≫ p = b ≫ p → a ≫ g = b ≫ g)
    {T : Scheme.{u}} [IsReduced T] (a b : T ⟶ X) (hab : a ≫ p = b ≫ p) : a ≫ g = b ≫ g := by
  apply ext_of_forall_fromSpecResidueField_eq
  intro x
  simpa only [Category.assoc] using h (T.residueField x)
    (T.fromSpecResidueField x ≫ a) (T.fromSpecResidueField x ≫ b)
    (by simp only [Category.assoc, hab])

/-- A map from a reduced scheme factors uniquely through a morphism admitting Zariski local
sections if it identifies all field-valued points in the same fibre. -/
theorem existsUnique_comp_eq_of_openCover_sections_of_field_points [IsReduced X]
    (p : X ⟶ Y) (g : X ⟶ Z)
    (𝒰 : Y.OpenCover.{v}) (s : ∀ i, 𝒰.X i ⟶ X) (hs : ∀ i, s i ≫ p = 𝒰.f i)
    (h : ∀ (K : Type u) [Field K] (a b : Spec (.of K) ⟶ X),
      a ≫ p = b ≫ p → a ≫ g = b ≫ g) :
    ∃! d : Y ⟶ Z, p ≫ d = g := by
  apply existsUnique_comp_eq_of_openCover_sections p g 𝒰 s hs
  intro i
  have : IsReduced (pullback p (𝒰.f i)) := isReduced_of_isOpenImmersion (pullback.fst p (𝒰.f i))
  simpa only [Category.assoc] using comp_eq_of_field_points p g h
    (pullback.fst p (𝒰.f i)) (pullback.snd p (𝒰.f i) ≫ s i)
    (by simp only [Category.assoc, hs, pullback.condition])

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.Over.Hom

open AlgebraicGeometry

universe u v

/-- A morphism of schemes over `S` from a reduced source factors uniquely over `S`
through a map with Zariski local sections if it is constant on the field-valued fibres. -/
theorem existsUnique_comp_eq_of_openCover_sections_of_field_points
    {S : Scheme.{u}} {X Y Z : Over S} [IsReduced X.left] (p : X ⟶ Y) (b : X ⟶ Z)
    (𝒰 : Y.left.OpenCover.{v}) (s : ∀ i, 𝒰.X i ⟶ X.left)
    (hs : ∀ i, s i ≫ p.left = 𝒰.f i)
    (hb : ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ S)
      (x y : Over.mk g ⟶ X), x ≫ p = y ≫ p → x ≫ b = y ≫ b) :
    ∃! c : Y ⟶ Z, p ≫ c = b := by
  have h' (K : Type u) [Field K] (x y : Spec (.of K) ⟶ X.left)
      (hxy : x ≫ p.left = y ≫ p.left) : x ≫ b.left = y ≫ b.left := by
    let g := x ≫ X.hom
    have hy : y ≫ X.hom = g := by
      rw [← Over.w p, ← Category.assoc, ← hxy, Category.assoc, Over.w p]
    let x' : Over.mk g ⟶ X := Over.homMk x
    let y' : Over.mk g ⟶ X := Over.homMk y hy
    exact congrArg Over.Hom.left (hb K g x' y' (Over.OverMorphism.ext hxy))
  obtain ⟨c, hc, hu⟩ := p.left.existsUnique_comp_eq_of_openCover_sections_of_field_points
    b.left 𝒰 s hs h'
  have : Epi p.left := p.left.epi_of_openCover_sections 𝒰 s hs
  have hcov : c ≫ Z.hom = Y.hom := (cancel_epi p.left).mp (by
    rw [← Category.assoc, hc, Over.w b, Over.w p])
  exact ⟨Over.homMk c hcov, Over.OverMorphism.ext hc,
    fun c' hc' ↦ Over.OverMorphism.ext (hu c'.left (congrArg Over.Hom.left hc'))⟩

end CategoryTheory.Over.Hom
