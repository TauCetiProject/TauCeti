/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Points of a scheme over `Spec k` as morphisms over `Spec k`

For a scheme `X` with structure morphism `f : X ⟶ Spec k` and a `k`-algebra `R`, the `R`-points of
`X` are the morphisms `Spec R ⟶ X` over `Spec k`
(`TauCeti.SchemePointTopology.Points`). They are the morphisms from `Spec R` to `X` in the category
`Over (Spec k)` (`TauCeti.SchemePointTopology.overHomEquiv`). For an object `X` of `Over (Spec k)`,
the type of these morphisms is `CategoryTheory.Over.AlgPoints X R`. A morphism over `Spec k` acts
on the `R`-points by composition (`TauCeti.SchemePointTopology.map`); monomorphisms act injectively,
and the image of an open immersion consists of the points that land in the open subscheme
(`TauCeti.SchemePointTopology.mem_range_map_iff`).

This file needs no topology on `R`: the chart topology on these points is built in
`TauCeti.Topology.Algebra.PointTopology.Scheme.Basic`, and the points of affine schemes over an
affine base are computed in `TauCeti.AlgebraicGeometry.RationalPoint.Affine`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

/-- The `L`-valued points of a scheme `X` over `K`, for a commutative `K`-algebra `L`: the morphisms
`Spec L ⟶ X` over `K`. -/
abbrev CategoryTheory.Over.AlgPoints {K : Type u} [CommRing K] (X : Over (Spec (.of K)))
    (L : Type u) [CommRing L] [Algebra K L] : Type u :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ X

namespace TauCeti.SchemePointTopology

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The `R`-points of a scheme with structure morphism `f`, including the condition of
being a morphism over `Spec k`. -/
abbrev Points :=
  {x : Spec (.of R) ⟶ X // x ≫ f = Spec.algebraMap k R}

/-- A scheme whose structure morphism is a monomorphism, for instance the base `Spec k` itself,
has at most one `R`-point. -/
instance [Mono f] : Subsingleton (Points (R := R) f) :=
  ⟨fun x y ↦ Subtype.ext ((cancel_mono f).mp (x.property.trans y.property.symm))⟩

/-- A scheme whose structure morphism is an isomorphism, for instance the base `Spec k` itself,
has exactly one `R`-point. -/
noncomputable instance [IsIso f] : Unique (Points (R := R) f) where
  default := ⟨Spec.algebraMap k R ≫ inv f, by simp⟩
  uniq _ := Subsingleton.elim _ _

/-- An `R`-point of a scheme `X` over `Spec k` is a morphism over `Spec k`. -/
instance isOver_val [X.Over (Spec (.of k))] (x : Points (R := R) (X ↘ Spec (.of k))) :
    x.val.IsOver (Spec (.of k)) :=
  ⟨x.property⟩

variable (R) in
/-- The `R`-points of a scheme `X` over `Spec k` are the morphisms from `Spec R` to `X` in the
category of schemes over `Spec k`. -/
noncomputable def overHomEquiv (X : Over (Spec (.of k))) :
    (Over.mk (Spec.algebraMap k R) ⟶ X) ≃ Points (R := R) X.hom where
  toFun g := ⟨g.left, Over.w g⟩
  invFun x := Over.homMk x.val x.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- The underlying morphism of the point of a morphism from `Spec R` over `Spec k`. -/
@[simp]
theorem overHomEquiv_apply_val {X : Over (Spec (.of k))} (g : Over.mk (Spec.algebraMap k R) ⟶ X) :
    (overHomEquiv R X g).val = g.left :=
  (rfl)

/-- The underlying morphism of the morphism over `Spec k` of a point. -/
@[simp]
theorem overHomEquiv_symm_apply_left {X : Over (Spec (.of k))} (x : Points (R := R) X.hom) :
    ((overHomEquiv R X).symm x).left = x.val :=
  (rfl)

section Map

variable {Y Z : Scheme.{u}} {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)}
  {fZ : Z ⟶ Spec (.of k)}

/-- The map on scheme-valued points induced by a morphism over the base. -/
noncomputable def map (g : X ⟶ Y) (hg : g ≫ fY = fX) (x : Points (R := R) fX) :
    Points (R := R) fY :=
  ⟨x.val ≫ g, by rw [Category.assoc, hg, x.property]⟩

/-- The underlying morphism of the image of a point is its composite with `g`. -/
@[simp]
theorem map_val (g : X ⟶ Y) (hg : g ≫ fY = fX) (x : Points (R := R) fX) :
    (map g hg x).val = x.val ≫ g :=
  (rfl)

/-- The identity morphism acts as the identity on points. -/
@[simp]
theorem map_id (x : Points (R := R) fX) : map (𝟙 X) (Category.id_comp fX) x = x := by
  apply Subtype.ext
  simp

/-- Composition of morphisms acts by composition of the maps on points. -/
@[simp]
theorem map_map (g : X ⟶ Y) (h : Y ⟶ Z) (hg : g ≫ fY = fX) (hh : h ≫ fZ = fY)
    (x : Points (R := R) fX) :
    map h hh (map g hg x) = map (g ≫ h) (by rw [Category.assoc, hh, hg]) x := by
  apply Subtype.ext
  simp

/-- A monomorphism of schemes is injective on points. -/
theorem map_injective (g : X ⟶ Y) (hg : g ≫ fY = fX) [Mono g] :
    Function.Injective (map (R := R) g hg) := by
  intro x y h
  exact Subtype.ext ((cancel_mono g).mp (congrArg Subtype.val h))

/-- The image of an open immersion on points consists exactly of the morphisms whose
image lies in the open subscheme. This algebraic statement needs no locality assumption. -/
theorem mem_range_map_iff (g : X ⟶ Y) (hg : g ≫ fY = fX) [IsOpenImmersion g]
    (y : Points (R := R) fY) :
    y ∈ Set.range (map g hg) ↔ Set.range y.val ⊆ Set.range g := by
  constructor
  · rintro ⟨x, rfl⟩ z ⟨p, rfl⟩
    exact ⟨_, Scheme.Hom.comp_apply _ _ p⟩
  · intro hy
    refine ⟨⟨IsOpenImmersion.lift g y.val hy, ?_⟩, ?_⟩
    · rw [← hg, ← Category.assoc, IsOpenImmersion.lift_fac, y.property]
    · exact Subtype.ext (IsOpenImmersion.lift_fac g y.val hy)

/-- Over a local ring, a point belongs to an open subscheme exactly when the image of
the closed point of its source does. -/
theorem mem_range_map_iff_closedPoint [IsLocalRing R]
    (g : X ⟶ Y) (hg : g ≫ fY = fX) [IsOpenImmersion g] (y : Points (R := R) fY) :
    y ∈ Set.range (map g hg) ↔ y.val (IsLocalRing.closedPoint R) ∈ g.opensRange := by
  rw [mem_range_map_iff]
  constructor
  · exact fun h ↦ h (Set.mem_range_self _)
  · intro hy z hz
    obtain ⟨p, rfl⟩ := hz
    exact ((IsLocalRing.specializes_closedPoint p).map y.val.continuous).mem_open
      g.opensRange.isOpen hy

/-- The action of a morphism over `Spec k` on points is composition with it. -/
theorem overHomEquiv_comp {X Y : Over (Spec (.of k))} (g : Over.mk (Spec.algebraMap k R) ⟶ X)
    (h : X ⟶ Y) : overHomEquiv R Y (g ≫ h) = map h.left (Over.w h) (overHomEquiv R X g) :=
  Subtype.ext (by rw [map_val, overHomEquiv_apply_val, overHomEquiv_apply_val, Over.comp_left])

end Map

end TauCeti.SchemePointTopology
