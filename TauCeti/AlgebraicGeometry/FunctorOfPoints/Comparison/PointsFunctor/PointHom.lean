/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic

/-!
# Points of a scheme as morphisms of schemes

Let `X` be an LRS-scheme over `Spec R`. A point of `X` with values in an `R`-algebra `A` has an
underlying morphism of schemes `Spec A ⟶ X`. Conversely, a morphism `g : Spec B ⟶ X` from the
spectrum of a ring `B` makes `B` an `R`-algebra and is then a point of `X` with values in `B`. The
points of `X` whose underlying morphism factors through `g` are the restrictions of this point.

## Main declarations

* `TauCeti.CommAlgCat.pointHom`: the morphism of schemes underlying a point.
* `TauCeti.CommAlgCat.pointHom_map`, `TauCeti.CommAlgCat.pointHom_pointsFunctor_map_app`: the
  morphism underlying the restriction of a point, and underlying its image in another scheme.
* `TauCeti.CommAlgCat.mem_range_pointsFunctor_map_iff`: a point of `X` comes from a point of `Y`
  along `f : Y ⟶ X` iff its scheme map factors through `f`.
* `TauCeti.CommAlgCat.algebraOfHom`, `TauCeti.CommAlgCat.SpecMap_algebraMap_algebraOfHom`: the
  `R`-algebra structure on `B` given by a morphism of schemes `g : Spec B ⟶ X`, and its structure
  morphism.
* `TauCeti.CommAlgCat.pointOfHom`: a morphism of schemes `g : Spec B ⟶ X` as a point of `X`, for the
  `R`-algebra structure on `B` given by `g`.
* `TauCeti.CommAlgCat.exists_map_pointOfHom_eq`: a point of `X` whose scheme map factors through `g`
  is a restriction of the point given by `g`.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable {R : Type u} [CommRing R] {X : Over (Spec (CommRingCat.of R))}

/-- The underlying morphism of schemes `Spec A ⟶ X` of a point of `X` with values in `A`. -/
noncomputable abbrev pointHom {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    Spec (CommRingCat.of A) ⟶ X.left :=
  x.left

/-- Restricting a point along `φ : A ⟶ B` precomposes its scheme map with `Spec φ`. -/
@[simp]
theorem pointHom_map {A B : CommAlgCat.{u} R} (x : ((pointsFunctor R).obj X).obj (op (op A)))
    (φ : A ⟶ B) :
    pointHom (((pointsFunctor R).obj X).map φ.op.op x) =
      Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ pointHom x :=
  (rfl)

/-- A morphism `f : Y ⟶ X` over `Spec R` acts on points by composing their scheme maps with `f`. -/
@[simp]
theorem pointHom_pointsFunctor_map_app {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    {A : CommAlgCat.{u} R} (y : ((pointsFunctor R).obj Y).obj (op (op A))) :
    pointHom (((pointsFunctor R).map f).app _ y) = pointHom y ≫ f.left :=
  (rfl)

/-- A point `x` of `X` with values in `A` comes from a point of `Y` along `f : Y ⟶ X` iff its scheme
map `Spec A ⟶ X` factors through `f`; the factorization is then a map over `Spec R`. -/
theorem mem_range_pointsFunctor_map_iff {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    {A : CommAlgCat.{u} R} (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    x ∈ (Subfunctor.range ((pointsFunctor R).map f)).obj _ ↔
      ∃ g : Spec (CommRingCat.of A) ⟶ Y.left, g ≫ f.left = pointHom x := by
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨pointHom y, (pointHom_pointsFunctor_map_app f y).symm⟩
  · have h : g ≫ Y.hom = ((algSpec (CommRingCat.of R)).obj (op A)).hom := by
      rw [← Over.w f, reassoc_of% hg]
      exact Over.w x
    let y : ((pointsFunctor R).obj Y).obj (op (op A)) := Over.homMk g h
    have hy : pointHom y = g := Over.homMk_left (U := (algSpec (CommRingCat.of R)).obj (op A)) g h
    exact ⟨y, Over.OverMorphism.ext <| (pointHom_pointsFunctor_map_app f y).trans <| by
      rw [hy, hg]⟩

/-! ### Points given by morphisms of schemes -/

/-- The `R`-algebra structure on a ring `B` given by a morphism `g : Spec B ⟶ X`, through
`Spec B ⟶ X ⟶ Spec R`. -/
noncomputable abbrev algebraOfHom {B : CommRingCat.{u}} (g : Spec B ⟶ X.left) : Algebra R B :=
  (Spec.preimage (g ≫ X.hom)).hom.toAlgebra

/-- The structure morphism `Spec B ⟶ Spec R` of the `R`-algebra `B` given by `g : Spec B ⟶ X` is the
composite `Spec B ⟶ X ⟶ Spec R`. -/
theorem SpecMap_algebraMap_algebraOfHom {B : CommRingCat.{u}} (g : Spec B ⟶ X.left) :
    letI := algebraOfHom g
    Spec.map (CommRingCat.ofHom (algebraMap R B)) = g ≫ X.hom :=
  -- By definition of `algebraOfHom`, the structure map of `B` is the preimage of `g ≫ X.hom`.
  Spec.map_preimage _

/-- The source ring `B` of a morphism `g : Spec B ⟶ X`, as an `R`-algebra. -/
noncomputable abbrev algOfHom {B : CommRingCat.{u}} (g : Spec B ⟶ X.left) : CommAlgCat.{u} R :=
  letI := algebraOfHom g
  CommAlgCat.of R B

/-- A morphism of schemes `g : Spec B ⟶ X` as a point of `X`, where `B` is an `R`-algebra through
`Spec B ⟶ X ⟶ Spec R`. -/
noncomputable def pointOfHom {B : CommRingCat.{u}} (g : Spec B ⟶ X.left) :
    ((pointsFunctor R).obj X).obj (op (op (algOfHom g))) :=
  Over.homMk g (SpecMap_algebraMap_algebraOfHom g).symm

@[simp]
theorem pointHom_pointOfHom {B : CommRingCat.{u}} (g : Spec B ⟶ X.left) :
    pointHom (pointOfHom g) = g :=
  (rfl)

/-- A point `Spec A ⟶ Spec B ⟶ X` given by a ring map `ψ : B ⟶ A` is the restriction along `ψ` of
the point `g : Spec B ⟶ X`, and `ψ` is a map of `R`-algebras. -/
theorem exists_map_pointOfHom_eq {B : CommRingCat.{u}} (g : Spec B ⟶ X.left)
    {A : CommAlgCat.{u} R} (y : ((pointsFunctor R).obj X).obj (op (op A))) (ψ : B ⟶ .of A)
    (hψ : Spec.map ψ ≫ g = pointHom y) :
    ∃ φ : algOfHom g ⟶ A, (∀ b : B, φ.hom b = ψ.hom b) ∧
      ((pointsFunctor R).obj X).map φ.op.op (pointOfHom g) = y := by
  let _ := algebraOfHom g
  have hR : CommRingCat.ofHom (algebraMap R B) ≫ ψ =
      CommRingCat.ofHom (algebraMap R A) := Spec.map_injective <| by
    rw [Spec.map_comp, SpecMap_algebraMap_algebraOfHom, reassoc_of% hψ]
    exact (Over.w y).trans (algSpec_obj_hom _)
  let φ : algOfHom g ⟶ A := ofHom { ψ.hom with commutes' := fun r ↦ congr($(hR).hom r) }
  have hφ (b : B) : φ.hom b = ψ.hom b := by simp [φ]
  have hφψ : CommRingCat.ofHom φ.hom.toRingHom = ψ := CommRingCat.hom_ext (RingHom.ext hφ)
  exact ⟨φ, hφ, Over.OverMorphism.ext <| (pointHom_map _ φ).trans <| by
    rw [hφψ, pointHom_pointOfHom, hψ]⟩

end TauCeti.CommAlgCat
