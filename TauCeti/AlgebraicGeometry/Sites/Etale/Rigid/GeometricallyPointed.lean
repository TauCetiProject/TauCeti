/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint

/-!
# Schemes with a family of geometric points

The geometric points of a scheme form a proper class, while the rigid étale covers of a scheme
have one connected piece for each geometric point. A small family of geometric points therefore
has to be part of the data. This file defines the category
`TauCeti.AlgebraicGeometry.GeometricallyPointedScheme` of schemes with a small family of geometric
points. A morphism is a morphism of schemes `f : X ⟶ Y`, a map `i ↦ j` of indices, and for each
`i` a morphism from the spectrum of the field of `xᵢ` to that of `yⱼ` carrying `xᵢ ≫ f` to `yⱼ`.
Two morphisms over the same `f` may use different indices or different embeddings of fields.

There are two standard families.

* `TauCeti.AlgebraicGeometry.GeometricallyPointedScheme.valued K`: all points with values in the
  members of a fixed family `K` of separably closed fields. It is a functor of the scheme on the
  nose, and it meets every point of `S` exactly when every residue field of `S` embeds into some
  member of `K`
  (`TauCeti.AlgebraicGeometry.GeometricallyPointedScheme.pointsSurjective_valued_iff`).
* `TauCeti.AlgebraicGeometry.GeometricallyPointedScheme.residue S`: one geometric point for each
  point of `S`, through a separable closure of the residue field. Every family of geometric points
  of a scheme over `S` maps to it
  (`TauCeti.AlgebraicGeometry.GeometricallyPointedScheme.exists_hom_residue_base_eq`), in general
  not canonically.

## References

* D. C. Isaksen, *Étale realization on the 𝔸¹-homotopy theory of schemes*, Adv. Math. 184
  (2004), §5.
* E. M. Friedlander, *Étale homotopy of simplicial schemes*, Annals of Mathematics Studies 104
  (1982), Chapter 4.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme (GeometricPoint)

universe u

namespace TauCeti.AlgebraicGeometry

/-- A scheme with a small family of geometric points. The family may be infinite and may repeat a
point. -/
structure GeometricallyPointedScheme where
  /-- The underlying scheme. -/
  scheme : Scheme.{u}
  /-- The index type of the family of geometric points. -/
  ι : Type u
  /-- The geometric points. -/
  point : ι → GeometricPoint scheme

namespace GeometricallyPointedScheme

/-- A morphism of schemes with families of geometric points: a morphism of schemes, a map of
indices, and compatible morphisms between the spectra of the fields of the geometric points. -/
structure Hom (X Y : GeometricallyPointedScheme.{u}) where
  /-- The underlying morphism of schemes. -/
  base : X.scheme ⟶ Y.scheme
  /-- The map on indices of geometric points. -/
  index : X.ι → Y.ι
  /-- The comparison of the fields of the geometric points, on spectra. -/
  field (i : X.ι) : Spec (.of (X.point i).Ω) ⟶ Spec (.of (Y.point (index i)).Ω)
  w (i : X.ι) : field i ≫ (Y.point (index i)).hom = (X.point i).hom ≫ base

attribute [reassoc (attr := simp)] Hom.w

noncomputable instance : Category GeometricallyPointedScheme.{u} where
  Hom := Hom
  id X := { base := 𝟙 _, index := id, field _ := 𝟙 _, w _ := by simp }
  comp F G :=
    { base := F.base ≫ G.base
      index := G.index ∘ F.index
      field i := F.field i ≫ G.field (F.index i)
      w i := by simp }

variable {X Y Z : GeometricallyPointedScheme.{u}}

@[simp]
theorem id_base (X : GeometricallyPointedScheme.{u}) : Hom.base (𝟙 X) = 𝟙 X.scheme :=
  (rfl)

@[simp]
theorem id_index (X : GeometricallyPointedScheme.{u}) (i : X.ι) : Hom.index (𝟙 X) i = i :=
  (rfl)

@[simp, reassoc]
theorem comp_base (F : X ⟶ Y) (G : Y ⟶ Z) : (F ≫ G).base = F.base ≫ G.base :=
  (rfl)

@[simp]
theorem comp_index (F : X ⟶ Y) (G : Y ⟶ Z) (i : X.ι) :
    (F ≫ G).index i = G.index (F.index i) :=
  (rfl)

@[simp]
theorem id_field (X : GeometricallyPointedScheme.{u}) (i : X.ι) : Hom.field (𝟙 X) i = 𝟙 _ :=
  (rfl)

@[simp, reassoc]
theorem comp_field (F : X ⟶ Y) (G : Y ⟶ Z) (i : X.ι) :
    (F ≫ G).field i = F.field i ≫ G.field (F.index i) :=
  (rfl)

/-- Two morphisms agree when their morphisms of schemes, their indices and, after identifying the
fields at equal indices, their comparisons of fields agree. -/
theorem hom_ext {F G : X ⟶ Y} (hb : F.base = G.base) (hi : ∀ i, F.index i = G.index i)
    (hf : ∀ i, F.field i ≫ eqToHom (congrArg (fun j ↦ Spec (.of (Y.point j).Ω)) (hi i)) =
      G.field i) : F = G := by
  obtain ⟨b, k, φ, hφ⟩ := F
  obtain ⟨b', k', φ', hφ'⟩ := G
  obtain rfl : b = b' := hb
  obtain rfl : k = k' := funext hi
  obtain rfl : φ = φ' := funext fun i ↦ (Category.comp_id _).symm.trans (hf i)
  rfl

/-- The family of geometric points meets every point of the scheme. -/
def PointsSurjective (X : GeometricallyPointedScheme.{u}) : Prop :=
  ∀ x : X.scheme, ∃ i, (X.point i).hom default = x

/-- A family of geometric points meets every point of the scheme exactly when each point is the
image of some member of the family. -/
theorem pointsSurjective_iff {X : GeometricallyPointedScheme.{u}} :
    X.PointsSurjective ↔ ∀ x : X.scheme, ∃ i, (X.point i).hom default = x :=
  Iff.rfl

/-! ### One geometric point for each point -/

/-- The family with one geometric point for each point of a scheme, through a separable closure of
the residue field. -/
@[expose, simps]
noncomputable def residue (S : Scheme.{u}) : GeometricallyPointedScheme.{u} where
  scheme := S
  ι := S
  point := GeometricPoint.ofPoint

theorem pointsSurjective_residue (S : Scheme.{u}) : (residue S).PointsSurjective :=
  pointsSurjective_iff.mpr fun x ↦ ⟨x, GeometricPoint.ofPoint_hom_apply x default⟩

/-- Every morphism of schemes underlies a morphism to the family of separable closures of the
residue fields, for every family of geometric points of the source. With the identity morphism
this compares an arbitrary family with that one. -/
theorem exists_hom_residue_base_eq (X : GeometricallyPointedScheme.{u}) {S : Scheme.{u}}
    (f : X.scheme ⟶ S) : ∃ F : X ⟶ residue S, F.base = f := by
  have h (i : X.ι) := GeometricPoint.nonempty_hom_ofPoint_iff
    (s := f.mapGeometricPoints.obj (X.point i)).mpr rfl
  exact ⟨{ base := f, index := _, field i := (h i).some.hom, w i := (h i).some.w }, rfl⟩

/-! ### Points with values in fixed fields -/

section Valued

variable {J : Type u} (K : J → Type u) [∀ j, Field (K j)] [∀ j, IsSepClosed (K j)]

/-- The family of all geometric points with values in the members of a fixed family of separably
closed fields. It is functorial in the scheme: a morphism of schemes sends a geometric point to
its composite, with the same field. -/
@[expose, simps]
noncomputable def valued : Scheme.{u} ⥤ GeometricallyPointedScheme.{u} where
  obj S :=
    { scheme := S
      ι := Σ j, Spec (.of (K j)) ⟶ S
      point i := { Ω := K i.1, hom := i.2 } }
  map f :=
    { base := f
      index i := ⟨i.1, i.2 ≫ f⟩
      field _ := 𝟙 _
      w _ := Category.id_comp _ }

/-- The points with values in the members of `K` meet every point of `S` exactly when every
residue field of `S` embeds into some member of `K`. -/
theorem pointsSurjective_valued_iff (S : Scheme.{u}) :
    ((valued K).obj S).PointsSurjective ↔
      ∀ x : S, ∃ j, Nonempty (S.residueField x →+* K j) := by
  refine pointsSurjective_iff.trans (forall_congr' fun x ↦ ⟨?_, ?_⟩)
  · rintro ⟨⟨j, p⟩, hp⟩
    obtain rfl := (congrArg p (Subsingleton.elim (IsLocalRing.closedPoint (K j)) _)).trans hp
    exact ⟨j, ⟨(S.descResidueField (Scheme.stalkClosedPointTo p)).hom⟩⟩
  · rintro ⟨j, ⟨φ⟩⟩
    exact ⟨⟨j, Spec.map (CommRingCat.ofHom φ) ≫ S.fromSpecResidueField x⟩,
      (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply _ _)⟩

end Valued

end GeometricallyPointedScheme

end TauCeti.AlgebraicGeometry
