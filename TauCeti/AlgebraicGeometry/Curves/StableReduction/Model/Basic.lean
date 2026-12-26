/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Fibers
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.CategoryTheory.EqToHom

/-!
# Models over discrete valuation rings

This file packages a model of a scheme over the fraction field of a discrete valuation ring.
A model includes its total space, a flat morphism of finite presentation to the spectrum of the
ring (making the total space Noetherian via `TauCeti.Model.isNoetherian_total`), and an explicit
identification of its generic fibre with the prescribed scheme.  Thus a morphism of models is
required to induce the identity on that prescribed generic fibre.

Models form a category.  Properness is deliberately kept as an additional predicate: many
constructions first produce a model and establish properness separately.  The closed points of
a proper model lie in its special fibre (`TauCeti.Model.toBase_eq_closedPoint_of_isClosed`).
-/

public section

noncomputable section

open CategoryTheory Limits
open AlgebraicGeometry

namespace TauCeti

universe u

/-- A flat finitely presented model over a discrete valuation ring, together with an explicit
identification of its generic fibre with a fixed scheme over the fraction field.

Finite presentation is recorded by Mathlib's three constituent properties:
`LocallyOfFinitePresentation`, `QuasiCompact`, and `QuasiSeparated`. -/
structure Model (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (C : Scheme.{u}) (toK : C ⟶ Spec (.of K)) where
  /-- The total space of the model. -/
  total : Scheme.{u}
  /-- The structure morphism of the model. -/
  toBase : total ⟶ Spec (.of R)
  /-- The structure morphism is flat. -/
  flat : Flat toBase
  /-- The structure morphism is locally of finite presentation. -/
  locallyOfFinitePresentation : LocallyOfFinitePresentation toBase
  /-- The structure morphism is quasi-compact. -/
  quasiCompact : QuasiCompact toBase
  /-- The structure morphism is quasi-separated. -/
  quasiSeparated : QuasiSeparated toBase
  /-- The chosen identification of the generic fibre with the prescribed scheme over `K`. -/
  genericFiberIso : genericFiber R K toBase ≅ Over.mk toK

namespace Model

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}

attribute [instance] Model.flat Model.locallyOfFinitePresentation Model.quasiCompact
  Model.quasiSeparated

/-- The total space of a model over a discrete valuation ring is Noetherian, being of finite
presentation over the Noetherian scheme `Spec R`. -/
theorem isNoetherian_total (M : Model R K C toK) : AlgebraicGeometry.IsNoetherian M.total :=
  TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType M.toBase

/-- Properness of the structure morphism is an additional property of a model. -/
abbrev IsProper (M : Model R K C toK) : Prop :=
  AlgebraicGeometry.IsProper M.toBase

/-- **Closed points of a proper model lie in its special fibre.** A closed point `x` of the total
space of a proper model maps to the closed point of `Spec R`. -/
theorem toBase_eq_closedPoint_of_isClosed (M : Model R K C toK) [M.IsProper] {x : M.total}
    (hx : IsClosed {x}) : M.toBase x = IsLocalRing.closedPoint R := by
  -- The structure morphism is a closed map, and the only closed point of the spectrum of a
  -- discrete valuation ring is its closed point.
  have h := M.toBase.isClosedMap {x} hx
  rw [Set.image_singleton] at h
  exact ((IsLocalRing.specializes_closedPoint _).mem_closed h rfl).symm

/-- A morphism of models is a morphism over the DVR that respects the chosen identification of
the generic fibre. -/
structure Hom (M N : Model R K C toK) where
  /-- The morphism of total spaces. -/
  hom : M.total ⟶ N.total
  /-- The morphism commutes with the structure maps to the DVR. -/
  overBase : hom ≫ N.toBase = M.toBase
  /-- On generic fibres, the morphism respects the chosen identifications with `C`. -/
  genericFiber :
    genericFiberMapOfHom R K hom overBase ≫ N.genericFiberIso.hom.left =
      M.genericFiberIso.hom.left

attribute [reassoc (attr := simp)] Hom.overBase Hom.genericFiber

/-- Model morphisms are determined by their maps on total spaces. -/
@[ext]
lemma Hom.ext {M N : Model R K C toK} {f g : Hom M N} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Models of a fixed scheme over the fraction field form a category. -/
instance : Category (Model R K C toK) where
  Hom := Hom
  id M :=
    { hom := 𝟙 M.total
      overBase := by simp
      genericFiber := by rw [genericFiberMapOfHom_id, Category.id_comp] }
  comp f g :=
    { hom := f.hom ≫ g.hom
      overBase := by rw [Category.assoc, g.overBase, f.overBase]
      genericFiber := by
        rw [genericFiberMapOfHom_comp R K g.hom g.overBase f.hom f.overBase, Category.assoc,
          g.genericFiber, f.genericFiber] }
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

@[simp]
lemma id_hom (M : Model R K C toK) : Hom.hom (𝟙 M) = 𝟙 M.total :=
  rfl

@[simp]
lemma comp_hom {M N P : Model R K C toK} (f : M ⟶ N) (g : N ⟶ P) :
    Hom.hom (f ≫ g) = f.hom ≫ g.hom :=
  rfl

/-- The faithful functor sending a model to its total space. -/
def forget : Model R K C toK ⥤ Scheme.{u} where
  obj M := M.total
  map f := f.hom
  map_id M := id_hom M
  map_comp f g := comp_hom f g

@[simp]
lemma forget_obj (M : Model R K C toK) :
    (forget (R := R) (K := K) (C := C) (toK := toK)).obj M = M.total :=
  (rfl)

/-- The map of the total-space functor is the underlying scheme morphism, transported along the
object-map equalities. -/
@[simp]
lemma forget_map {M N : Model R K C toK} (f : M ⟶ N) :
    (forget (R := R) (K := K) (C := C) (toK := toK)).map f =
      eqToHom (forget_obj M) ≫ f.hom ≫ eqToHom (forget_obj N).symm :=
  (rfl)

instance : (forget (R := R) (K := K) (C := C) (toK := toK)).Faithful where
  map_injective {M N} _ _ h := Hom.ext (by
    simpa only [forget_map, eqToHom_conjugate_inj] using h)

end Model

end TauCeti
