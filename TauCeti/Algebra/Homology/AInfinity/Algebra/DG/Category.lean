/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.Category
public import TauCeti.Algebra.Homology.AInfinity.Algebra.DG
public import TauCeti.Algebra.Homology.DG.Algebra.Category

/-!
# Differential graded algebras as `A∞` algebras, functorially

A unital differential graded algebra is an uncurved nonunital `A∞` algebra with `m₁ = d`, `m₂` the
product and no higher operations (`TauCeti.IsNonUnitalDGAlgebra.toAInfinityAlgebra`, after
forgetting the unit), and a DG algebra morphism is a strict `A∞` morphism.  This file packages
this as a functor `TauCeti.DGAlgCat.toAInfinity : DGAlgCat R ⥤ AInfinityAlgCat R`, which forgets
the unit.

## Main definitions

* `TauCeti.DGAlgCat.toAInfinity`: DG algebras as `A∞` algebras.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.1.
-/

public section

open CategoryTheory

namespace TauCeti

universe u r

variable {R : Type r} [CommRing R]

namespace DGAlgCat

/-- A differential graded algebra regarded as an `A∞` algebra, with `m₁ = d`, `m₂` the product and
no higher operations; a DG algebra morphism is a strict `A∞` morphism. -/
-- Exposed: without the body, `toAInfinity_map_hom` and the bar–cobar adjunction bijection fail to
-- typecheck (`AInfinityHom (toAInfinity.obj D).str (toAInfinity.obj E).str` is not seen to be
-- the type of `ψ.hom.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom`).
@[expose]
noncomputable def toAInfinity : DGAlgCat.{u} R ⥤ AInfinityAlgCat.{u} R where
  obj D := AInfinityAlgCat.of R D.isDGAlgebra.toIsNonUnitalDGAlgebra.toAInfinityAlgebra
  map ψ := AInfinityAlgCat.ofHom ψ.hom.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom
  map_id D := by
    ext1
    simp
  map_comp ψ χ := by
    ext1
    simp

/-- A DG algebra regarded as an `A∞` algebra.  Not `@[simp]`: rewriting the object inside
implicit arguments would take the bar–cobar adjunction lemmas out of simp normal form. -/
theorem toAInfinity_obj (D : DGAlgCat.{u} R) :
    toAInfinity.obj D =
      AInfinityAlgCat.of R D.isDGAlgebra.toIsNonUnitalDGAlgebra.toAInfinityAlgebra :=
  rfl

/-- The `A∞` morphism underlying the image of a DG algebra morphism. -/
@[simp]
theorem toAInfinity_map_hom {D E : DGAlgCat.{u} R} (ψ : D ⟶ E) :
    (toAInfinity.map ψ).hom = ψ.hom.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom :=
  AInfinityAlgCat.hom_ofHom _

end DGAlgCat

end TauCeti
