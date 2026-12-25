/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import Mathlib.CategoryTheory.EpiMono

/-!
# Rational Borel pairs

A Borel pair over a field consists of a Borel subgroup and a maximal torus in it,
both defined over the field. The torus need not split over that field. A projection
to the torus amounts on coordinate rings to a section of the quotient homomorphism.
Here we record how the inclusion and such a projection act on points, over any
coefficient algebra.
-/

public noncomputable section

open CategoryTheory WithConv

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- A Borel subgroup together with a maximal torus in it, both rational over the base. -/
@[ext]
structure BorelPair (H : FiniteTypeCommHopfAlgCat.{u, u} k) where
  /-- The ideal defining the Borel. -/
  borel : HopfIdeal k H
  /-- The ideal defining the torus. -/
  torus : HopfIdeal k H
  /-- The subgroup is a Borel after passage to an algebraic closure. -/
  isBorel : borel.IsBorel k H.obj
  /-- The torus is maximal in the ambient group. -/
  isMaximalTorus : torus.IsMaximalTorus k H.obj
  /-- The inclusion of subgroups reverses the inclusion of ideals. -/
  borel_le_torus : borel ≤ torus

namespace BorelPair

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} (P : BorelPair H)

/-- The chosen torus as an object of the category of tori. Keeping it as a definition
lets instance search recover the torus from its geometric cocharacter lattice. -/
@[expose] def torusObj : TorusCommHopfAlgCat k :=
  ⟨FiniteTypeCommHopfAlgCat.quotient H P.torus, P.isMaximalTorus.torus⟩

/-- A retraction from the Borel to its torus, in the contravariant description. -/
abbrev TorusProjection :=
  SplitEpi (CommHopfAlgCat.quotientMapOfLe H.obj P.borel_le_torus)

variable (A : Type*) [CommSemiring A] [Algebra k A]

/-- The inclusion of the torus in the Borel on points. -/
abbrev torusInclusion :
    WithConv (P.torusObj.obj →ₐ[k] A) →*
      WithConv (CommHopfAlgCat.quotient H.obj P.borel →ₐ[k] A) :=
  (CommHopfAlgCat.quotientMapOfLe H.obj P.borel_le_torus).hom.mapDomain

/-- The projection on points given a torus projection. -/
abbrev torusProjection (p : P.TorusProjection) :
    WithConv (CommHopfAlgCat.quotient H.obj P.borel →ₐ[k] A) →*
      WithConv (P.torusObj.obj →ₐ[k] A) :=
  p.section_.hom.mapDomain

/-- Projection to the torus is left inverse to inclusion on all points. -/
theorem torusProjection_torusInclusion (p : P.TorusProjection)
    (t : WithConv (P.torusObj.obj →ₐ[k] A)) :
    P.torusProjection A p (P.torusInclusion A t) = t := by
  unfold torusProjection torusInclusion
  unfold torusObj at t ⊢
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp,
    p.id, CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]

end BorelPair

end TauCeti
