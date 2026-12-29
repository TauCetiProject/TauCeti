/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Coherence
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Rank

/-!
# Affine charts of the Cartier dual

For a finite locally free commutative group scheme over an arbitrary scheme, take the
Cartier dual after restriction to each affine test scheme. To glue these duals one
needs comparisons for refinements, including affine charts of non-affine overlaps.

The transition from the dual on the finer chart to the pullback of the dual on the
coarser chart combines the dual of `toAffineBaseChangeIso` with the affine comparison
`cartierDualBaseChangeIso`. The tower law identifies the two transitions on a common
refinement. Inverse biduality carries the resulting double-dual transitions back to
the original restriction maps.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

open FiniteLocallyFreeCommAffineGroupSchemeCat
open FiniteLocallyFreeCommAffineGroupSchemeCat renaming baseChangeFunctor → pull

variable {X : Scheme.{u}} (G : FiniteFlatCommGroupScheme X)
  {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {f : Spec (CommRingCat.of R) ⟶ X} {g : Spec (CommRingCat.of S) ⟶ X}

/-- The affine Cartier dual of the restriction along an affine test scheme. -/
noncomputable abbrev cartierDualChart (f : Spec (CommRingCat.of R) ⟶ X) :
    FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) :=
  cartierDual R ((toAffine _).obj (G.baseChange f))

/-- The rank on a dual chart is the pullback of the original rank function. -/
@[simp]
theorem finrank_cartierDualChart (f : Spec (CommRingCat.of R) ⟶ X)
    (x : Spec (CommRingCat.of R)) :
    (G.cartierDualChart f).obj.obj.X.hom.finrank x = G.structureMap.finrank (f x) := by
  rw [cartierDualChart, finrank_cartierDual, toAffine_obj_obj_obj_X_hom,
    finrank_structureMap_baseChange]

/-- Transition from a finer dual chart to the scalar extension of a coarser one. -/
noncomputable def cartierDualChartIso (h : Spec.algebraMap R S ≫ f = g) :
    G.cartierDualChart g ≅ (pull R S).obj (G.cartierDualChart f) :=
  (cartierDualFunctor S).mapIso (G.toAffineBaseChangeIso h).op ≪≫
    cartierDualBaseChangeIso S ((toAffine _).obj (G.baseChange f))

/-- The transition first dualizes the pullback comparison. -/
@[simp]
theorem cartierDualChartIso_hom (h : Spec.algebraMap R S ≫ f = g) :
    (G.cartierDualChartIso h).hom =
      (cartierDualFunctor S).map (G.toAffineBaseChangeIso h).hom.op ≫
        (cartierDualBaseChangeIso S ((toAffine _).obj (G.baseChange f))).hom := (rfl)

/-- The inverse transition first undoes the affine duality comparison. -/
@[simp]
theorem cartierDualChartIso_inv (h : Spec.algebraMap R S ≫ f = g) :
    (G.cartierDualChartIso h).inv =
      (cartierDualBaseChangeIso S ((toAffine _).obj (G.baseChange f))).inv ≫
        (cartierDualFunctor S).map (G.toAffineBaseChangeIso h).inv.op := (rfl)

@[reassoc]
private theorem comparison_naturality
    {A B : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (a : A ⟶ B) :
    (cartierDualBaseChangeIso S B).hom ≫ (pull R S).map ((cartierDualFunctor R).map a.op) =
      (cartierDualFunctor S).map ((pull R S).map a).op ≫
        (cartierDualBaseChangeIso S A).hom :=
  ((cartierDualBaseChangeNatIso R S).hom.naturality a.op).symm

/-- Duals of restricted homomorphisms commute with chart transitions. -/
@[reassoc]
theorem cartierDualChartIso_hom_naturality {G H : FiniteFlatCommGroupScheme X}
    (h : Spec.algebraMap R S ≫ f = g) (a : G ⟶ H) :
    (H.cartierDualChartIso h).hom ≫
        (pull R S).map ((cartierDualFunctor R).map
          ((toAffine _).map ((baseChangeFunctor f).map a)).op) =
      (cartierDualFunctor S).map ((toAffine _).map ((baseChangeFunctor g).map a)).op ≫
        (G.cartierDualChartIso h).hom := by
  have sq := (cartierDualFunctor S).map_commSq
    (CommSq.mk (toAffineBaseChangeIso_hom_naturality h a)).op
  simp only [cartierDualChartIso_hom, Category.assoc]
  rw [comparison_naturality (A := (toAffine _).obj (G.baseChange f)), sq.flip.w_assoc]

/-- Two successive transitions followed by the pullback comparison give the
direct transition to the finest chart. -/
@[reassoc]
theorem cartierDualChartIso_hom_comp
    {T : Type u} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    {i : Spec (CommRingCat.of T) ⟶ X}
    (h : Spec.algebraMap R S ≫ f = g) (l : Spec.algebraMap R T ≫ f = i) :
    (G.cartierDualChartIso
        (Category.comp_eq_of_comp_eq (Spec.algebraMap_comp_algebraMap R S T) h l)).hom ≫
      (pull S T).map (G.cartierDualChartIso h).hom ≫
      (baseChangeFunctorTowerIso R S T).hom.app (G.cartierDualChart f) =
        (G.cartierDualChartIso l).hom := by
  simp only [cartierDualChartIso_hom, Functor.map_comp, Category.assoc]
  have sq := (cartierDualFunctor T).map_commSq
    (CommSq.mk (G.toAffineBaseChangeIso_hom_comp h l)).op
  rw [comparison_naturality_assoc, sq.flip.w_assoc, cartierDualBaseChangeIso_hom_comp]

/-- Inverse biduality identifies the dual of the chart transition with the
original pullback comparison after scalar extension of inverse biduality. -/
@[reassoc]
theorem cartierDualChartIso_map_hom_cartierDualDualIso_inv
    (h : Spec.algebraMap R S ≫ f = g) :
    (cartierDualFunctor S).map (G.cartierDualChartIso h).hom.op ≫
        (cartierDualDualIso S ((toAffine _).obj (G.baseChange g))).inv =
      (cartierDualBaseChangeIso S (G.cartierDualChart f)).hom ≫
        (pull R S).map (cartierDualDualIso R ((toAffine _).obj (G.baseChange f))).inv ≫
        (G.toAffineBaseChangeIso h).hom := by
  rw [cartierDualChartIso_hom, op_comp, Functor.map_comp, Category.assoc,
    cartierDualBaseChangeIso_hom_map_cartierDualDualIso_inv_assoc]
  exact congrArg (_ ≫ ·) ((cartierDualDualNatIso S).inv.naturality
    (G.toAffineBaseChangeIso h).hom)

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
