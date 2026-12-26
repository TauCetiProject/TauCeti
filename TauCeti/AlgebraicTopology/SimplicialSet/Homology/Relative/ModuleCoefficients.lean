/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.MapCoefficients
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Restriction of scalars for relative simplicial homology

Restriction of scalars commutes with relative homology by `SSetPair.homologyFunctorObjCompIso`.
Thus an inclusion of images can be checked after restricting scalars, for instance to the integers
(`SSetPair.range_homologyMap_le_of_restrictScalars`). The coefficient isomorphism lets a caller
use the tensor product with the unit arising in a relative cross product.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace SSetPair

variable {R : Type u} [Ring R]

/-- For morphisms of pairs `α : P ⟶ Q` and `β : P' ⟶ Q` and a ring homomorphism `f : k →+* R`, if
the image of `α` on relative homology is contained in that of `β` with coefficients in a
`k`-module `N` isomorphic to the restriction of `M`, then so it is with coefficients
in the `R`-module `M`. -/
lemma range_homologyMap_le_of_restrictScalars {k : Type u} [Ring k] (f : k →+* R)
    (M : ModuleCat.{u} R) {N : ModuleCat.{u} k} (i : N ≅ (ModuleCat.restrictScalars f).obj M)
    (n : ℕ) {P P' Q : SSetPair.{u}} (α : P ⟶ Q) (β : P' ⟶ Q)
    (h : LinearMap.range (SSetPair.homologyMap α N n).hom ≤
      LinearMap.range (SSetPair.homologyMap β N n).hom) :
    LinearMap.range (SSetPair.homologyMap α M n).hom ≤
      LinearMap.range (SSetPair.homologyMap β M n).hom := by
  let e := homologyFunctorCoefficientIso i n ≪≫
    (SSetPair.homologyFunctorObjCompIso (ModuleCat.restrictScalars.{u} f) M n).symm
  -- Restriction of scalars leaves the underlying types and functions unchanged, so the
  -- witnesses and the equalities obtained from naturality also work over R.
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := h ⟨(e.inv.app P).hom x, rfl⟩
  refine ⟨(e.hom.app P').hom z, ?_⟩
  refine (ConcreteCategory.congr_hom (e.hom.naturality β) z).symm.trans ?_
  refine (congrArg (e.hom.app Q).hom hz).trans ?_
  refine (ConcreteCategory.congr_hom (e.hom.naturality α) ((e.inv.app P).hom x)).trans ?_
  exact congrArg (SSetPair.homologyMap α M n)
    (ConcreteCategory.congr_hom (e.inv_hom_id_app P) x)

end SSetPair
