/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Free
public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.RestrictScalars
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Exactness and boundary cases of derived scalar extension

Derived restriction is exact, so its left adjoint inherits shift comparisons and
preserves distinguished triangles. Extension along the identity acts as the identity by Mathlib’s
`CategoryTheory.Adjunction.leftAdjointIdIso`.
For any ring map `R → S` between commutative rings, maps from the free stalk over
`S` to the derived extension of the free stalk over `R` identify additively with `S`.
If the target is nontrivial and the map kills a regular element, derived extension
cannot be right adjoint to restriction. Extension to a zero ring vanishes.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u w w'

open TauCeti

namespace RingHom

variable {R S : Type u} [CommRing R] [CommRing S]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
  (f : R →+* S)

/-- Shift comparison on derived scalar extension adjoint to that on restriction. -/
instance derivedExtendScalarsCommShift : (derivedExtendScalars f).CommShift ℤ :=
  (derivedExtendScalarsAdj f).leftAdjointCommShift ℤ

/-- The extension–restriction adjunction respects these shifts. -/
instance derivedExtendScalarsAdj_commShift : (derivedExtendScalarsAdj f).CommShift ℤ :=
  (derivedExtendScalarsAdj f).commShift_of_rightAdjoint ℤ

/-- Derived scalar extension is exact on unbounded complexes. -/
instance derivedExtendScalars_isTriangulated : (derivedExtendScalars f).IsTriangulated :=
  (derivedExtendScalarsAdj f).isTriangulated_leftAdjoint

local notation "U" => CategoryTheory.Functor.obj (singleFunctor _ 0) (ModuleCat.of S S)
local notation "V" =>
  CategoryTheory.Functor.obj (derivedExtendScalars f)
    (CategoryTheory.Functor.obj (singleFunctor _ 0) (ModuleCat.of R R))

/-- Maps from the free stalk over `S` to the derived extension of the free stalk over `R`
identify with `S` by the unit comparison and evaluation at one. -/
def homSingleDerivedExtendScalarsEquiv : (U ⟶ V) ≃+ S :=
  (Linear.homCongr ℤ (Iso.refl _) f.derivedExtendScalarsUnitIso).toAddEquiv.trans
    (homSingleSelfEquiv S (ModuleCat.of S S) 0)

/-- Evaluate after identifying the extended free stalk with the free stalk over `S`. -/
@[simp]
lemma homSingleDerivedExtendScalarsEquiv_apply (g : U ⟶ V) :
    f.homSingleDerivedExtendScalarsEquiv g =
      homSingleSelfEquiv S (ModuleCat.of S S) 0 (g ≫ f.derivedExtendScalarsUnitIso.hom) := by
  simp [homSingleDerivedExtendScalarsEquiv, Linear.homCongr_apply]

/-- The inverse sends `s` to multiplication by `s` followed by the inverse unit comparison. -/
@[simp]
lemma homSingleDerivedExtendScalarsEquiv_symm_apply (s : S) :
    f.homSingleDerivedExtendScalarsEquiv.symm s =
      (singleFunctor _ 0).map (ModuleCat.ofHom (LinearMap.toSpanSingleton S S s)) ≫
        f.derivedExtendScalarsUnitIso.inv := by
  rw [homSingleDerivedExtendScalarsEquiv, AddEquiv.symm_trans_apply, homSingleSelfEquiv_symm_apply]
  simp [Linear.homCongr_symm_apply]

/-- Evaluating the map attached to `s` returns `s`. Simp uses this before it expands either
direction of the equivalence. -/
@[simp↓]
lemma homSingleDerivedExtendScalarsEquiv_apply_symm_apply (s : S) :
    f.homSingleDerivedExtendScalarsEquiv (f.homSingleDerivedExtendScalarsEquiv.symm s) = s :=
  AddEquiv.apply_symm_apply _ s

/-- The map attached to the value of `g` is `g`. Simp uses this before it expands either
direction of the equivalence. -/
@[simp↓]
lemma homSingleDerivedExtendScalarsEquiv_symm_apply_apply (g : U ⟶ V) :
    f.homSingleDerivedExtendScalarsEquiv.symm (f.homSingleDerivedExtendScalarsEquiv g) = g :=
  AddEquiv.symm_apply_apply _ g

/-- If a ring map to a nontrivial ring kills a regular element, derived extension cannot be
right adjoint to restriction. Such an adjunction would identify the zero group of maps
from the restricted free stalk to the free stalk over `R` with the additive group of `S`. -/
theorem isEmpty_restrictScalars_adj_derivedExtendScalars_of_isSMulRegular
    [Nontrivial S] {r : R} (hr : IsSMulRegular R r) (hf : f r = 0) :
    IsEmpty ((ModuleCat.restrictScalars f).mapDerivedCategory ⊣ derivedExtendScalars f) := by
  constructor
  intro adj
  let i := ((ModuleCat.restrictScalars f).mapDerivedCategorySingleFunctor 0).app (ModuleCat.of S S)
  let v := (Iso.homCongr i.symm (Iso.refl ((singleFunctor _ 0).obj (ModuleCat.of R R)))).trans
    ((adj.homEquiv _ _).trans f.homSingleDerivedExtendScalarsEquiv.toEquiv)
  refine not_subsingleton S (v.subsingleton_congr.mp ?_)
  exact IsSMulRegular.subsingleton_hom_single_of_mem_annihilator (r := r) hr
    (Module.mem_annihilator.mpr (ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero hf)) 0

-- Derived extension to a zero ring is the zero functor.
example [Subsingleton S] : IsZero (derivedExtendScalars f) :=
  Functor.isZero _ fun _ ↦ isZero_of_subsingleton_ring _

end RingHom

namespace TauCeti

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Extension along the identity induces the identity on the derived category. -/
def derivedExtendScalarsIdIso : derivedExtendScalars (RingHom.id R) ≅ 𝟭 _ :=
  (derivedExtendScalarsAdj (RingHom.id R)).leftAdjointIdIso
    (restrictScalarsIdMapDerivedCategoryIso R)

/-- The identity comparison applies extension to the inverse restriction comparison
and then applies the counit of the adjunction. -/
lemma derivedExtendScalarsIdIso_hom_app (X : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtendScalarsIdIso R).hom.app X =
      (derivedExtendScalars (RingHom.id R)).map
        ((restrictScalarsIdMapDerivedCategoryIso R).inv.app X) ≫
      (derivedExtendScalarsAdj (RingHom.id R)).counit.app X :=
  Adjunction.leftAdjointIdIso_hom_app _ _ X

/-- The identity comparison for derived extension respects shifts. -/
instance derivedExtendScalarsIdIso_commShift :
    NatTrans.CommShift (derivedExtendScalarsIdIso R).hom ℤ := by
  have h : (derivedExtendScalarsIdIso R).hom =
      (derivedExtendScalars (RingHom.id R)).leftUnitor.inv ≫
        Functor.whiskerRight (restrictScalarsIdMapDerivedCategoryIso R).inv _ ≫
        (derivedExtendScalarsAdj (RingHom.id R)).counit := by
    ext X
    simp [derivedExtendScalarsIdIso_hom_app]
  rw [h]
  infer_instance

end TauCeti
