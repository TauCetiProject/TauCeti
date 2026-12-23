/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Generator
public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.RestrictScalars
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Basic
import TauCeti.CategoryTheory.Shift.Adjunction

/-!
# Exactness and boundary cases of derived scalar extension

For a homomorphism `R →+* S` of commutative rings, derived extension of scalars preserves
distinguished triangles (`RingHom.derivedExtendScalars_isTriangulated`). Its shift comparison
is induced by that of restriction, and the adjunction respects shifts
(`RingHom.derivedExtendScalarsAdj_commShift`). Extension along the identity is naturally
isomorphic to the identity (`TauCeti.derivedExtendScalarsIdIso`), compatibly with shifts
(`TauCeti.derivedExtendScalarsIdIso_commShift`).

* `RingHom.homSingleDerivedExtendScalarsEquiv` identifies maps from the free stalk over `S` to
  the derived extension of the free stalk over `R` in the same degree with `S` as an `S`-module.
* `RingHom.isEmpty_restrictScalars_adj_derivedExtendScalars_of_isSMulRegular` rules out the
  reverse adjunction when `S` is nontrivial and the map kills a regular element.
* `RingHom.isZero_derivedExtendScalars_of_subsingleton` says that extension to a zero ring
  is the zero functor.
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

/-- Maps from the free stalk over `S` to the derived extension of the free stalk over `R`
in degree `n` identify `S`-linearly with `S` by the unit comparison and evaluation at one. -/
def homSingleDerivedExtendScalarsEquiv (n : ℤ) :
    ((singleFunctor _ n).obj (ModuleCat.of S S) ⟶
      (derivedExtendScalars f).obj ((singleFunctor _ n).obj (ModuleCat.of R R))) ≃ₗ[S] S :=
  (Linear.homCongr S (Iso.refl _) (f.derivedExtendScalarsUnitIso n)).trans
    -- The carrier of ModuleCat.of S S is definitionally S, so evaluation lands in S.
    (homSingleSelfEquiv S S (ModuleCat.of S S) n)

/-- Evaluate after identifying the extended free stalk with the free stalk over `S`. -/
@[simp]
lemma homSingleDerivedExtendScalarsEquiv_apply (n : ℤ)
    (g : (singleFunctor _ n).obj (ModuleCat.of S S) ⟶
      (derivedExtendScalars f).obj ((singleFunctor _ n).obj (ModuleCat.of R R))) :
    f.homSingleDerivedExtendScalarsEquiv n g =
      homSingleSelfEquiv S S (ModuleCat.of S S) n (g ≫ (f.derivedExtendScalarsUnitIso n).hom) := by
  simp [homSingleDerivedExtendScalarsEquiv, Linear.homCongr_apply]

/-- The inverse sends `s` to multiplication by `s` followed by the inverse unit comparison. -/
@[simp]
lemma homSingleDerivedExtendScalarsEquiv_symm_apply (n : ℤ) (s : S) :
    (f.homSingleDerivedExtendScalarsEquiv n).symm s =
      (singleFunctor _ n).map (ModuleCat.ofHom (LinearMap.toSpanSingleton S S s)) ≫
        (f.derivedExtendScalarsUnitIso n).inv := by
  simp [homSingleDerivedExtendScalarsEquiv, Linear.homCongr_symm_apply]

/-- If a ring map to a nontrivial ring kills a regular element, derived extension cannot be
right adjoint to restriction. -/
theorem isEmpty_restrictScalars_adj_derivedExtendScalars_of_isSMulRegular
    [Nontrivial S] {r : R} (hr : IsSMulRegular R r) (hf : f r = 0) :
    IsEmpty ((ModuleCat.restrictScalars f).mapDerivedCategory ⊣ derivedExtendScalars f) := by
  constructor
  intro adj
  -- This adjunction would identify the zero group of maps from the restricted free stalk
  -- to the free stalk over R with the additive group of S.
  let i := ((ModuleCat.restrictScalars f).mapDerivedCategorySingleFunctor 0).app (ModuleCat.of S S)
  let v := (Iso.homCongr i.symm (Iso.refl ((singleFunctor _ 0).obj (ModuleCat.of R R)))).trans
    ((adj.homEquiv _ _).trans (f.homSingleDerivedExtendScalarsEquiv 0).toEquiv)
  refine not_subsingleton S (v.subsingleton_congr.mp ?_)
  exact IsSMulRegular.subsingleton_hom_single_of_mem_annihilator (r := r)
    (by simpa only [ModuleCat.coe_of] using hr)
    (Module.mem_annihilator.mpr (ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero hf)) 0

/-- Derived extension to a zero ring is the zero functor. -/
theorem isZero_derivedExtendScalars_of_subsingleton [Subsingleton S] :
    IsZero (derivedExtendScalars f) :=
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

/-- The inverse comparison applies the unit and then the restriction comparison. -/
lemma derivedExtendScalarsIdIso_inv_app (X : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtendScalarsIdIso R).inv.app X =
      (derivedExtendScalarsAdj (RingHom.id R)).unit.app X ≫
        (restrictScalarsIdMapDerivedCategoryIso R).hom.app
          ((derivedExtendScalars (RingHom.id R)).obj X) :=
  Adjunction.leftAdjointIdIso_inv_app _ _ X

/-- The identity comparison for derived extension respects shifts. -/
instance derivedExtendScalarsIdIso_commShift :
    NatTrans.CommShift (derivedExtendScalarsIdIso R).hom ℤ :=
  (derivedExtendScalarsAdj (RingHom.id R)).leftAdjointIdIso_hom_commShift
    (restrictScalarsIdMapDerivedCategoryIso R) ℤ

end TauCeti
