/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.CochainComplex.Shift.Basic
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# The shift of the homotopy category of K-injective complexes

The DG shift functors `TauCeti.KInjectiveDGCategory.shiftFunctor` of K-injective complexes carry
DG natural isomorphisms `K⟦0⟧ ≅ K` and `K⟦a + b⟧ ≅ K⟦a⟧⟦b⟧`, the restrictions of the ambient
comparisons `TauCeti.CochainComplexDG.shiftZeroIso` and `TauCeti.CochainComplexDG.shiftAddIso`.
Their components are the ambient components, Mathlib's cochain shift isomorphisms, so their unit
and associativity laws at the DG level are those of `TauCeti.CochainComplexDG.shiftAddIso`. On
the homotopy category `H⁰` they make the induced functors a shift `HasShift H⁰ ℤ` in the sense of
Mathlib, whose zero and addition isomorphisms are the classes of Mathlib's cochain comparisons.

Two checks close the file: the DG shift by `1` negates degree-one cochains, and the shift by `1`
of `H⁰` moves a complex concentrated in degree `0` to degree `-1`.

The comparison `TauCeti.KInjectiveDGCategory.toDerivedCategory` with the derived category
commutes with these shifts: its commutation isomorphisms are
`TauCeti.KInjectiveDGCategory.toDerivedCategoryShiftIso`, and they are compatible with the zero
and addition isomorphisms of both shifts (`Functor.CommShift`). When K-injective resolutions
exist, the comparison is an equivalence, so the cohomological shift of K-injective complexes
models the shift of the derived category.

## Main definitions

* `TauCeti.KInjectiveDGCategory.shiftZeroIso`, `TauCeti.KInjectiveDGCategory.shiftAddIso`: the
  zero and addition isomorphisms of the DG shift of K-injective complexes.
* `TauCeti.KInjectiveDGCategory.homotopyCategoryShiftMkCore`: the shift of `H⁰`.
* `TauCeti.KInjectiveDGCategory.commShiftToDerivedCategory`: the comparison with the derived
  category commutes with the shifts.

## References

* B. Keller, *Deriving DG categories*, §1 and §2.
-/

public section

noncomputable section

open CategoryTheory CochainComplex.HomComplex

namespace TauCeti

universe w v u

namespace KInjectiveDGCategory

variable (R : Type v) [CommRing R] {A : Type u} [Category.{v} A] [Abelian A] [Linear R A]

/-! ### The zero and addition isomorphisms -/

/-- Shift by zero of K-injective complexes is DG naturally isomorphic to the identity. -/
def shiftZeroIso :
    (⟨shiftFunctor (A := A) R 0⟩ : DGFunctor R (KInjectiveDGCategory A) _) ≅
      ⟨EnrichedFunctor.id _ _⟩ :=
  -- The restriction of the identity DG functor is definitionally the identity DG functor.
  DGFullSubcategory.restrictIso _ (fun _ h ↦ h) (CochainComplexDG.shiftZeroIso R)

/-- The component of the zero-shift comparison is Mathlib's cochain shift comparison. -/
@[simp]
theorem dgApp_shiftZeroIso_hom (K : KInjectiveDGCategory A) :
    (shiftZeroIso R).hom.dgApp K = (CochainComplexDG.shiftZeroIso R).hom.dgApp K.obj :=
  DGFullSubcategory.dgApp_restrictIso_hom _ K

/-- The inverse zero-shift comparison has the ambient inverse component. -/
@[simp]
theorem dgApp_shiftZeroIso_inv (K : KInjectiveDGCategory A) :
    (shiftZeroIso R).inv.dgApp K = (CochainComplexDG.shiftZeroIso R).inv.dgApp K.obj :=
  DGFullSubcategory.dgApp_restrictIso_inv _ K

/-- Shift of K-injective complexes by a sum is DG naturally isomorphic to the two successive
shifts. -/
def shiftAddIso (a b : ℤ) :
    (⟨shiftFunctor (A := A) R (a + b)⟩ : DGFunctor R (KInjectiveDGCategory A) _) ≅
      ⟨(shiftFunctor R a).comp _ (shiftFunctor R b)⟩ :=
  -- The restriction of a composite DG functor is definitionally the composite of the
  -- restrictions.
  DGFullSubcategory.restrictIso _ (fun K h ↦ (CochainComplex.isKInjective_shift_iff _ b).2
    ((CochainComplex.isKInjective_shift_iff K a).2 h)) (CochainComplexDG.shiftAddIso R a b)

/-- The component of the addition comparison is Mathlib's cochain shift comparison. -/
@[simp]
theorem dgApp_shiftAddIso_hom (a b : ℤ) (K : KInjectiveDGCategory A) :
    (shiftAddIso R a b).hom.dgApp K = (CochainComplexDG.shiftAddIso R a b).hom.dgApp K.obj :=
  DGFullSubcategory.dgApp_restrictIso_hom _ K

/-- The inverse addition comparison has the ambient inverse component. -/
@[simp]
theorem dgApp_shiftAddIso_inv (a b : ℤ) (K : KInjectiveDGCategory A) :
    (shiftAddIso R a b).inv.dgApp K = (CochainComplexDG.shiftAddIso R a b).inv.dgApp K.obj :=
  DGFullSubcategory.dgApp_restrictIso_inv _ K

/-! ### The shift of the homotopy category -/

section homotopy

open DGHomotopyCategory

variable {R}

private theorem homOf_eq_homOf {X Y : KInjectiveDGCategory A} {f g : DGHom R 0 X Y}
    (hf : f ∈ dgCycles R X Y) (hg : g ∈ dgCycles R X Y) (h : f = g) :
    homOf R f hf = homOf R g hg := by
  subst h
  rfl

/-- The class in `H⁰` of a chain map of K-injective complexes. -/
private abbrev homOfHom {K L : CochainComplex A ℤ} [K.IsKInjective] [L.IsKInjective]
    (f : K ⟶ L) : of R (⟨K, ‹_›⟩ : KInjectiveDGCategory A) ⟶ of R ⟨L, ‹_›⟩ :=
  homOf R (Cochain.ofHom f) (ofHom_mem_dgCycles R A f)

private theorem homOfHom_comp {K L M : CochainComplex A ℤ} [K.IsKInjective] [L.IsKInjective]
    [M.IsKInjective] (f : K ⟶ L) (g : L ⟶ M) :
    homOfHom (R := R) (f ≫ g) = homOfHom f ≫ homOfHom g := by
  rw [homOf_comp]
  refine homOf_eq_homOf _ _ ?_
  rw [dgCompZero_def, DGFullSubcategory.dgComp_eq, ← dgCompZero_def, dgCompZero_ofHom]

private theorem homOfHom_id (K : CochainComplex A ℤ) [K.IsKInjective] :
    homOfHom (R := R) (𝟙 K) = 𝟙 (of R (⟨K, ‹_›⟩ : KInjectiveDGCategory A)) := by
  refine (homOf_eq_homOf _ _ ?_).trans (homOf_dgId R _)
  rw [DGFullSubcategory.dgId_eq, dgId_linearHomComplex]

/-- An identity of shifts in `H⁰` is the class of the corresponding identity of complexes. -/
private theorem eqToHom_eq_homOfHom (K : CochainComplex A ℤ) [K.IsKInjective] {n m : ℤ}
    (h : n = m)
    (h' : of R (⟨K⟦n⟧, inferInstance⟩ : KInjectiveDGCategory A) = of R ⟨K⟦m⟧, inferInstance⟩) :
    eqToHom h' = homOfHom (eqToHom (congrArg (fun k : ℤ ↦ K⟦k⟧) h)) := by
  subst h
  exact (homOfHom_id _).symm

private theorem shiftFunctor_map_homOfHom (a : ℤ) {K L : CochainComplex A ℤ} [K.IsKInjective]
    [L.IsKInjective] (f : K ⟶ L) :
    (shiftFunctor R a).mapDGHomotopyCategory.map (homOfHom f) = homOfHom (f⟦a⟧') := by
  rw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
  refine homOf_eq_homOf _ _ ?_
  rw [DGFullSubcategory.restrict_dgMap, CochainComplexDG.dgMap_shiftFunctor_ofHom]

private theorem shiftZeroIso_hom_app (K : CochainComplex A ℤ) [K.IsKInjective] :
    (DGFunctor.mapDGHomotopyCategoryIso (shiftZeroIso (A := A) R) ≪≫
      EnrichedFunctor.mapDGHomotopyCategoryIdIso).hom.app (of R ⟨K, ‹_›⟩) =
        homOfHom (K := K⟦(0 : ℤ)⟧) (L := K)
          ((CategoryTheory.shiftFunctorZero (CochainComplex A ℤ) ℤ).hom.app K) := by
  simp only [Iso.trans_hom, NatTrans.comp_app, DGFunctor.mapDGHomotopyCategoryIso_hom,
    DGNatTrans.mapDGHomotopyCategory_app_eq_homOf_dgApp,
    EnrichedFunctor.mapDGHomotopyCategoryIdIso_hom_app]
  refine (Category.comp_id _).trans (homOf_eq_homOf _ _ ?_)
  rw [dgApp_shiftZeroIso_hom, CochainComplexDG.dgApp_shiftZeroIso_hom]

private theorem shiftZeroIso_inv_app (K : CochainComplex A ℤ) [K.IsKInjective] :
    (DGFunctor.mapDGHomotopyCategoryIso (shiftZeroIso (A := A) R) ≪≫
      EnrichedFunctor.mapDGHomotopyCategoryIdIso).inv.app (of R ⟨K, ‹_›⟩) =
        homOfHom (K := K) (L := K⟦(0 : ℤ)⟧)
          ((CategoryTheory.shiftFunctorZero (CochainComplex A ℤ) ℤ).inv.app K) := by
  simp only [Iso.trans_inv, NatTrans.comp_app, DGFunctor.mapDGHomotopyCategoryIso_inv,
    DGNatTrans.mapDGHomotopyCategory_app_eq_homOf_dgApp,
    EnrichedFunctor.mapDGHomotopyCategoryIdIso_inv_app]
  refine (Category.id_comp _).trans (homOf_eq_homOf _ _ ?_)
  rw [dgApp_shiftZeroIso_inv, CochainComplexDG.dgApp_shiftZeroIso_inv]

private theorem shiftAddIso_hom_app (a b : ℤ) (K : CochainComplex A ℤ) [K.IsKInjective] :
    (DGFunctor.mapDGHomotopyCategoryIso (shiftAddIso (A := A) R a b) ≪≫
      EnrichedFunctor.mapDGHomotopyCategoryCompIso _ _).hom.app (of R ⟨K, ‹_›⟩) =
        homOfHom (K := K⟦a + b⟧) (L := K⟦a⟧⟦b⟧)
          ((CategoryTheory.shiftFunctorAdd (CochainComplex A ℤ) a b).hom.app K) := by
  simp only [Iso.trans_hom, NatTrans.comp_app, DGFunctor.mapDGHomotopyCategoryIso_hom,
    DGNatTrans.mapDGHomotopyCategory_app_eq_homOf_dgApp,
    EnrichedFunctor.mapDGHomotopyCategoryCompIso_hom_app]
  refine (Category.comp_id _).trans (homOf_eq_homOf _ _ ?_)
  rw [dgApp_shiftAddIso_hom, CochainComplexDG.dgApp_shiftAddIso_hom]

private theorem shiftAddIso_inv_app (a b : ℤ) (K : CochainComplex A ℤ) [K.IsKInjective] :
    (DGFunctor.mapDGHomotopyCategoryIso (shiftAddIso (A := A) R a b) ≪≫
      EnrichedFunctor.mapDGHomotopyCategoryCompIso _ _).inv.app (of R ⟨K, ‹_›⟩) =
        homOfHom (K := K⟦a⟧⟦b⟧) (L := K⟦a + b⟧)
          ((CategoryTheory.shiftFunctorAdd (CochainComplex A ℤ) a b).inv.app K) := by
  simp only [Iso.trans_inv, NatTrans.comp_app, DGFunctor.mapDGHomotopyCategoryIso_inv,
    DGNatTrans.mapDGHomotopyCategory_app_eq_homOf_dgApp,
    EnrichedFunctor.mapDGHomotopyCategoryCompIso_inv_app]
  refine (Category.id_comp _).trans (homOf_eq_homOf _ _ ?_)
  rw [dgApp_shiftAddIso_inv, CochainComplexDG.dgApp_shiftAddIso_inv]

variable (R A) in
/-- The shift of the homotopy category `H⁰` of K-injective complexes. The shift by `a` is induced
by the DG shift `TauCeti.KInjectiveDGCategory.shiftFunctor R a`, and the isomorphisms
`K⟦0⟧ ≅ K` and `K⟦a + b⟧ ≅ K⟦a⟧⟦b⟧` are induced by the DG isomorphisms
`TauCeti.KInjectiveDGCategory.shiftZeroIso` and `TauCeti.KInjectiveDGCategory.shiftAddIso`. -/
-- The shift functors of `H⁰` must compute to the induced functors for the component lemmas and
-- the commutation isomorphisms with the derived category.
@[expose]
def homotopyCategoryShiftMkCore :
    ShiftMkCore (DGHomotopyCategory R (KInjectiveDGCategory A)) ℤ where
  F a := (shiftFunctor R a).mapDGHomotopyCategory
  zero := DGFunctor.mapDGHomotopyCategoryIso (shiftZeroIso R) ≪≫
    EnrichedFunctor.mapDGHomotopyCategoryIdIso
  add a b := DGFunctor.mapDGHomotopyCategoryIso (shiftAddIso R a b) ≪≫
    EnrichedFunctor.mapDGHomotopyCategoryCompIso _ _
  assoc_hom_app a b c X := by
    obtain ⟨⟨K, hK⟩, rfl⟩ := of_surjective R X
    have key := congrArg (homOfHom (R := R) (K := K⟦a + b + c⟧) (L := K⟦a⟧⟦b⟧⟦c⟧))
      (CategoryTheory.shiftFunctorAdd_assoc_hom_app a b c K)
    simp only [shiftFunctorAdd', Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
      eqToHom_app, Category.assoc] at key
    rw [homOfHom_comp (L := K⟦a + b⟧⟦c⟧), homOfHom_comp (L := K⟦a + (b + c)⟧),
      homOfHom_comp (L := K⟦a⟧⟦b + c⟧),
      ← shiftFunctor_map_homOfHom c (K := K⟦a + b⟧) (L := K⟦a⟧⟦b⟧)
        ((CategoryTheory.shiftFunctorAdd _ a b).hom.app K),
      ← shiftAddIso_hom_app (a + b) c K, ← shiftAddIso_hom_app a b K,
      ← shiftAddIso_hom_app a (b + c) K, ← shiftAddIso_hom_app b c (K⟦a⟧)] at key
    exact key.trans (congrArg (· ≫ _) (eqToHom_eq_homOfHom K (add_assoc a b c) _).symm)
  zero_add_hom_app n X := by
    obtain ⟨⟨K, hK⟩, rfl⟩ := of_surjective R X
    have key := congrArg (homOfHom (R := R) (K := K⟦0 + n⟧) (L := K⟦(0 : ℤ)⟧⟦n⟧))
      (CategoryTheory.shiftFunctorAdd_zero_add_hom_app n K)
    rw [homOfHom_comp (L := K⟦n⟧),
      ← shiftFunctor_map_homOfHom n (K := K) (L := K⟦(0 : ℤ)⟧)
        ((CategoryTheory.shiftFunctorZero _ ℤ).inv.app K),
      ← shiftAddIso_hom_app 0 n K, ← shiftZeroIso_inv_app K] at key
    exact key.trans (congrArg (· ≫ _) (eqToHom_eq_homOfHom K (zero_add n) _).symm)
  add_zero_hom_app n X := by
    obtain ⟨⟨K, hK⟩, rfl⟩ := of_surjective R X
    have key := congrArg (homOfHom (R := R) (K := K⟦n + 0⟧) (L := K⟦n⟧⟦(0 : ℤ)⟧))
      (CategoryTheory.shiftFunctorAdd_add_zero_hom_app n K)
    rw [homOfHom_comp (L := K⟦n⟧), ← shiftAddIso_hom_app n 0 K,
      ← shiftZeroIso_inv_app (K⟦n⟧)] at key
    exact key.trans (congrArg (· ≫ _) (eqToHom_eq_homOfHom K (add_zero n) _).symm)

/-- **The homotopy category of K-injective complexes has a shift by `ℤ`**, induced by the DG
shift functors `TauCeti.KInjectiveDGCategory.shiftFunctor`. -/
instance hasShiftHomotopyCategory :
    HasShift (DGHomotopyCategory R (KInjectiveDGCategory A)) ℤ :=
  hasShiftMk _ _ (homotopyCategoryShiftMkCore R A)

variable (R A) in
/-- The shift by `a` of `H⁰` of K-injective complexes is the functor induced by the DG shift. -/
theorem shiftFunctor_eq_mapDGHomotopyCategory (a : ℤ) :
    CategoryTheory.shiftFunctor (DGHomotopyCategory R (KInjectiveDGCategory A)) a =
      (shiftFunctor R a).mapDGHomotopyCategory :=
  (rfl)

instance (a : ℤ) :
    (CategoryTheory.shiftFunctor (DGHomotopyCategory R (KInjectiveDGCategory A)) a).Additive :=
  inferInstanceAs (shiftFunctor R a).mapDGHomotopyCategory.Additive

instance (a : ℤ) :
    (CategoryTheory.shiftFunctor (DGHomotopyCategory R (KInjectiveDGCategory A)) a).Linear R :=
  inferInstanceAs ((shiftFunctor R a).mapDGHomotopyCategory.Linear R)

/-- The shift of a K-injective complex in `H⁰` is its shifted complex. -/
@[simp]
theorem shiftFunctor_obj_of (a : ℤ) (K : KInjectiveDGCategory A) :
    (CategoryTheory.shiftFunctor (DGHomotopyCategory R (KInjectiveDGCategory A)) a).obj
        (of R K) = of R ((shiftFunctor R a).obj K) :=
  (rfl)

/-- The shift of the class of a closed degree-zero morphism is the class of its signed DG
shift. -/
@[simp]
theorem shiftFunctor_map_homOf (a : ℤ) {K L : KInjectiveDGCategory A} (f : DGHom R 0 K L)
    (hf : f ∈ dgCycles R K L) :
    (CategoryTheory.shiftFunctor (DGHomotopyCategory R (KInjectiveDGCategory A)) a).map
        (homOf R f hf) =
      homOf R ((shiftFunctor R a).dgMap 0 f) ((shiftFunctor R a).dgMap_mem_dgCycles hf) :=
  EnrichedFunctor.mapDGHomotopyCategory_map_homOf _ f hf

/-- The isomorphism `K⟦0⟧ ≅ K` of the shift of `H⁰` is the class of Mathlib's cochain
comparison. -/
@[simp]
theorem shiftFunctorZero_hom_app_of (K : CochainComplex A ℤ) [K.IsKInjective] :
    (shiftFunctorZero (DGHomotopyCategory R (KInjectiveDGCategory A)) ℤ).hom.app
        (of R ⟨K, ‹_›⟩) =
      homOf R (X := (⟨K⟦(0 : ℤ)⟧, inferInstance⟩ : KInjectiveDGCategory A))
        (Y := (⟨K, ‹_›⟩ : KInjectiveDGCategory A))
        (Cochain.ofHom ((CategoryTheory.shiftFunctorZero (CochainComplex A ℤ) ℤ).hom.app K))
        (ofHom_mem_dgCycles R A _) := by
  rw [ShiftMkCore.shiftFunctorZero_eq]
  exact shiftZeroIso_hom_app K

/-- The isomorphism `K ≅ K⟦0⟧` of the shift of `H⁰` is the class of Mathlib's cochain
comparison. -/
@[simp]
theorem shiftFunctorZero_inv_app_of (K : CochainComplex A ℤ) [K.IsKInjective] :
    (shiftFunctorZero (DGHomotopyCategory R (KInjectiveDGCategory A)) ℤ).inv.app
        (of R ⟨K, ‹_›⟩) =
      homOf R (X := (⟨K, ‹_›⟩ : KInjectiveDGCategory A))
        (Y := (⟨K⟦(0 : ℤ)⟧, inferInstance⟩ : KInjectiveDGCategory A))
        (Cochain.ofHom ((CategoryTheory.shiftFunctorZero (CochainComplex A ℤ) ℤ).inv.app K))
        (ofHom_mem_dgCycles R A _) := by
  rw [ShiftMkCore.shiftFunctorZero_eq]
  exact shiftZeroIso_inv_app K

/-- The isomorphism `K⟦a + b⟧ ≅ K⟦a⟧⟦b⟧` of the shift of `H⁰` is the class of Mathlib's cochain
comparison. -/
@[simp]
theorem shiftFunctorAdd_hom_app_of (a b : ℤ) (K : CochainComplex A ℤ) [K.IsKInjective] :
    (shiftFunctorAdd (DGHomotopyCategory R (KInjectiveDGCategory A)) a b).hom.app
        (of R ⟨K, ‹_›⟩) =
      homOf R (X := (⟨K⟦a + b⟧, inferInstance⟩ : KInjectiveDGCategory A))
        (Y := (⟨K⟦a⟧⟦b⟧, inferInstance⟩ : KInjectiveDGCategory A))
        (Cochain.ofHom ((CategoryTheory.shiftFunctorAdd (CochainComplex A ℤ) a b).hom.app K))
        (ofHom_mem_dgCycles R A _) := by
  rw [ShiftMkCore.shiftFunctorAdd_eq]
  exact shiftAddIso_hom_app a b K

/-- The isomorphism `K⟦a⟧⟦b⟧ ≅ K⟦a + b⟧` of the shift of `H⁰` is the class of Mathlib's cochain
comparison. -/
@[simp]
theorem shiftFunctorAdd_inv_app_of (a b : ℤ) (K : CochainComplex A ℤ) [K.IsKInjective] :
    (shiftFunctorAdd (DGHomotopyCategory R (KInjectiveDGCategory A)) a b).inv.app
        (of R ⟨K, ‹_›⟩) =
      homOf R (X := (⟨K⟦a⟧⟦b⟧, inferInstance⟩ : KInjectiveDGCategory A))
        (Y := (⟨K⟦a + b⟧, inferInstance⟩ : KInjectiveDGCategory A))
        (Cochain.ofHom ((CategoryTheory.shiftFunctorAdd (CochainComplex A ℤ) a b).inv.app K))
        (ofHom_mem_dgCycles R A _) := by
  rw [ShiftMkCore.shiftFunctorAdd_eq]
  exact shiftAddIso_inv_app a b K

/-! ### Compatibility with the derived category -/

variable [HasDerivedCategory.{w} A]

/-- **The comparison with the derived category commutes with the shifts.** Its commutation
isomorphisms are `TauCeti.KInjectiveDGCategory.toDerivedCategoryShiftIso`, which are compatible
with the zero and addition isomorphisms of the shifts of `H⁰` and of the derived category. -/
instance commShiftToDerivedCategory : (toDerivedCategory R A).CommShift ℤ where
  commShiftIso a := toDerivedCategoryShiftIso R a
  commShiftIso_zero := by
    ext X
    obtain ⟨⟨K, hK⟩, rfl⟩ := of_surjective R X
    have h := congrArg (fun e ↦ e.hom.app K) (Functor.commShiftIso_zero
      (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ℤ)
    simp only [Functor.CommShift.isoZero_hom_app] at h
    refine (toDerivedCategoryShiftIso_hom_app R 0 _).trans (h.trans ?_)
    rw [Functor.CommShift.isoZero_hom_app, shiftFunctorZero_hom_app_of]
    exact congrArg (· ≫ _) (toDerivedCategory_map_homOf R A _ _).symm
  commShiftIso_add a b := by
    ext X
    obtain ⟨⟨K, hK⟩, rfl⟩ := of_surjective R X
    have h := congrArg (fun e ↦ e.hom.app K) (Functor.commShiftIso_add
      (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) a b)
    simp only [Functor.CommShift.isoAdd_hom_app] at h
    refine (toDerivedCategoryShiftIso_hom_app R (a + b) _).trans (h.trans ?_)
    refine Eq.trans ?_ (Functor.CommShift.isoAdd_hom_app (F := toDerivedCategory R A) (a := a)
      (b := b) (toDerivedCategoryShiftIso (A := A) R a) (toDerivedCategoryShiftIso (A := A) R b)
      (of R ⟨K, hK⟩)).symm
    rw [shiftFunctorAdd_hom_app_of, toDerivedCategoryShiftIso_hom_app,
      toDerivedCategoryShiftIso_hom_app]
    exact congrArg (· ≫ _) (toDerivedCategory_map_homOf R A (K := K⟦a + b⟧) (L := K⟦a⟧⟦b⟧)
      ((CategoryTheory.shiftFunctorAdd _ a b).hom.app K) _).symm

/-- The commutation isomorphisms of the comparison with the derived category are
`TauCeti.KInjectiveDGCategory.toDerivedCategoryShiftIso`. -/
@[simp]
theorem toDerivedCategory_commShiftIso (a : ℤ) :
    (toDerivedCategory R A).commShiftIso a = toDerivedCategoryShiftIso R a :=
  (rfl)

end homotopy

/-! ### Checks -/

/-- The DG shift by `1` of K-injective complexes negates a degree-one cochain. -/
example {K L : KInjectiveDGCategory A} (z : DGHom R 1 K L) :
    (shiftFunctor R 1).dgMap 1 z = -(z : Cochain K.obj L.obj 1).shift 1 := by
  rw [DGFullSubcategory.restrict_dgMap, CochainComplexDG.dgMap_shiftFunctor, mul_one,
    Int.negOnePow_one, Units.neg_smul, one_smul]

/-- The shift by `1` of `H⁰` moves a K-injective complex concentrated in degree `0` to
degree `-1`. -/
example (I : A)
    [CochainComplex.IsKInjective ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj I)] :
    (DGHomotopyCategory.underlying R
      ((CategoryTheory.shiftFunctor (DGHomotopyCategory R (KInjectiveDGCategory A)) (1 : ℤ)).obj
        (DGHomotopyCategory.of R ⟨(HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj I,
          ‹_›⟩))).obj ≅
      (HomologicalComplex.single A (ComplexShape.up ℤ) (-1)).obj I :=
  ((CochainComplex.singleFunctors A).shiftIso 1 (-1) 0 (by norm_num)).app I

end KInjectiveDGCategory

end TauCeti
