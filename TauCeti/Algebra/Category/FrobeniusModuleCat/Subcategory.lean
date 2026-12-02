/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.FreeFinite
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
public import TauCeti.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Full subcategories of linearized Frobenius modules

Let `S` be a commutative ring with an endomorphism `σ : S →+* S`. This file defines the three
standard full subcategories of `TauCeti.FrobeniusModuleCat σ` determined by properties of the
underlying `S`-module:

* `TauCeti.FrobeniusModuleCat.isFG σ`: finitely generated linearized Frobenius modules;
* `TauCeti.FrobeniusModuleCat.isFiniteProjective σ`: finite projective linearized Frobenius
  modules;
* `TauCeti.FrobeniusModuleCat.isFiniteFree σ`: finite free linearized Frobenius modules.

Over a local ring the finite projective and finite free subcategories coincide. Over a field all
three coincide. Each contains the unit module `(S, σ)` and is
closed under tensor products, so each full subcategory inherits a symmetric monoidal structure from
`TauCeti.FrobeniusModuleCat σ` whose inclusion is symmetric monoidal. Moreover, the dual of a finite
projective (respectively finite free) linearized Frobenius module is again finite projective
(respectively finite free), making both `(isFiniteProjective σ).FullSubcategory` and
`(isFiniteFree σ).FullSubcategory` rigid symmetric monoidal categories.

The forgetful functors to the corresponding subcategories of `ModuleCat S`
(`TauCeti.FrobeniusModuleCat.forgetFG` and `TauCeti.FrobeniusModuleCat.forgetFiniteProjective`)
are faithful and reflect isomorphisms, and `forgetFiniteProjective` is braided monoidal.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.FrobeniusModuleCat

section Properties

variable {S : Type u} [CommRing S] (σ : S →+* S)

/-- The property of a linearized Frobenius module having a finitely generated underlying module. -/
def isFG : ObjectProperty (FrobeniusModuleCat σ) :=
  fun M ↦ Module.Finite S M.carrier

/-- The property of a linearized Frobenius module having a finite projective underlying module. -/
def isFiniteProjective : ObjectProperty (FrobeniusModuleCat σ) :=
  fun M ↦ Module.Finite S M.carrier ∧ Module.Projective S M.carrier

/-- The property of a linearized Frobenius module having a finite free underlying module. -/
def isFiniteFree : ObjectProperty (FrobeniusModuleCat σ) :=
  fun M ↦ Module.Finite S M.carrier ∧ Module.Free S M.carrier

variable {σ}

@[simp] theorem isFG_iff {M : FrobeniusModuleCat σ} :
    isFG σ M ↔ Module.Finite S M.carrier := Iff.rfl

@[simp] theorem isFiniteProjective_iff {M : FrobeniusModuleCat σ} :
    isFiniteProjective σ M ↔ Module.Finite S M.carrier ∧ Module.Projective S M.carrier := Iff.rfl

@[simp] theorem isFiniteFree_iff {M : FrobeniusModuleCat σ} :
    isFiniteFree σ M ↔ Module.Finite S M.carrier ∧ Module.Free S M.carrier := Iff.rfl

variable (σ) in
/-- `isFG` is the inverse image of `ModuleCat.isFG` along the forgetful functor. -/
theorem isFG_eq_inverseImage :
    isFG σ = (ModuleCat.isFG S).inverseImage (forget σ) := by
  ext M
  exact (ModuleCat.isFG_iff M.carrier).symm

variable (σ) in
/-- `isFiniteProjective` is the inverse image of `finiteProjectiveModules` along the forgetful
functor. -/
theorem isFiniteProjective_eq_inverseImage :
    isFiniteProjective σ = (finiteProjectiveModules S).inverseImage (forget σ) := by
  ext M
  exact (finiteProjectiveModules_iff).symm

variable (σ) in
/-- Finite freeness is the inverse image of the corresponding module property under `forget σ`. -/
theorem isFiniteFree_eq_inverseImage :
    isFiniteFree σ = (isFreeFiniteModule S).inverseImage (forget σ) := by
  ext M
  exact and_comm.trans (isFreeFiniteModule_iff (M := M.carrier)).symm

instance (M : (isFG σ).FullSubcategory) : Module.Finite S M.obj.carrier :=
  isFG_iff.mp M.property

instance (M : (isFiniteProjective σ).FullSubcategory) : Module.Finite S M.obj.carrier :=
  (isFiniteProjective_iff.mp M.property).1

instance (M : (isFiniteProjective σ).FullSubcategory) : Module.Projective S M.obj.carrier :=
  (isFiniteProjective_iff.mp M.property).2

instance (M : (isFiniteFree σ).FullSubcategory) : Module.Finite S M.obj.carrier :=
  (isFiniteFree_iff.mp M.property).1

instance (M : (isFiniteFree σ).FullSubcategory) : Module.Free S M.obj.carrier :=
  (isFiniteFree_iff.mp M.property).2

instance : (isFG σ).IsStableUnderRetracts where
  of_retract {M N} h hN := by
    rw [isFG_eq_inverseImage] at hN ⊢
    exact (ModuleCat.isFG S).prop_of_retract (h.map (forget σ)) hN

instance : (isFiniteProjective σ).IsStableUnderRetracts where
  of_retract {M N} h hN := by
    rw [isFiniteProjective_eq_inverseImage] at hN ⊢
    exact (finiteProjectiveModules S).prop_of_retract (h.map (forget σ)) hN

instance : (isFiniteFree σ).IsClosedUnderIsomorphisms := by
  rw [isFiniteFree_eq_inverseImage]
  infer_instance

variable (σ) in
/-- Every finite free linearized Frobenius module is finite projective. -/
theorem isFiniteFree_le_isFiniteProjective : isFiniteFree σ ≤ isFiniteProjective σ := by
  intro M hM
  have : Module.Free S M.carrier := (isFiniteFree_iff.mp hM).2
  exact isFiniteProjective_iff.mpr ⟨(isFiniteFree_iff.mp hM).1, Module.Projective.of_free⟩

variable (σ) in
/-- Every finite projective linearized Frobenius module is finite. -/
theorem isFiniteProjective_le_isFG : isFiniteProjective σ ≤ isFG σ :=
  fun _ hM ↦ isFG_iff.mpr (isFiniteProjective_iff.mp hM).1

variable (σ) in
/-- Every finite free linearized Frobenius module is finite. -/
theorem isFiniteFree_le_isFG : isFiniteFree σ ≤ isFG σ :=
  (isFiniteFree_le_isFiniteProjective σ).trans (isFiniteProjective_le_isFG σ)

variable (σ) in
/-- Over a local ring, finite projective linearized Frobenius modules are finite free. -/
theorem isFiniteProjective_eq_isFiniteFree [IsLocalRing S] :
    isFiniteProjective σ = isFiniteFree σ :=
  le_antisymm (fun M hM ↦ by
    obtain ⟨hfin, hproj⟩ := isFiniteProjective_iff.mp hM
    exact isFiniteFree_iff.mpr ⟨hfin, Module.free_of_flat_of_isLocalRing⟩)
    (isFiniteFree_le_isFiniteProjective σ)

section Field

variable {K : Type u} [Field K] (σK : K →+* K)

/-- Over a field, every finite linearized Frobenius module is finite projective. -/
theorem isFG_eq_isFiniteProjective : isFG σK = isFiniteProjective σK := by
  ext M
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

/-- Over a field, every finite linearized Frobenius module is finite free. -/
theorem isFG_eq_isFiniteFree : isFG σK = isFiniteFree σK :=
  (isFG_eq_isFiniteProjective σK).trans (isFiniteProjective_eq_isFiniteFree σK)

end Field

end Properties

section Monoidal

variable {S : Type u} [CommRing S] (σ : S →+* S)

-- The forgetful functor sends the unit and tensor products to their underlying module objects.
private theorem isMonoidal_inverseImage_forget (P : ObjectProperty (ModuleCat S)) [P.IsMonoidal] :
    (P.inverseImage (forget σ)).IsMonoidal where
  prop_unit := P.prop_unit
  prop_tensor M N hM hN := ObjectProperty.prop_tensor (P₁ := P) (P₂ := P) (Q := P)
    (X₁ := M.carrier) (X₂ := N.carrier) hM hN

instance isMonoidal_isFG : (isFG σ).IsMonoidal := by
  rw [isFG_eq_inverseImage]
  exact isMonoidal_inverseImage_forget σ _

instance isMonoidal_isFiniteProjective : (isFiniteProjective σ).IsMonoidal := by
  rw [isFiniteProjective_eq_inverseImage]
  exact isMonoidal_inverseImage_forget σ _

instance isMonoidal_isFiniteFree : (isFiniteFree σ).IsMonoidal := by
  rw [isFiniteFree_eq_inverseImage]
  exact isMonoidal_inverseImage_forget σ _

end Monoidal

section Dual

variable {S : Type u} [CommRing S] {σ : S →+* S}

/-- The dual of a finite projective linearized Frobenius module is finite projective. -/
theorem isFiniteProjective_dual (M : FrobeniusModuleCat σ)
    [Module.Finite S M.carrier] [Module.Projective S M.carrier] :
    isFiniteProjective σ M.dual :=
  isFiniteProjective_iff.mpr ⟨Module.dual_finite, Module.dual_projective⟩

/-- The dual of a finite free linearized Frobenius module is finite free. -/
theorem isFiniteFree_dual (M : FrobeniusModuleCat σ)
    [Module.Finite S M.carrier] [Module.Free S M.carrier] :
    isFiniteFree σ M.dual :=
  isFiniteFree_iff.mpr ⟨Module.dual_finite, Module.dual_free⟩

namespace FiniteProjective

/-- The dual of a finite projective linearized Frobenius module inside the finite projective
subcategory. -/
noncomputable abbrev dual (M : (isFiniteProjective σ).FullSubcategory) :
    (isFiniteProjective σ).FullSubcategory :=
  ⟨M.obj.dual, isFiniteProjective_dual M.obj⟩

/-- The underlying linearized Frobenius module of `dual M` is `M.obj.dual`. -/
@[simp] theorem dual_obj (M : (isFiniteProjective σ).FullSubcategory) :
    (dual M).obj = M.obj.dual := (rfl)

noncomputable instance : RightRigidCategory (isFiniteProjective σ).FullSubcategory where
  rightDual M :=
    { rightDual := dual M
      exact := ObjectProperty.exactPairingFullSubcategory M (dual M) }

/-- The finite projective subcategory of linearized Frobenius modules is rigid. -/
noncomputable instance : RigidCategory (isFiniteProjective σ).FullSubcategory :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The chosen right dual in the finite projective subcategory is `dual M`. -/
@[simp] theorem rightDual_eq (M : (isFiniteProjective σ).FullSubcategory) :
    Mᘁ = dual M := (rfl)

/-- The chosen left dual in the finite projective subcategory is `dual M`. -/
@[simp] theorem leftDual_eq (M : (isFiniteProjective σ).FullSubcategory) :
    (ᘁM : (isFiniteProjective σ).FullSubcategory) = dual M := (rfl)

/-- The evaluation of the dual in the finite projective subcategory is the evaluation in
`TauCeti.FrobeniusModuleCat σ`. -/
theorem evaluation_hom (M : (isFiniteProjective σ).FullSubcategory) :
    (ε_ M Mᘁ).hom = ε_ M.obj M.obj.dual :=
  ObjectProperty.exactPairingFullSubcategory_evaluation_hom M (dual M)

/-- The coevaluation of the dual in the finite projective subcategory is the coevaluation in
`TauCeti.FrobeniusModuleCat σ`. -/
theorem coevaluation_hom (M : (isFiniteProjective σ).FullSubcategory) :
    (η_ M Mᘁ).hom = η_ M.obj M.obj.dual :=
  ObjectProperty.exactPairingFullSubcategory_coevaluation_hom M (dual M)

end FiniteProjective

namespace FiniteFree

/-- The dual of a finite free linearized Frobenius module inside the finite free subcategory. -/
noncomputable abbrev dual (M : (isFiniteFree σ).FullSubcategory) :
    (isFiniteFree σ).FullSubcategory :=
  ⟨M.obj.dual, isFiniteFree_dual M.obj⟩

/-- The underlying linearized Frobenius module of `dual M` is `M.obj.dual`. -/
@[simp] theorem dual_obj (M : (isFiniteFree σ).FullSubcategory) :
    (dual M).obj = M.obj.dual := (rfl)

noncomputable instance : RightRigidCategory (isFiniteFree σ).FullSubcategory where
  rightDual M :=
    { rightDual := dual M
      exact := ObjectProperty.exactPairingFullSubcategory M (dual M) }

/-- The finite free subcategory of linearized Frobenius modules is rigid. -/
noncomputable instance : RigidCategory (isFiniteFree σ).FullSubcategory :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The chosen right dual in the finite free subcategory is `dual M`. -/
@[simp] theorem rightDual_eq (M : (isFiniteFree σ).FullSubcategory) :
    Mᘁ = dual M := (rfl)

/-- The chosen left dual in the finite free subcategory is `dual M`. -/
@[simp] theorem leftDual_eq (M : (isFiniteFree σ).FullSubcategory) :
    (ᘁM : (isFiniteFree σ).FullSubcategory) = dual M := (rfl)

/-- The evaluation of the dual in the finite free subcategory is the evaluation in
`TauCeti.FrobeniusModuleCat σ`. -/
theorem evaluation_hom (M : (isFiniteFree σ).FullSubcategory) :
    (ε_ M Mᘁ).hom = ε_ M.obj M.obj.dual :=
  ObjectProperty.exactPairingFullSubcategory_evaluation_hom M (dual M)

/-- The coevaluation of the dual in the finite free subcategory is the coevaluation in
`TauCeti.FrobeniusModuleCat σ`. -/
theorem coevaluation_hom (M : (isFiniteFree σ).FullSubcategory) :
    (η_ M Mᘁ).hom = η_ M.obj M.obj.dual :=
  ObjectProperty.exactPairingFullSubcategory_coevaluation_hom M (dual M)

end FiniteFree

end Dual

section Forget

variable {S : Type u} [CommRing S] (σ : S →+* S)

/-- The forgetful functor from finite linearized Frobenius modules to finitely generated
`S`-modules. -/
noncomputable abbrev forgetFG :
    (isFG σ).FullSubcategory ⥤ (ModuleCat.isFG S).FullSubcategory :=
  (ModuleCat.isFG S).lift ((isFG σ).ι ⋙ forget σ) fun M ↦
    (ModuleCat.isFG_iff _).mpr (isFG_iff.mp M.property)

/-- The forgetful functor from finite projective linearized Frobenius modules to finite projective
`S`-modules. It is braided monoidal, faithful and reflects isomorphisms. -/
noncomputable abbrev forgetFiniteProjective :
    (isFiniteProjective σ).FullSubcategory ⥤ (finiteProjectiveModules S).FullSubcategory :=
  (finiteProjectiveModules S).lift ((isFiniteProjective σ).ι ⋙ forget σ) fun M ↦
    finiteProjectiveModules_iff.mpr (isFiniteProjective_iff.mp M.property)

instance : (forgetFG σ).ReflectsIsomorphisms := by
  have : (forgetFG σ ⋙ (ModuleCat.isFG S).ι).ReflectsIsomorphisms :=
    inferInstanceAs ((isFG σ).ι ⋙ forget σ).ReflectsIsomorphisms
  exact reflectsIsomorphisms_of_comp _ (ModuleCat.isFG S).ι

instance : (forgetFiniteProjective σ).ReflectsIsomorphisms := by
  have : (forgetFiniteProjective σ ⋙ (finiteProjectiveModules S).ι).ReflectsIsomorphisms :=
    inferInstanceAs ((isFiniteProjective σ).ι ⋙ forget σ).ReflectsIsomorphisms
  exact reflectsIsomorphisms_of_comp _ (finiteProjectiveModules S).ι

end Forget

end TauCeti.FrobeniusModuleCat
