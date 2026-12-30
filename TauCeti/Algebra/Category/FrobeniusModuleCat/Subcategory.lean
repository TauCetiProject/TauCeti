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

instance (M : (isFiniteFree σ).FullSubcategory) : Module.Free S M.obj.carrier :=
  (isFiniteFree_iff.mp M.property).2

instance : (isFG σ).IsStableUnderRetracts := by
  rw [isFG_eq_inverseImage]
  infer_instance

instance : (isFiniteProjective σ).IsStableUnderRetracts := by
  rw [isFiniteProjective_eq_inverseImage]
  infer_instance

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

/-- An object property holds only on finite projective linearized Frobenius modules and
is preserved by taking their duals. -/
class HasDuals (P : ObjectProperty (FrobeniusModuleCat σ)) : Prop where
  le_isFiniteProjective : P ≤ isFiniteProjective σ
  prop_dual (M : FrobeniusModuleCat σ) [Module.Finite S M.carrier]
    [Module.Projective S M.carrier] (hM : P M) : P M.dual

instance : HasDuals (isFiniteProjective σ) where
  le_isFiniteProjective := le_rfl
  prop_dual := by
    intro M _ _ _
    exact isFiniteProjective_dual M

instance : HasDuals (isFiniteFree σ) where
  le_isFiniteProjective := isFiniteFree_le_isFiniteProjective σ
  prop_dual := by
    intro M _ _ hM
    have : Module.Free S M.carrier := (isFiniteFree_iff.mp hM).2
    exact isFiniteFree_dual M

variable {P : ObjectProperty (FrobeniusModuleCat σ)} [HasDuals P]

instance (M : P.FullSubcategory) : Module.Finite S M.obj.carrier :=
  (isFiniteProjective_iff.mp (HasDuals.le_isFiniteProjective M.obj M.property)).1

instance (M : P.FullSubcategory) : Module.Projective S M.obj.carrier :=
  (isFiniteProjective_iff.mp (HasDuals.le_isFiniteProjective M.obj M.property)).2

end Dual

end TauCeti.FrobeniusModuleCat

namespace CategoryTheory.ObjectProperty.FullSubcategory

open TauCeti.FrobeniusModuleCat

variable {S : Type u} [CommRing S] {σ : S →+* S}
  {P : ObjectProperty (TauCeti.FrobeniusModuleCat σ)} [HasDuals P]

/-- The dual of a linearized Frobenius module in a full subcategory closed under duality. -/
noncomputable abbrev frobeniusDual (M : P.FullSubcategory) : P.FullSubcategory :=
  ⟨M.obj.dual, HasDuals.prop_dual M.obj M.property⟩

/-- The underlying object of the subcategory dual is the ambient Frobenius module dual. -/
@[simp] theorem frobeniusDual_obj (M : P.FullSubcategory) :
    M.frobeniusDual.obj = M.obj.dual := (rfl)

variable [P.IsMonoidal]

/-- A monoidal full subcategory of finite projective Frobenius modules closed under duals
is rigid, with duals induced from the ambient category. -/
noncomputable instance : RigidCategory P.FullSubcategory :=
  letI : RightRigidCategory P.FullSubcategory := {
    rightDual M :=
      { rightDual := M.frobeniusDual
        exact := ObjectProperty.exactPairingFullSubcategory M M.frobeniusDual } }
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The chosen right dual in the full subcategory is induced by the ambient dual. -/
@[simp] theorem rightDual_eq_frobeniusDual (M : P.FullSubcategory) :
    Mᘁ = M.frobeniusDual := (rfl)

/-- The chosen left dual in the full subcategory is induced by the ambient dual. -/
@[simp] theorem leftDual_eq_frobeniusDual (M : P.FullSubcategory) :
    (ᘁM : P.FullSubcategory) = M.frobeniusDual := (rfl)

/-- The evaluation for the induced right dual is the ambient evaluation. -/
theorem frobeniusDual_evaluation_hom (M : P.FullSubcategory) :
    (ε_ M Mᘁ).hom = ε_ M.obj M.obj.dual :=
  ObjectProperty.exactPairingFullSubcategory_evaluation_hom M M.frobeniusDual

/-- The coevaluation for the induced right dual is the ambient coevaluation. -/
theorem frobeniusDual_coevaluation_hom (M : P.FullSubcategory) :
    (η_ M Mᘁ).hom = η_ M.obj M.obj.dual :=
  ObjectProperty.exactPairingFullSubcategory_coevaluation_hom M M.frobeniusDual

/-- The right mate in the full subcategory forgets to the ambient Frobenius module mate. -/
theorem frobeniusDual_rightAdjointMate_hom {M N : P.FullSubcategory} (f : M ⟶ N) :
    (fᘁ).hom = (f.hom)ᘁ := by
  rw [TauCeti.rightAdjointMate_eq_rightMate, TauCeti.rightAdjointMate_eq_rightMate]
  exact ObjectProperty.rightMate_hom (X' := M.frobeniusDual) (Y' := N.frobeniusDual) f

/-- The categorical right mate acts on linear forms by precomposition. -/
@[simp] theorem rightAdjointMate_hom_hom_f {M N : P.FullSubcategory} (f : M ⟶ N) :
    (fᘁ).hom.hom.f = ModuleCat.ofHom f.hom.hom.f.hom.dualMap := by
  rw [frobeniusDual_rightAdjointMate_hom, rightAdjointMate_hom_f]

/-- The right mate of `f` sends a linear form `φ` on `N` to its precomposition with `f`. -/
-- Simplify the application before the bundled map, since the right dual carries its
-- module structure through the full subcategory.
@[simp↓] theorem rightAdjointMate_hom_hom_f_apply {M N : P.FullSubcategory} (f : M ⟶ N)
    (φ : Module.Dual S N.obj.carrier) :
    (fᘁ).hom.hom.f.hom φ = f.hom.hom.f.hom.dualMap φ := by
  rw [frobeniusDual_rightAdjointMate_hom, rightAdjointMate_hom_f_apply]

end CategoryTheory.ObjectProperty.FullSubcategory

namespace TauCeti.FrobeniusModuleCat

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

open Functor.LaxMonoidal Functor.OplaxMonoidal

@[simp↓] theorem forgetFiniteProjective_map_hom
    {M N : (isFiniteProjective σ).FullSubcategory} (f : M ⟶ N) :
    ((forgetFiniteProjective σ).map f).hom = f.hom.hom.f := (rfl)

@[simp↓] theorem forgetFiniteProjective_μ_hom (M N : (isFiniteProjective σ).FullSubcategory) :
    (μ (forgetFiniteProjective σ) M N).hom = 𝟙 (M.obj.carrier ⊗ N.obj.carrier) :=
  (ObjectProperty.lift_ι_comp_μ_hom _ _ (forget σ) _ M N).trans (forget_μ M.obj N.obj)

@[simp↓] theorem forgetFiniteProjective_δ_hom (M N : (isFiniteProjective σ).FullSubcategory) :
    (δ (forgetFiniteProjective σ) M N).hom = 𝟙 (M.obj.carrier ⊗ N.obj.carrier) :=
  (ObjectProperty.lift_ι_comp_δ_hom _ _ (forget σ) _ M N).trans (forget_δ M.obj N.obj)

@[simp↓] theorem forgetFiniteProjective_ε_hom :
    (ε (forgetFiniteProjective σ)).hom = 𝟙 (𝟙_ (ModuleCat.{u} S)) :=
  (ObjectProperty.lift_ι_comp_ε_hom _ _ (forget σ) _).trans forget_ε

@[simp↓] theorem forgetFiniteProjective_η_hom :
    (η (forgetFiniteProjective σ)).hom = 𝟙 (𝟙_ (ModuleCat.{u} S)) :=
  (ObjectProperty.lift_ι_comp_η_hom _ _ (forget σ) _).trans forget_η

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
