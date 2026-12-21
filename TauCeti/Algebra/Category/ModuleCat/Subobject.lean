/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Submodules as categorical subobjects

The order isomorphism `ModuleCat.subobjectModule` sends a subobject to the range of its arrow,
and its inverse represents a submodule by its subtype inclusion. We identify the underlying object
with the submodule and characterize factorization through its arrow by pointwise membership. For
submodules `A ≤ B`, the quotient of the subobject of `B` by the subobject of `A` is the subquotient
`B ⧸ A` (`ModuleCat.cokernelOfLESubobjectModuleSymmIso`).
Under this correspondence, the subobject represented by a monomorphism and the image subobject of a
linear map both correspond to the range of that map. Through any such identification of lattices,
an object is nonzero exactly when the module is nontrivial (`OrderIso.nontrivial_iff_not_isZero`).
-/

public section

open CategoryTheory Limits

universe v u

namespace ModuleCat

variable {R : Type u} [Ring R] (M : ModuleCat.{v} R)

/-- The submodule associated to a subobject is the range of its arrow. -/
theorem subobjectModule_apply (S : Subobject M) :
    M.subobjectModule S = LinearMap.range S.arrow.hom :=
  (rfl)

/-- Under the order isomorphism between subobjects and submodules of a module, the image subobject
of a linear map is its range. -/
@[simp]
theorem subobjectModule_imageSubobject {N : ModuleCat.{v} R} (f : N ⟶ M) :
    M.subobjectModule (imageSubobject f) = LinearMap.range f.hom := by
  rw [subobjectModule_apply]
  conv_rhs => rw [← imageSubobject_arrow_comp f, hom_comp,
    LinearMap.range_comp_of_range_eq_top _ (range_eq_top_of_epi _)]

/-- Under the order isomorphism between subobjects and submodules of a module, the subobject
represented by a monomorphism is its range. -/
theorem subobjectModule_mk {N : ModuleCat.{v} R} (f : N ⟶ M) [Mono f] :
    M.subobjectModule (Subobject.mk f) = LinearMap.range f.hom := by
  rw [subobjectModule_apply, ← Subobject.underlyingIso_hom_comp_eq_mk, hom_comp,
    LinearMap.range_comp_of_range_eq_top _ (range_eq_top_of_epi _)]

/-- Two linear maps into the same module have the same image subobject exactly when they have the
same range. -/
theorem imageSubobject_eq_iff_range_eq {N N' : ModuleCat.{v} R} (f : N ⟶ M) (f' : N' ⟶ M) :
    imageSubobject f = imageSubobject f' ↔ LinearMap.range f.hom = LinearMap.range f'.hom := by
  rw [← subobjectModule_imageSubobject, ← subobjectModule_imageSubobject,
    (subobjectModule M).injective.eq_iff]

variable (S : Submodule R M)

/-- The subobject associated to a submodule is represented by its subtype inclusion. -/
theorem subobjectModule_symm_apply :
    (M.subobjectModule).symm S = Subobject.mk (ofHom S.subtype) :=
  (rfl)

/-- The underlying object of the subobject associated to a submodule is isomorphic to
the submodule itself. -/
noncomputable def subobjectModuleSymmIso :
    ((M.subobjectModule).symm S : ModuleCat R) ≅ of R S :=
  Subobject.underlyingIso (ofHom S.subtype)

/-- Under the coordinate isomorphism, the subobject arrow is the subtype inclusion. -/
theorem subobjectModuleSymmIso_hom_comp_subtype :
    (M.subobjectModuleSymmIso S).hom ≫ ofHom S.subtype = ((M.subobjectModule).symm S).arrow :=
  Subobject.underlyingIso_hom_comp_eq_mk _

/-- A module morphism factors through the subobject of a submodule exactly when its
values lie in that submodule. -/
theorem subobjectModule_symm_factors_iff {N : ModuleCat.{v} R} (g : N ⟶ M) :
    ((M.subobjectModule).symm S).Factors g ↔ ∀ x, g x ∈ S := by
  rw [M.subobjectModule_symm_apply, Subobject.mk_factors_iff]
  -- Spell out the representative's source so that the morphism rewrites apply.
  change (∃ h : N ⟶ of R S, h ≫ ofHom S.subtype = g) ↔ _
  constructor
  · rintro ⟨h, hh⟩ x
    rw [← hh, comp_apply, ofHom_apply, Submodule.subtype_apply]
    exact (h x).property
  · intro hg
    exact ⟨ofHom (g.hom.codRestrict S hg), by
      rw [← ofHom_comp, LinearMap.subtype_comp_codRestrict, ofHom_hom]⟩

variable {M} {A B : Submodule R M} (h : A ≤ B)

/-- For submodules `A ≤ B` of `M`, the isomorphisms `subobjectModuleSymmIso` carry the inclusion of
the subobject of `A` into the subobject of `B` to the inclusion `Submodule.inclusion h`. -/
@[reassoc]
lemma ofLE_subobjectModuleSymmIso_hom :
    Subobject.ofLE (M.subobjectModule.symm A) (M.subobjectModule.symm B)
        (M.subobjectModule.symm.monotone h) ≫ (M.subobjectModuleSymmIso B).hom =
      (M.subobjectModuleSymmIso A).hom ≫ ofHom (Submodule.inclusion h) := by
  rw [← cancel_mono (ofHom B.subtype), Category.assoc, subobjectModuleSymmIso_hom_comp_subtype,
    Subobject.ofLE_arrow, Category.assoc, ← ofHom_comp, Submodule.subtype_comp_inclusion,
    subobjectModuleSymmIso_hom_comp_subtype]

/-- For submodules `A ≤ B` of `M`, the quotient of the subobject of `B` by that of `A` is the
subquotient `B ⧸ A`: the cokernel of the inclusion of the subobject of `A` into the subobject of
`B` is isomorphic to `B ⧸ A.comap B.subtype`. -/
noncomputable def cokernelOfLESubobjectModuleSymmIso :
    cokernel (Subobject.ofLE (M.subobjectModule.symm A) (M.subobjectModule.symm B)
      (M.subobjectModule.symm.monotone h)) ≅ of R (B ⧸ A.comap B.subtype) :=
  cokernel.mapIso _ (ofHom (Submodule.inclusion h)) (M.subobjectModuleSymmIso A)
      (M.subobjectModuleSymmIso B) (ofLE_subobjectModuleSymmIso_hom h) ≪≫
    cokernelIsoRangeQuotient _ ≪≫
    (Submodule.quotEquivOfEq _ _ (Submodule.range_inclusion A B h)).toModuleIso

/-- The defining formula for `ModuleCat.cokernelOfLESubobjectModuleSymmIso`: the isomorphism of
cokernels induced by `subobjectModuleSymmIso`, followed by the description of a cokernel of modules
as a quotient by the range. -/
theorem cokernelOfLESubobjectModuleSymmIso_def :
    cokernelOfLESubobjectModuleSymmIso h =
      cokernel.mapIso _ (ofHom (Submodule.inclusion h)) (M.subobjectModuleSymmIso A)
          (M.subobjectModuleSymmIso B) (ofLE_subobjectModuleSymmIso_hom h) ≪≫
        cokernelIsoRangeQuotient _ ≪≫
        (Submodule.quotEquivOfEq _ _ (Submodule.range_inclusion A B h)).toModuleIso :=
  (rfl)

/-- The isomorphism `ModuleCat.cokernelOfLESubobjectModuleSymmIso` is induced by the projection
of `B` onto `B ⧸ A.comap B.subtype`. -/
@[reassoc (attr := simp)]
lemma π_cokernelOfLESubobjectModuleSymmIso_hom :
    cokernel.π _ ≫ (cokernelOfLESubobjectModuleSymmIso h).hom =
      (M.subobjectModuleSymmIso B).hom ≫ ofHom (A.comap B.subtype).mkQ := by
  simp only [cokernelOfLESubobjectModuleSymmIso_def, Iso.trans_hom, cokernel.mapIso_hom,
    cokernel.π_desc_assoc, Category.assoc]
  rw [← Category.assoc (cokernel.π _), cokernel_π_cokernelIsoRangeQuotient_hom]
  ext x
  simp

end ModuleCat

/-- An object is nonzero exactly when a module whose submodule lattice is its subobject lattice is
nontrivial. -/
theorem OrderIso.nontrivial_iff_not_isZero {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] {X : C} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (φ : Subobject X ≃o Submodule R M) : Nontrivial M ↔ ¬ IsZero X := by
  rw [← Submodule.nontrivial_iff R]
  refine ⟨fun _ hX ↦ ?_, fun hX ↦
    have := Subobject.nontrivial_of_not_isZero hX
    φ.symm.toEquiv.nontrivial⟩
  have := Subobject.subsingleton_of_isZero hX
  exact not_subsingleton (Submodule R M) φ.symm.toEquiv.subsingleton
