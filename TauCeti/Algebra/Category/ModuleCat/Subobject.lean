/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Category.GaloisConnection
import TauCeti.CategoryTheory.Subobject.Pullback

/-!
# Submodules as categorical subobjects

The order isomorphism `ModuleCat.subobjectModule` sends a subobject to the range of its arrow,
and its inverse represents a submodule by its subtype inclusion. We identify the underlying object
with the submodule and characterize factorization through its arrow by pointwise membership.
Under this correspondence, the subobject represented by a monomorphism and the image subobject of a
linear map both correspond to the range of that map, and images, inverse images and kernels
correspond to `Submodule.map`, `Submodule.comap` and `LinearMap.ker`. Through any such
identification of lattices, an object is nonzero exactly when the module is nontrivial
(`OrderIso.nontrivial_iff_not_isZero`).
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

variable {M} in
/-- Images of subobjects along a linear map are images of submodules. -/
@[simp]
theorem subobjectModule_exists {N : ModuleCat.{v} R} (f : M ⟶ N) (S : Subobject M) :
    N.subobjectModule ((Subobject.exists f).obj S) = (M.subobjectModule S).map f.hom := by
  rw [Subobject.exists_eq_imageSubobject, subobjectModule_imageSubobject, hom_comp,
    LinearMap.range_comp, subobjectModule_apply]

variable {M} in
/-- Inverse images of subobjects along a linear map are inverse images of submodules. -/
@[simp]
theorem subobjectModule_pullback {N : ModuleCat.{v} R} (f : M ⟶ N) (S : Subobject N) :
    M.subobjectModule ((Subobject.pullback f).obj S) = (N.subobjectModule S).comap f.hom := by
  refine eq_of_forall_le_iff fun T ↦ ?_
  obtain ⟨T, rfl⟩ := M.subobjectModule.surjective T
  rw [M.subobjectModule.le_iff_le, ← (Subobject.existsPullbackAdj f).gc T S,
    ← N.subobjectModule.le_iff_le, subobjectModule_exists, Submodule.map_le_iff_le_comap]

variable {M} in
/-- The kernel subobject of a linear map is its kernel. -/
@[simp]
theorem subobjectModule_kernelSubobject {N : ModuleCat.{v} R} (f : M ⟶ N) :
    M.subobjectModule (kernelSubobject f) = LinearMap.ker f.hom := by
  rw [← Subobject.pullback_bot, subobjectModule_pullback, map_bot, Submodule.comap_bot]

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
