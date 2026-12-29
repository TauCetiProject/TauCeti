/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.CategoryTheory.Subobject.FullSubcategory
import TauCeti.Algebra.Category.ModuleCat.Subobject

/-!
# Finitely generated submodules as subobjects in `FGModuleCat`

Over any ring `R`, the subobjects of a finitely generated module `M` in `FGModuleCat R` are the
finitely generated submodules of `M` (`FGModuleCat.subobjectModule`). As for Mathlib's
`ModuleCat.subobjectModule`, a subobject goes to the range of its arrow, and the subobject
represented by a monomorphism to the range of that map. Over a ring that is not left Noetherian,
these can be fewer than the subobjects of `M` in `ModuleCat R`.
-/

public section

open CategoryTheory

universe u v

namespace FGModuleCat

variable {R : Type v} [Ring R] (M : FGModuleCat.{u} R)

/-- **The subobjects of `M` in `FGModuleCat R` are the finitely generated submodules of `M`**: a
subobject corresponds to the range of its arrow. This is `ModuleCat.subobjectModule` for finitely
generated modules. -/
noncomputable def subobjectModule : Subobject M ≃o {N : Submodule R M // N.FG} :=
  let e : Subobject M ↪o Submodule R M :=
    ((ModuleCat.isFG R).subobjectOrderEmbedding M).trans
      (ModuleCat.subobjectModule M.obj).toOrderEmbedding
  have he {N : FGModuleCat.{u} R} (f : N ⟶ M) [Mono f] :
      e (Subobject.mk f) = LinearMap.range f.hom.hom := by
    simp [e, ModuleCat.subobjectModule_mk]
  have hfg (S : Subobject M) : (e S).FG := by
    rw [← S.mk_arrow, he]
    exact Module.Finite.iff_fg.1 inferInstance
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun S ↦ ⟨e S, hfg S⟩) fun _ _ ↦ e.le_iff_le)
    fun N ↦
      let i : (⟨ModuleCat.of R N.val, Module.Finite.iff_fg.2 N.property⟩ : FGModuleCat.{u} R) ⟶ M :=
        ObjectProperty.homMk (ModuleCat.ofHom N.val.subtype)
      have : Mono i := (mono_iff_injective i).2 (by simp [i])
      ⟨Subobject.mk i, Subtype.ext (by simp [he, i])⟩

/-- The submodule associated to a subobject `S` of `M` in `FGModuleCat R` is the one that
`ModuleCat.subobjectModule` associates to `S` seen in `ModuleCat R`. -/
theorem subobjectModule_def (S : Subobject M) :
    (M.subobjectModule S : Submodule R M) =
      ModuleCat.subobjectModule M.obj ((ModuleCat.isFG R).subobjectOrderEmbedding M S) :=
  (rfl)

/-- The submodule associated to the subobject represented by a monomorphism is the range of that
map. -/
@[simp]
theorem coe_subobjectModule_mk {N : FGModuleCat.{u} R} (f : N ⟶ M) [Mono f] :
    (M.subobjectModule (Subobject.mk f) : Submodule R M) = LinearMap.range f.hom.hom := by
  simp [subobjectModule_def, ModuleCat.subobjectModule_mk]

/-- The submodule associated to a subobject is the range of its arrow. -/
theorem coe_subobjectModule_apply (S : Subobject M) :
    (M.subobjectModule S : Submodule R M) = LinearMap.range S.arrow.hom.hom := by
  rw [← coe_subobjectModule_mk, S.mk_arrow]

/-- The subobject associated to a finitely generated submodule is represented by its inclusion. -/
theorem subobjectModule_symm_apply (N : {N : Submodule R M // N.FG}) :
    haveI := Module.Finite.iff_fg.2 N.property
    haveI : Mono (ObjectProperty.homMk (ModuleCat.ofHom N.val.subtype) :
      FGModuleCat.of R N.val ⟶ M) := (mono_iff_injective _).2 N.val.injective_subtype
    M.subobjectModule.symm N = Subobject.mk
      (ObjectProperty.homMk (ModuleCat.ofHom N.val.subtype) : FGModuleCat.of R N.val ⟶ M) := by
  rw [OrderIso.symm_apply_eq]
  ext1
  simp

end FGModuleCat
