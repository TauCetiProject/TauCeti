/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.Noetherian
import TauCeti.CategoryTheory.Subobject.FullSubcategory

/-!
# Noetherian modules as Noetherian objects of `FGModuleCat`

A finitely generated module `M` over a ring `R` is a Noetherian object of `FGModuleCat R` exactly
when it is a Noetherian module (`FGModuleCat.isNoetherianObject_iff`). The subobjects of `M` in
`FGModuleCat R` embed into those in `ModuleCat R`, which are the submodules of `M`; so they satisfy
the ascending chain condition if `M` is Noetherian. Conversely, the finitely generated submodules
of `M` embed into the subobjects of `M` in `FGModuleCat R`, and the ascending chain condition on
finitely generated submodules makes `M` Noetherian. In particular, over a left Noetherian ring every
object of `FGModuleCat R` is Noetherian. This is `ModuleCat.isNoetherianObject_iff` for finitely
generated modules.
-/

public section

namespace FGModuleCat

open CategoryTheory

universe u v

variable {R : Type v} [Ring R]

/-- **A Noetherian module is a Noetherian object of `FGModuleCat R`.** Over a left Noetherian ring,
this applies to every object of `FGModuleCat R`. -/
instance isNoetherianObject_of_isNoetherian (M : FGModuleCat.{u} R) [IsNoetherian R M] :
    IsNoetherianObject M :=
  have : IsNoetherianObject M.obj := ModuleCat.isNoetherianObject_of_isNoetherian M.obj
  (isNoetherianObject.is_iff M).2
    ((ModuleCat.isFG R).subobjectOrderEmbedding M).strictMono.wellFoundedGT

/-- A finitely generated `R`-module is a Noetherian object of `FGModuleCat R` exactly when it is a
Noetherian `R`-module. -/
@[simp]
theorem isNoetherianObject_iff (M : FGModuleCat.{u} R) :
    IsNoetherianObject M ↔ IsNoetherian R M := by
  refine ⟨fun h ↦ isNoetherian_iff_fg_wellFounded.2 ?_, fun _ ↦ inferInstance⟩
  have (N : {N : Submodule R M // N.FG}) : Module.Finite R N.val :=
    Module.Finite.iff_fg.2 N.property
  -- As a function, `ofHom g` is `g`, by unfolding `ofHom`.
  have (N : {N : Submodule R M // N.FG}) : Mono (ofHom N.val.subtype : of R N.val ⟶ M) :=
    (mono_iff_injective _).2 N.val.injective_subtype
  -- the finitely generated submodules embed into the subobjects
  let f (N : {N : Submodule R M // N.FG}) : Subobject M := Subobject.mk (ofHom N.val.subtype)
  suffices h : ∀ N N', f N ≤ f N' ↔ N ≤ N' from
    (OrderEmbedding.ofMapLEIff f h).strictMono.wellFoundedGT
  refine fun N N' ↦ ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have hx' : ((Subobject.ofMkLEMk _ _ h).hom.hom ⟨x, hx⟩ : N'.val).val = x :=
      congr($(Subobject.ofMkLEMk_comp h) ⟨x, hx⟩)
    rw [← hx']
    exact SetLike.coe_mem _
  · -- Both sides are the inclusion of `N` into `M`, by unfolding `ofHom`. The lemma `hom_hom_ofHom`
    -- does not rewrite here: it is about maps to `of R M`, and the target is `M`.
    exact Subobject.mk_le_mk_of_comm (ofHom (Submodule.inclusion h)) rfl

end FGModuleCat
