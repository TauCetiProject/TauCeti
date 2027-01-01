/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

/-!
# Sheaves of modules as sheaves of modules over a ring of global scalars

Let `A` be a sheaf of rings on a site with a terminal object `T`, and let `f : k → A(T)` be a
homomorphism from a ring `k` to the global sections of `A`, for instance the structure morphism of a
space over `k`. A sheaf of `A`-modules is then a sheaf with values in `k`-modules:
`r ∈ k` acts on the sections over `U` through the restriction of `f r` to `U`. This file defines the
resulting functor `TauCeti.SheafOfModules.restrictToGlobalScalars` from sheaves of `A`-modules to
sheaves of `k`-modules and shows that it preserves short exact sequences. It does not change the
underlying sheaf of abelian groups, so it makes `k`-linear the cohomology of sheaves of `A`-modules.

For `A` the sheaf of locally constant `k`-valued functions and `f` the inclusion of the constants
this is `SheafOfModules.restrictToConstantsFunctor`.

## Main definitions

* `TauCeti.SheafOfModules.restrictToGlobalScalars`: the functor to sheaves of `k`-modules.

## Main results

* `TauCeti.SheafOfModules.restrictToGlobalScalars_smul`: the action of `k` on sections.
* `TauCeti.SheafOfModules.shortExact_map_restrictToGlobalScalars`: the functor preserves short exact
  sequences.
-/

public section

open CategoryTheory Limits Opposite

universe v

namespace TauCeti.SheafOfModules

noncomputable section

variable {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J RingCat.{v}}
  {T : C} (hT : IsTerminal T) {k : Type v} [Ring k] (f : k →+* A.obj.obj (op T))

/-- Sheaves of `A`-modules as sheaves of `k`-modules, for a homomorphism `f` from `k` to the global
sections of `A`: the forgetful functor to sheaves of modules over the ring of global sections,
followed by restriction of scalars along `f`. -/
-- Exposed, so that the sections over `U` are by definition those of the sheaf of `A`-modules.
@[expose]
def restrictToGlobalScalars :
    _root_.SheafOfModules.{v} A ⥤ Sheaf J (ModuleCat.{v} k) :=
  _root_.SheafOfModules.forgetToSheafModuleCat _ (op T) (initialOpOfTerminal hT) ⋙
    sheafCompose J (ModuleCat.restrictScalars.{v} f)

/-- `restrictToGlobalScalars` does not change a morphism of sheaves of modules on sections. -/
theorem restrictToGlobalScalars_map_hom_app_apply {M N : _root_.SheafOfModules.{v} A}
    (g : M ⟶ N) (U : Cᵒᵖ) (m : M.val.obj U) :
    ((restrictToGlobalScalars hT f).map g).hom.app U m = g.val.app U m :=
  (rfl)

/-- An element `r` of `k` acts on the sections over `U` through the restriction of `f r` to `U`. -/
theorem restrictToGlobalScalars_smul (M : _root_.SheafOfModules.{v} A) (U : Cᵒᵖ)
    (r : k) (m : M.val.obj U) :
    @HSMul.hSMul k (((restrictToGlobalScalars hT f).obj M).obj.obj U) _ _ r m =
      @HSMul.hSMul (A.obj.obj U) (M.val.obj U) _ _ (A.obj.map (hT.from U.unop).op (f r)) m :=
  (rfl)

/-- `restrictToGlobalScalars` is additive. -/
instance additive_restrictToGlobalScalars : (restrictToGlobalScalars hT f).Additive where
  map_add := rfl

/-- The underlying sheaf of abelian groups is unchanged. -/
theorem sheafCompose_forget₂_obj_restrictToGlobalScalars_obj
    (M : _root_.SheafOfModules.{v} A) :
    (sheafCompose J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})).obj
        ((restrictToGlobalScalars hT f).obj M) = (_root_.SheafOfModules.toSheaf _).obj M :=
  (rfl)

/-- Regarding sheaves of `A`-modules as sheaves of `k`-modules preserves short exact sequences. -/
theorem shortExact_map_restrictToGlobalScalars [HasSheafify J AddCommGrpCat.{v}]
    {S : ShortComplex (_root_.SheafOfModules.{v} A)} (hS : S.ShortExact) :
    (S.map (restrictToGlobalScalars hT f)).ShortExact := by
  let G := sheafCompose J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})
  have h : ((S.map (restrictToGlobalScalars hT f)).map G).ShortExact := shortExact_map_toSheaf hS
  exact
    -- `G` is faithful, preserves homology, and reflects monomorphisms and epimorphisms
    { exact := (ShortComplex.exact_map_iff_of_faithful _ G).mp h.exact
      mono_f := G.mono_of_mono_map h.mono_f
      epi_g := G.epi_of_epi_map h.epi_g }

end

end TauCeti.SheafOfModules
