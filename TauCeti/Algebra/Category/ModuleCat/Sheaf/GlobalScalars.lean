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
sheaves of `k`-modules. It does not change the underlying sheaf of abelian groups, so it makes
`k`-linear the cohomology of sheaves of `A`-modules. In particular a short exact sequence of sheaves
of `A`-modules gives a sequence of sheaves of `k`-modules whose underlying sequence of abelian
sheaves is short exact, which is what the long exact cohomology sequence needs.

For `A` the sheaf of locally constant `k`-valued functions and `f` the inclusion of the constants
this is `SheafOfModules.restrictToConstantsFunctor`.

## Main definitions

* `TauCeti.SheafOfModules.restrictToGlobalScalars`: the functor to sheaves of `k`-modules.

## Main results

* `TauCeti.SheafOfModules.restrictToGlobalScalars_smul`: the action of `k` on sections.
* `TauCeti.SheafOfModules.restrictToGlobalScalars_comp_sheafCompose_forget₂`: the underlying sheaf
  of abelian groups does not change.
* `TauCeti.SheafOfModules.shortExact_map_restrictToGlobalScalars_map_forget₂_iff`: short exactness
  of the underlying sequence of abelian sheaves does not change.
* `TauCeti.SheafOfModules.preservesFiniteLimits_restrictToGlobalScalars`: the functor preserves
  finite limits.
-/

public section

open CategoryTheory Limits Opposite

universe w v v₁ u₁ u

namespace TauCeti.SheafOfModules

noncomputable section

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {A : Sheaf J RingCat.{u}}
  {T : C} (hT : IsTerminal T) {k : Type w} [Ring k] (f : k →+* A.obj.obj (op T))

/-- Sheaves of `A`-modules as sheaves of `k`-modules, for a homomorphism `f` from `k` to the global
sections of `A`: the sections are modules over the ring of global sections, as in
`SheafOfModules.forgetToSheafModuleCat`, and this restricts scalars along `f`. -/
-- Exposed, so that the sections over `U` are by definition those of the sheaf of `A`-modules. The
-- functor is not a composite with `sheafCompose J (ModuleCat.restrictScalars f)`, because this
-- needs that `ModuleCat.restrictScalars f` preserves sheaves, which depends on the universes.
@[expose]
def restrictToGlobalScalars :
    _root_.SheafOfModules.{v} A ⥤ Sheaf J (ModuleCat.{v} k) where
  obj M := ⟨(PresheafOfModules.forgetToPresheafModuleCat (op T)
      (initialOpOfTerminal hT)).obj M.val ⋙ ModuleCat.restrictScalars.{v} f,
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v}) M.isSheaf⟩
  map g := ⟨Functor.whiskerRight ((PresheafOfModules.forgetToPresheafModuleCat (op T)
    (initialOpOfTerminal hT)).map g.val) (ModuleCat.restrictScalars.{v} f)⟩

/-- `restrictToGlobalScalars` does not change a morphism of sheaves of modules on sections. -/
@[simp]
theorem restrictToGlobalScalars_map_hom_app_apply {M N : _root_.SheafOfModules.{v} A}
    (g : M ⟶ N) (U : Cᵒᵖ) (m : M.val.obj U) :
    ((restrictToGlobalScalars hT f).map g).hom.app U m = g.val.app U m :=
  (rfl)

/-- The restriction maps of `(restrictToGlobalScalars hT f).obj M` are those of `M`. -/
@[simp]
theorem restrictToGlobalScalars_obj_obj_map_apply (M : _root_.SheafOfModules.{v} A) {U V : Cᵒᵖ}
    (i : U ⟶ V) (m : M.val.obj U) :
    ((restrictToGlobalScalars hT f).obj M).obj.map i m = M.val.map i m :=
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

/-- `restrictToGlobalScalars` does not change the underlying sheaves of abelian groups. -/
theorem restrictToGlobalScalars_comp_sheafCompose_forget₂
    [J.HasSheafCompose (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})] :
    restrictToGlobalScalars hT f ⋙ sheafCompose J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v}) =
      _root_.SheafOfModules.toSheaf.{v} A :=
  (rfl)

/-- The underlying sheaf of abelian groups is unchanged. -/
theorem sheafCompose_forget₂_obj_restrictToGlobalScalars_obj
    [J.HasSheafCompose (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})]
    (M : _root_.SheafOfModules.{v} A) :
    (sheafCompose J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})).obj
        ((restrictToGlobalScalars hT f).obj M) = (_root_.SheafOfModules.toSheaf _).obj M :=
  Functor.congr_obj (restrictToGlobalScalars_comp_sheafCompose_forget₂ hT f) M

/-- The underlying morphism of sheaves of abelian groups is unchanged. -/
-- The two sides have the same type by `sheafCompose_forget₂_obj_restrictToGlobalScalars_obj`, which
-- holds by definition.
theorem sheafCompose_forget₂_map_restrictToGlobalScalars_map
    [J.HasSheafCompose (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})]
    {M N : _root_.SheafOfModules.{v} A} (g : M ⟶ N) :
    (sheafCompose J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})).map
        ((restrictToGlobalScalars hT f).map g) = (_root_.SheafOfModules.toSheaf _).map g :=
  (rfl)

/-- For a complex of sheaves of `A`-modules, the underlying sequence of abelian sheaves is short
exact if and only if that of the corresponding complex of sheaves of `k`-modules is. For a short
exact sequence of sheaves of `A`-modules both hold, by `SheafOfModules.shortExact_map_toSheaf`. -/
theorem shortExact_map_restrictToGlobalScalars_map_forget₂_iff
    [J.HasSheafCompose (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})]
    {S : ShortComplex (_root_.SheafOfModules.{v} A)} :
    ((S.map (restrictToGlobalScalars hT f)).map
      (sheafCompose J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v}))).ShortExact ↔
        (S.map (_root_.SheafOfModules.toSheaf.{v} A)).ShortExact :=
  ShortComplex.shortExact_iff_of_iso (S.mapNatIso
    (eqToIso (restrictToGlobalScalars_comp_sheafCompose_forget₂ hT f)))

/-- `restrictToGlobalScalars` preserves finite limits, for instance kernels. -/
instance preservesFiniteLimits_restrictToGlobalScalars
    [J.HasSheafCompose (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})] :
    PreservesFiniteLimits (restrictToGlobalScalars.{w, v} hT f) where
  preservesFiniteLimits K _ _ :=
    let G : Sheaf J (ModuleCat.{v} k) ⥤ Sheaf J AddCommGrpCat.{v} :=
      sheafCompose J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})
    have : PreservesLimitsOfShape K (restrictToGlobalScalars hT f ⋙ G) := by
      rw [restrictToGlobalScalars_comp_sheafCompose_forget₂]
      infer_instance
    have : ReflectsLimitsOfShape K G := reflectsLimitsOfShape_of_reflectsIsomorphisms
    preservesLimitsOfShape_of_reflects_of_preserves _ G

end

end TauCeti.SheafOfModules
