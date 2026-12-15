/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Submodule

/-!
# Factoring through and generating submodules of a sheaf of modules

Mathlib's `SheafOfModules.Submodule` packages a submodule of a sheaf of modules together with the
inclusion `N.ι` of the associated sheaf of modules. This file supplies the universal property of
that inclusion, lifting `PresheafOfModules.Submodule.lift` from the underlying presheaves: a
morphism whose sections all land in `N` factors through `N`, uniquely because `N.ι` is a
monomorphism.

It also constructs the smallest submodule of a sheaf of modules `M` containing a given submodule
`N` of the underlying presheaf of modules: its sections are those that lie locally in `N`, as for
Mathlib's `CategoryTheory.Subfunctor.sheafify`. This is how sums and products of local sections,
such as products of ideal sheaves, are turned into submodules of `M`. On a topological space the
sheafification is determined by its sections over the members of a basis.

## Main declarations

* `SheafOfModules.Submodule.lift`, the factorization itself, with `lift_ι` recording that it does
  factor the given morphism;
* `SheafOfModules.Submodule.isIso_lift`: the factorization is an isomorphism when the morphism is
  injective on sections with image exactly `N`;
* `SheafOfModules.Submodule.homOfLE`, the inclusion of one submodule of a sheaf of modules into a
  larger one;
* `SheafOfModules.Submodule.overIsoOfEq`, the identification over `V` of two submodules with the
  same sections over every object above `V`;
* `PresheafOfModules.Submodule.sheafify`, the submodule of sections lying locally in a submodule
  of the underlying presheaf, with `mem_sheafify_iff` and the Galois connection
  `SheafOfModules.Submodule.gc_sheafify`;
* `SheafOfModules.Submodule.sheafify_eq_of_isBasis` and `ext_of_isBasis`: on a topological space,
  agreement on the members of a basis of open sets determines a submodule, and `le_of_isBasis`:
  inclusion over the members of a basis gives inclusion.
-/

public section

universe v v₁ u₁ u

open CategoryTheory Opposite TopologicalSpace

namespace SheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M P : SheafOfModules.{v} R}

noncomputable section

/-- A morphism of sheaves of modules all of whose sections lie in a submodule `N` of the target
factors through the sheaf of modules attached to `N`. -/
def lift (N : M.Submodule) (φ : P ⟶ M)
    (hφ : ∀ (U : Cᵒᵖ) (s : P.val.obj U), φ.val.app U s ∈ N.toSubmodule.obj U) :
    P ⟶ N.toSheafOfModules :=
  ⟨N.toSubmodule.lift φ.val hφ⟩

/-- On sections, `N.lift φ hφ` followed by the inclusion of `N` is `φ`. -/
@[simp]
lemma lift_val_app_coe (N : M.Submodule) (φ : P ⟶ M)
    (hφ : ∀ (U : Cᵒᵖ) (s : P.val.obj U), φ.val.app U s ∈ N.toSubmodule.obj U)
    (U : Cᵒᵖ) (s : P.val.obj U) :
    ((N.lift φ hφ).val.app U s).val = φ.val.app U s :=
  N.toSubmodule.lift_app_coe φ.val hφ U s

/-- `N.lift φ hφ` factors `φ` through the inclusion `N.ι`. -/
@[reassoc (attr := simp)]
lemma lift_ι (N : M.Submodule) (φ : P ⟶ M)
    (hφ : ∀ (U : Cᵒᵖ) (s : P.val.obj U), φ.val.app U s ∈ N.toSubmodule.obj U) :
    N.lift φ hφ ≫ N.ι = φ :=
  Hom.ext (N.toSubmodule.lift_ι φ.val hφ)

/-- The factorization `N.lift φ hφ` is an isomorphism when `φ` is injective on sections and every
section of `N` is in the image of `φ`. -/
lemma isIso_lift (N : M.Submodule) (φ : P ⟶ M)
    (hφ : ∀ (U : Cᵒᵖ) (s : P.val.obj U), φ.val.app U s ∈ N.toSubmodule.obj U)
    (hinj : ∀ U : Cᵒᵖ, Function.Injective (φ.val.app U))
    (hsurj : ∀ U : Cᵒᵖ, ∀ s ∈ N.toSubmodule.obj U, ∃ t, φ.val.app U t = s) :
    IsIso (N.lift φ hφ) :=
  have : IsIso ((forget R).map (N.lift φ hφ)) := N.toSubmodule.isIso_lift φ.val hφ hinj hsurj
  isIso_of_reflects_iso _ (forget R)

/-- The inclusion of a submodule of a sheaf of modules into a larger one. -/
def homOfLE {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    N₁.toSheafOfModules ⟶ N₂.toSheafOfModules :=
  ⟨PresheafOfModules.Submodule.homOfLE (le_iff.mp h)⟩

/-- The inclusion `homOfLE h` is compatible with the inclusions into `M`. -/
@[reassoc (attr := simp)]
lemma homOfLE_ι {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    homOfLE h ≫ N₂.ι = N₁.ι :=
  (rfl)

/-- Two submodules of a sheaf of modules which have the same sections over every object above `V`
give isomorphic sheaves of modules over `V`, compatibly with their inclusions (`overIsoOfEq_hom_ι`,
`overIsoOfEq_inv_ι`). -/
def overIsoOfEq (N₁ N₂ : M.Submodule) (V : C)
    (h : ∀ (W : C) (_ : W ⟶ V), N₁.toSubmodule.obj (op W) = N₂.toSubmodule.obj (op W)) :
    N₁.toSheafOfModules.over V ≅ N₂.toSheafOfModules.over V :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk
      (fun W ↦
        letI := ((N₁.toSheafOfModules.over V).val.obj W).isModule
        letI := ((N₂.toSheafOfModules.over V).val.obj W).isModule
        LinearEquiv.toModuleIso
          (LinearEquiv.ofEq _ _ (h _ W.unop.hom)))
      (fun _ _ _ ↦ rfl)

/-- The inclusion of a submodule remains a monomorphism after restricting to an object. -/
instance instMonoιOver (N : M.Submodule) (V : C) : Mono (N.ι.over V) :=
  (forget _).mono_of_mono_map <| PresheafOfModules.mono_of_injective fun W s t h ↦ by
    -- `N.ι.over V` is the pushforward of `N.ι` along `Over.forget V` (`overFunctor`), so its
    -- sections over `W` are those of `N.ι` over `W.unop.left`.
    have hW (x) : ((forget _).map (N.ι.over V)).app W x = N.toSubmodule.ι.app (op W.unop.left) x :=
      PresheafOfModules.pushforward_map_app_apply (𝟙 _) N.toSubmodule.ι W x
    rw [hW, hW] at h
    exact PresheafOfModules.injective_of_mono N.toSubmodule.ι (op W.unop.left) h

/-- The isomorphism `overIsoOfEq` is compatible with the inclusions into `M`. -/
@[reassoc (attr := simp)]
lemma overIsoOfEq_hom_ι (N₁ N₂ : M.Submodule) (V : C)
    (h : ∀ (W : C) (_ : W ⟶ V), N₁.toSubmodule.obj (op W) = N₂.toSubmodule.obj (op W)) :
    (overIsoOfEq N₁ N₂ V h).hom ≫ N₂.ι.over V = N₁.ι.over V := by
  ext W s
  rfl

/-- The inverse of `overIsoOfEq` is compatible with the inclusions into `M`. -/
@[reassoc (attr := simp)]
lemma overIsoOfEq_inv_ι (N₁ N₂ : M.Submodule) (V : C)
    (h : ∀ (W : C) (_ : W ⟶ V), N₁.toSubmodule.obj (op W) = N₂.toSubmodule.obj (op W)) :
    (overIsoOfEq N₁ N₂ V h).inv ≫ N₁.ι.over V = N₂.ι.over V := by
  ext W s
  rfl

end

end SheafOfModules.Submodule

namespace SheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{v} R}

/-- The full submodule of a sheaf of modules has every section. -/
@[simp]
lemma toSubmodule_top : (⊤ : M.Submodule).toSubmodule = ⊤ := by
  rw [← sInf_empty, toSubmodule_sInf, Set.image_empty, sInf_empty]

/-- The zero submodule of a sheaf of modules has only zero sections. -/
@[simp]
lemma toSubmodule_bot : (⊥ : M.Submodule).toSubmodule = ⊥ := by
  -- the zero submodule of the underlying presheaf is local, since a locally zero section of the
  -- sheaf `M` is zero
  let Z : M.Submodule :=
    { toSubmodule := ⊥
      isSheaf := fun U s hs ↦ by
        refine (Submodule.mem_bot _).mpr (M.isSheaf.isSeparated _ _ hs s 0 fun V f hf ↦ ?_)
        rw [map_zero]
        exact (Submodule.mem_bot (R.obj.obj (op V))).mp hf }
  exact le_bot_iff.mp (le_iff.mp (bot_le (a := Z)))

end SheafOfModules.Submodule

namespace PresheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{v} R}

/-- The sheafification of a submodule `N` of the underlying presheaf of modules of a sheaf of
modules `M`: the submodule of `M` whose sections over `U` are those lying locally in `N`, that is,
whose restrictions lie in `N` along a covering sieve of `U`. It is the smallest submodule of `M`
containing `N` (`sheafify_le_iff`). -/
noncomputable def sheafify (N : M.val.Submodule) : M.Submodule where
  obj U :=
    { carrier := (N.toSubfunctor.sheafify J).obj U
      add_mem' {s t} hs ht := by
        refine J.superset_covering (fun V f hf ↦ ?_) (J.intersection_covering hs ht)
        simp only [Sieve.inter_apply, PresheafOfModules.Submodule.toSubfunctor_sieveOfSection_apply]
          at hf ⊢
        rw [map_add]
        exact add_mem hf.1 hf.2
      zero_mem' := by
        refine J.superset_covering (fun V f _ ↦ ?_) (J.top_mem _)
        simp only [PresheafOfModules.Submodule.toSubfunctor_sieveOfSection_apply, map_zero]
        exact zero_mem _
      smul_mem' r s hs := by
        refine J.superset_covering (fun V f hf ↦ ?_) hs
        simp only [PresheafOfModules.Submodule.toSubfunctor_sieveOfSection_apply] at hf ⊢
        rw [M.val.map_smul]
        exact (N.obj _).smul_mem _ hf }
  map f _ hs := (N.toSubfunctor.sheafify J).map f hs
  isSheaf U s hs := by
    -- a section lying locally in the sheafification lies locally in `N`, by transitivity of
    -- covering sieves
    refine J.transitive hs _ fun V f hf ↦ J.superset_covering (fun W g hg ↦ ?_) hf
    simp only [PresheafOfModules.Submodule.toSubfunctor_sieveOfSection_apply,
      Sieve.pullback_apply] at hg ⊢
    rwa [op_comp, PresheafOfModules.map_comp_apply]

variable (N : M.val.Submodule)

/-- A section lies in the sheafification of `N` exactly when it restricts into `N` along every
arrow of some covering sieve. -/
lemma mem_sheafify_iff {U : Cᵒᵖ} {s : M.val.obj U} :
    s ∈ (sheafify N).toSubmodule.obj U ↔
      ∃ S ∈ J U.unop, ∀ ⦃V : C⦄ (f : V ⟶ U.unop), S f → M.val.map f.op s ∈ N.obj (op V) :=
  ⟨fun h ↦ ⟨_, h, fun _ _ hf ↦ hf⟩,
    fun ⟨_, hS, hSN⟩ ↦ J.superset_covering (fun _ f hf ↦ hSN f hf) hS⟩

/-- Every section of `N` lies in its sheafification. -/
lemma le_sheafify : N ≤ (sheafify N).toSubmodule :=
  fun _ ↦ N.toSubfunctor.le_sheafify J _

/-- The sheafification of `N` is the smallest submodule of the sheaf of modules containing `N`. -/
lemma sheafify_le_iff {P : M.Submodule} : sheafify N ≤ P ↔ N ≤ P.toSubmodule :=
  ⟨fun h ↦ (le_sheafify N).trans (SheafOfModules.Submodule.le_iff.mp h),
    fun h ↦ SheafOfModules.Submodule.le_iff.mpr fun _ _ hs ↦
      P.isSheaf _ (J.superset_covering (fun _ _ hf ↦ h _ hf) hs)⟩

/-- Sheafification is monotone. -/
@[gcongr]
lemma sheafify_mono {N₁ N₂ : M.val.Submodule} (h : N₁ ≤ N₂) : N₁.sheafify ≤ N₂.sheafify :=
  (sheafify_le_iff N₁).mpr (h.trans (le_sheafify N₂))

end PresheafOfModules.Submodule

namespace SheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{v} R}

/-- Sheafification is left adjoint to forgetting that a submodule of a sheaf of modules is local. -/
lemma gc_sheafify :
    GaloisConnection (PresheafOfModules.Submodule.sheafify (M := M)) toSubmodule :=
  fun N _ ↦ N.sheafify_le_iff

/-- Sheafifying the underlying presheaf submodule of a submodule of a sheaf of modules gives it
back. -/
@[simp]
lemma sheafify_toSubmodule (P : M.Submodule) : P.toSubmodule.sheafify = P :=
  le_antisymm (P.toSubmodule.sheafify_le_iff.mpr le_rfl) (le_iff.mpr P.toSubmodule.le_sheafify)

end SheafOfModules.Submodule

namespace SheafOfModules.Submodule

variable {T : Type u₁} [TopologicalSpace T] {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {M : SheafOfModules.{v} R} {B : Set (Opens T)}

/-- On a topological space, a submodule `N` of the underlying presheaf of modules lies in a
submodule `P` of the sheaf of modules as soon as it does over the members of a basis. -/
lemma le_toSubmodule_of_isBasis (hB : Opens.IsBasis B) {N : M.val.Submodule} {P : M.Submodule}
    (h : ∀ V ∈ B, N.obj (op V) ≤ P.toSubmodule.obj (op V)) : N ≤ P.toSubmodule := by
  intro U s hs
  refine P.isSheaf s fun x hx ↦ ?_
  obtain ⟨V, hVB, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp hB hx
  exact ⟨V, CategoryTheory.homOfLE hVU, h V hVB (N.map _ hs), hxV⟩

/-- On a topological space, the sheafification of `N` is a submodule `P` of the sheaf of modules
as soon as `N` and `P` have the same sections over the members of a basis. -/
lemma sheafify_eq_of_isBasis (hB : Opens.IsBasis B) {N : M.val.Submodule} {P : M.Submodule}
    (h : ∀ V ∈ B, N.obj (op V) = P.toSubmodule.obj (op V)) : N.sheafify = P :=
  le_antisymm (N.sheafify_le_iff.mpr (le_toSubmodule_of_isBasis hB fun V hV ↦ (h V hV).le))
    (le_iff.mpr (le_toSubmodule_of_isBasis hB fun V hV ↦ (h V hV).ge.trans (N.le_sheafify _)))

/-- On a topological space, a submodule `P₁` of a sheaf of modules lies in `P₂` as soon as it does
over the members of a basis. -/
lemma le_of_isBasis (hB : Opens.IsBasis B) {P₁ P₂ : M.Submodule}
    (h : ∀ V ∈ B, P₁.toSubmodule.obj (op V) ≤ P₂.toSubmodule.obj (op V)) : P₁ ≤ P₂ :=
  le_iff.mpr (le_toSubmodule_of_isBasis hB h)

/-- On a topological space, two submodules of a sheaf of modules with the same sections over the
members of a basis are equal. -/
lemma ext_of_isBasis (hB : Opens.IsBasis B) {P₁ P₂ : M.Submodule}
    (h : ∀ V ∈ B, P₁.toSubmodule.obj (op V) = P₂.toSubmodule.obj (op V)) : P₁ = P₂ := by
  rw [← sheafify_toSubmodule P₁]
  exact sheafify_eq_of_isBasis hB h

end SheafOfModules.Submodule
