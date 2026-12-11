/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

import Mathlib.Algebra.Module.LocalizedModule.Away
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# Quasi-coherent submodules from submodules of sections over affine opens

Let `M` be a quasi-coherent `𝒪_X`-module on a scheme `X`. Suppose that for every affine open `U`
of `X` we are given a `Γ(X, U)`-submodule `N(U)` of the sections `Γ(M, U)`, compatibly with
restriction: for affine opens `V ≤ U`, the submodule `N(V)` is spanned over `Γ(X, V)` by the
restrictions of the elements of `N(U)`
(`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData`). Since restriction of sections of a
quasi-coherent module exhibits `Γ(M, V)` as the base change of `Γ(M, U)`, this says that `N(V)` is
the image of the base change of `N(U)`.

Such a family is the family of sections over affine opens of a unique quasi-coherent submodule `N`
of `M`: over an arbitrary open `W`, a section of `M` lies in `N` when its restriction to every
affine open inside `W` lies in the given submodule. Membership is local because the submodule over
a basic open `D(f)` of an affine open `U` is the localization at `f` of the submodule over `U`, so
a section over `U` whose restrictions to the members of a cover of `U` by basic opens lie in the
given submodules lies in `N(U)` after multiplication by a power of each `f`, hence in `N(U)`. The
same localization statement makes `N` quasi-coherent.

Two such families have an intersection `D₁ ⊓ D₂`, given over each affine open by the intersection
of the two submodules: restriction of sections between affine opens `V ≤ U` is a base change along
the flat map `Γ(X, U) → Γ(X, V)`, which commutes with intersections of submodules. The submodule
of `M` it determines is the intersection of those determined by `D₁` and `D₂`.

The cokernel `M ⟶ M / N` is then a quasi-coherent quotient of `M` whose sections over each affine
open `U` are `Γ(M, U) ⧸ N(U)`. This is how quotients of a quasi-coherent module with prescribed
kernels over affine opens are built, such as the universal quotient over a Grassmannian, where the
kernel over an affine open is the point of the Grassmannian that the open classifies.

The construction of the submodule (`AffineSubmoduleData.sections`,
`AffineSubmoduleData.mem_sections_of_forall_exists`, `AffineSubmoduleData.submoduleSheaf`,
`AffineSubmoduleData.sheaf` and `AffineSubmoduleData.ι`) generalizes, and follows the same pattern
as, the construction of `AlgebraicGeometry.Scheme.IdealSheafData.submodule` in
`TauCeti/AlgebraicGeometry/IdealSheaf/Module.lean`, from ideals of `𝒪_X` given over affine opens to
submodules of a quasi-coherent `M`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData M`: submodules of the sections of `M` over
  the affine opens of `X`, compatible with restriction.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.sections D W`: the sections over an
  arbitrary open `W` of the submodule.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.sheaf D`: the submodule as an
  `𝒪_X`-module, with its inclusion `AffineSubmoduleData.ι D` into `M`.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.quotient D`: the quotient `M / N`, with its
  projection `AffineSubmoduleData.π D` and the factorization `AffineSubmoduleData.desc D` of
  morphisms killing `N`.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.sectionsEquiv D U`: over an affine open
  `U`, the sections of the submodule are `N(U)`.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.sectionsQuotientEquiv D U`: over an affine
  open `U`, the sections of the quotient are `Γ(M, U) ⧸ N(U)`.
* `D₁ ⊓ D₂` for `D₁ D₂ : M.AffineSubmoduleData`: the intersection, with
  `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.submodule_inf`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.sections_eq`: over an affine open, the
  sections of the submodule are the given submodule, and
  `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.range_sectionsFunctor_map_ι` the same for
  the image of the inclusion `N ⟶ M`.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.mem_submodule_basicOpen_iff`: over a basic
  open `D(f)` of an affine open `U`, the given submodule is the localization at `f` of the one
  over `U`.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.mem_submodule_of_span_eq_top`: membership
  in the given submodule over an affine open `U` can be checked on basic opens `D(f)` for `f`
  generating the unit ideal.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.isQuasicoherent_sheaf`: the submodule is
  quasi-coherent, and so is the quotient.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.isColimit`: the quotient is the cokernel
  of the inclusion `N ⟶ M`.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.sections_inf` and
  `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.toSubmodule_submoduleSheaf_inf`: the
  submodule determined by `D₁ ⊓ D₂` is the intersection of those determined by `D₁` and `D₂`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} (M : X.Modules)

/-- **Submodules of sections over affine opens, compatible with restriction.** For each affine
open `U` of `X`, a `Γ(X, U)`-submodule `N(U)` of the sections `Γ(M, U)`, such that for affine opens
`V ≤ U` the submodule `N(V)` is spanned over `Γ(X, V)` by the restrictions of the elements of
`N(U)`. For quasi-coherent `M` these are the sections over affine opens of a quasi-coherent
submodule of `M` (`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.sheaf`). -/
@[ext]
structure AffineSubmoduleData where
  /-- The submodule of the sections over an affine open. -/
  submodule (U : X.affineOpens) : Submodule Γ(X, U) Γ(M, U)
  /-- Over affine opens `V ≤ U`, the submodule over `V` is spanned by the restrictions of the
  elements of the submodule over `U`. -/
  submodule_eq_span {U V : X.affineOpens} (h : (V : X.Opens) ≤ U) :
    submodule V = Submodule.span Γ(X, V) (M.presheaf.map (homOfLE h).op '' submodule U)

namespace AffineSubmoduleData

variable {M} (D : M.AffineSubmoduleData)

/-- The restriction of an element of the submodule over an affine open `U` to an affine open
`V ≤ U` lies in the submodule over `V`. -/
theorem map_mem_submodule {U V : X.affineOpens} (h : (V : X.Opens) ≤ U) {s : Γ(M, U)}
    (hs : s ∈ D.submodule U) : M.presheaf.map (homOfLE h).op s ∈ D.submodule V := by
  rw [D.submodule_eq_span h]
  exact Submodule.subset_span ⟨s, hs, rfl⟩

/-- The sections over an open `W` of the submodule: the sections of `M` over `W` whose restriction
to every affine open inside `W` lies in the given submodule. Over an affine open these are the
given submodule (`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.sections_eq`). -/
def sections (W : X.Opens) : Submodule Γ(X, W) Γ(M, W) where
  carrier := {s | ∀ (V : X.affineOpens) (h : (V : X.Opens) ≤ W),
    M.presheaf.map (homOfLE h).op s ∈ D.submodule V}
  add_mem' {a b} ha hb V h := by
    rw [map_add]
    exact add_mem (ha V h) (hb V h)
  zero_mem' V h := by
    rw [map_zero]
    exact zero_mem _
  smul_mem' r s hs V h := by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hs V h)

/-- A section lies in the submodule over `W` when its restriction to every affine open inside `W`
lies in the given submodule. -/
theorem mem_sections_iff {W : X.Opens} {s : Γ(M, W)} :
    s ∈ D.sections W ↔ ∀ (V : X.affineOpens) (h : (V : X.Opens) ≤ W),
      M.presheaf.map (homOfLE h).op s ∈ D.submodule V :=
  Iff.rfl

/-- Sections of the submodule restrict to sections of the submodule. -/
theorem map_mem_sections {W W' : X.Opens} (i : W' ⟶ W) {s : Γ(M, W)} (hs : s ∈ D.sections W) :
    M.presheaf.map i.op s ∈ D.sections W' := by
  intro V h
  have := hs V (h.trans (leOfHom i))
  rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp]

/-- **Over an affine open, the sections of the submodule are the given submodule.** -/
@[simp]
theorem sections_eq (U : X.affineOpens) : D.sections U = D.submodule U := by
  ext s
  refine ⟨fun hs ↦ ?_, fun hs V h ↦ D.map_mem_submodule h hs⟩
  have := hs U le_rfl
  rwa [Subsingleton.elim (homOfLE (le_refl (U : X.Opens))) (𝟙 _), op_id,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at this

/-- Over a basic open `D(f)` of an affine open `U`, the given submodule is spanned by the
restrictions of the given submodule over `U`. -/
theorem submodule_basicOpen_eq_span (U : X.affineOpens) (f : Γ(X, U)) :
    D.submodule ⟨X.basicOpen f, U.property.basicOpen f⟩ =
      Submodule.span Γ(X, X.basicOpen f) (M.basicOpenRestrict f '' D.submodule U) := by
  rw [D.submodule_eq_span (U := U) (X.basicOpen_le f)]
  exact congrArg _ (Set.image_congr fun x _ ↦ (M.basicOpenRestrict_apply f x).symm)

section Quasicoherent

variable [M.IsQuasicoherent]

/-- **Over a basic open, the given submodule is the localization of the one over `U`.** A section
of `M` over the basic open `D(f)` of an affine open `U` lies in the given submodule exactly when
its product with some power of `f` is the restriction of an element of the given submodule over
`U`. -/
theorem mem_submodule_basicOpen_iff (U : X.affineOpens) (f : Γ(X, U)) {s : Γ(M, X.basicOpen f)} :
    s ∈ D.submodule ⟨X.basicOpen f, U.property.basicOpen f⟩ ↔
      ∃ m ∈ D.submodule U, ∃ n : ℕ, M.basicOpenRestrict f m = f ^ n • s := by
  have hU : IsAffineOpen (U : X.Opens) := U.property
  have := M.isLocalizedModule_basicOpenRestrict hU f
  have := hU.isLocalization_basicOpen f
  rw [D.submodule_basicOpen_eq_span U f, ← Submodule.localized'_eq_span Γ(X, X.basicOpen f)
    (Submonoid.powers f), Submodule.mem_localized']
  constructor
  · rintro ⟨m, hm, ⟨_, n, rfl⟩, hmk⟩
    exact ⟨m, hm, n, IsLocalizedModule.mk'_eq_iff.1 hmk⟩
  · rintro ⟨m, hm, n, hmn⟩
    exact ⟨m, hm, ⟨f ^ n, n, rfl⟩, IsLocalizedModule.mk'_eq_iff.2 hmn⟩

/-- **Membership in the given submodule is local on basic opens.** A section of `M` over an affine
open `U` lies in the given submodule as soon as its restrictions to the basic opens `D(f)`, for `f`
in a set generating the unit ideal of `Γ(X, U)`, lie in the given submodules. -/
theorem mem_submodule_of_span_eq_top (U : X.affineOpens) {t : Set Γ(X, U)}
    (ht : Ideal.span t = ⊤) {s : Γ(M, U)}
    (hs : ∀ f ∈ t, M.presheaf.map (homOfLE (X.basicOpen_le f)).op s ∈
      D.submodule ⟨X.basicOpen f, U.property.basicOpen f⟩) :
    s ∈ D.submodule U := by
  have hU : IsAffineOpen (U : X.Opens) := U.property
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ t ht s fun ⟨f, hf⟩ ↦ ?_
  have := M.isLocalizedModule_basicOpenRestrict hU f
  obtain ⟨m, hm, n, hmn⟩ := (D.mem_submodule_basicOpen_iff U f).1 (hs f hf)
  -- `f ^ n • s` and `m` have the same image in the localization, so they agree after
  -- multiplication by a further power of `f`
  have heq : M.basicOpenRestrict f (f ^ n • s) = M.basicOpenRestrict f m := by
    rw [LinearMap.map_smul, M.basicOpenRestrict_apply, hmn]
  obtain ⟨⟨_, j, rfl⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f) heq
  refine ⟨j + n, ?_⟩
  rw [pow_add, mul_smul]
  exact (congrArg (· ∈ D.submodule U) hc).mpr (Submodule.smul_mem _ _ hm)

/-- **Membership in the submodule is local.** A section of `M` over `W` lies in the submodule as
soon as every point of `W` has an open neighbourhood inside `W` on which the restriction lies in
the submodule. -/
theorem mem_sections_of_forall_exists {W : X.Opens} {s : Γ(M, W)}
    (hs : ∀ x ∈ W, ∃ (V : X.Opens) (i : V ⟶ W), x ∈ V ∧ M.presheaf.map i.op s ∈ D.sections V) :
    s ∈ D.sections W := by
  intro V hVW
  -- the functions on `V` whose basic open lies in an open on which `s` lies in the submodule
  let t : Set Γ(X, V) := {f | ∃ (W' : X.Opens) (i : W' ⟶ W), X.basicOpen f ≤ W' ∧
    M.presheaf.map i.op s ∈ D.sections W'}
  have ht : Ideal.span t = ⊤ := by
    refine V.property.self_le_iSup_basicOpen_iff.mp fun x hxV ↦ ?_
    obtain ⟨W', i, hxW', hW'⟩ := hs x (hVW hxV)
    obtain ⟨f, hfW', hxf⟩ := V.property.exists_basicOpen_le ⟨x, hxW'⟩ hxV
    exact Opens.mem_iSup.mpr ⟨⟨f, W', i, hfW', hW'⟩, hxf⟩
  refine D.mem_submodule_of_span_eq_top V ht fun f ⟨W', i, hfW', hW'⟩ ↦ ?_
  have := hW' ⟨X.basicOpen f, V.property.basicOpen f⟩ hfW'
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at this ⊢
  -- the two composite restrictions `W ⟶ D(f)` agree in the thin category of opens
  rwa [show i.op ≫ (homOfLE hfW').op = (homOfLE hVW).op ≫ (homOfLE (X.basicOpen_le f)).op from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)] at this

/-- The submodule of `M` whose sections over an open `W` are `D.sections W`. -/
def submoduleSheaf : SheafOfModules.Submodule M where
  obj W := D.sections W.unop
  map i _ hs := D.map_mem_sections i.unop hs
  isSheaf {W} s hs := D.mem_sections_of_forall_exists fun x hx ↦ by
    obtain ⟨V, i, hi, hxV⟩ := hs x hx
    exact ⟨V, i, hxV, hi⟩

/-- The component of the submodule at an open `W` is `D.sections W`. -/
@[simp]
theorem submoduleSheaf_obj (W : X.Opensᵒᵖ) :
    D.submoduleSheaf.toSubmodule.obj W = D.sections W.unop :=
  (rfl)

/-- The quasi-coherent submodule of `M` determined by `D`, as an `𝒪_X`-module. Its sections over
an open `W` are identified by the inclusion `AffineSubmoduleData.ι` with `D.sections W`
(`AffineSubmoduleData.range_ι_app`), and over an affine open `U` with the given submodule
`D.submodule U` (`AffineSubmoduleData.range_sectionsFunctor_map_ι`). -/
def sheaf : X.Modules :=
  D.submoduleSheaf.toSheafOfModules

/-- The inclusion of the submodule determined by `D` into `M`. -/
def ι : D.sheaf ⟶ M :=
  D.submoduleSheaf.ι

instance : Mono D.ι :=
  SheafOfModules.Submodule.instMonoι D.submoduleSheaf

/-- The inclusion of the submodule sends its sections over `W` into `D.sections W`. -/
theorem ι_app_mem (W : X.Opens) (s : Γ(D.sheaf, W)) : D.ι.app W s ∈ D.sections W :=
  D.submoduleSheaf.toSubmodule.ι_app_mem (op W) s

/-- A section of `M` lying in `D.sections W`, as a section of the submodule over `W`. -/
def sectionMk {W : X.Opens} (s : Γ(M, W)) (hs : s ∈ D.sections W) : Γ(D.sheaf, W) :=
  (⟨s, hs⟩ : D.sections W)

/-- Including a section built from a section of `M` recovers that section. -/
@[simp]
theorem ι_app_sectionMk {W : X.Opens} (s : Γ(M, W)) (hs : s ∈ D.sections W) :
    D.ι.app W (D.sectionMk s hs) = s :=
  (rfl)

/-- Over every open `W`, the inclusion of the submodule is injective on sections. -/
theorem ι_app_injective (W : X.Opens) : Function.Injective (D.ι.app W) :=
  fun _ _ h ↦ Subtype.val_injective h

/-- Every section of the submodule is built from its image in `M`. -/
@[simp]
theorem sectionMk_ι_app {W : X.Opens} (s : Γ(D.sheaf, W)) :
    D.sectionMk (D.ι.app W s) (D.ι_app_mem W s) = s :=
  D.ι_app_injective W (D.ι_app_sectionMk _ _)

/-- Over an open `W`, the image of the inclusion of the submodule is `D.sections W`. -/
@[simp]
theorem range_ι_app (W : X.Opens) : Set.range (D.ι.app W) = D.sections W :=
  D.submoduleSheaf.toSubmodule.range_ι_app (op W)

/-- **Over an affine open `U`, the image of the inclusion of the submodule is `D.submodule U`.** -/
theorem range_sectionsFunctor_map_ι (U : X.affineOpens) :
    LinearMap.range ((sectionsFunctor (U : X.Opens)).map D.ι).hom = D.submodule U :=
  (SetLike.coe_injective ((LinearMap.coe_range ((sectionsFunctor (U : X.Opens)).map D.ι).hom).trans
    (D.range_ι_app U))).trans (D.sections_eq U)

/-- **Sections of the submodule over an affine open.** Over an affine open `U`, the inclusion
identifies the sections of the submodule determined by `D` with `D.submodule U`,
`Γ(X, U)`-linearly. -/
def sectionsEquiv (U : X.affineOpens) : Γ(D.sheaf, U) ≃ₗ[Γ(X, U)] D.submodule U :=
  (LinearEquiv.ofInjective ((sectionsFunctor (U : X.Opens)).map D.ι).hom
    (D.ι_app_injective U)).trans (LinearEquiv.ofEq _ _ (D.range_sectionsFunctor_map_ι U))

/-- Under `sectionsEquiv`, a section of the submodule is sent to its image in `M`. -/
@[simp]
theorem coe_sectionsEquiv_apply (U : X.affineOpens) (s : Γ(D.sheaf, U)) :
    (D.sectionsEquiv U s : Γ(M, U)) = D.ι.app U s :=
  (rfl)

/-- **The submodule determined by `D` is quasi-coherent**: over a basic open `D(f)` of an affine
open `U`, its sections are the localization at `f` of its sections over `U`, because the given
submodule over `D(f)` is spanned by the restrictions of the given submodule over `U` and
restriction of sections of `M` from `U` to `D(f)` is the localization at `f`. -/
instance isQuasicoherent_sheaf : D.sheaf.IsQuasicoherent := by
  refine D.sheaf.isQuasicoherent_iff_isLocalizedModule.2 fun U hU f ↦ ?_
  obtain ⟨U, rfl⟩ : ∃ U' : X.affineOpens, U'.val = U := ⟨⟨U, hU⟩, rfl⟩
  have := M.isLocalizedModule_basicOpenRestrict hU f
  refine .mk_of_addCommGroup (D.sheaf.isUnit_algebraMap_end_basicOpen f) (fun y ↦ ?_)
    fun x hx ↦ ?_
  · -- a section of the submodule over `D(f)` is a fraction `m / f ^ n` with `m` over `U`
    have hy : D.ι.app _ y ∈ D.submodule ⟨X.basicOpen f, U.property.basicOpen f⟩ :=
      (D.sections_eq ⟨X.basicOpen f, hU.basicOpen f⟩).le (D.ι_app_mem _ y)
    obtain ⟨m, hm, n, hmn⟩ := (D.mem_submodule_basicOpen_iff U f).1 hy
    refine ⟨n, D.sectionMk m ((D.sections_eq U).ge hm), D.ι_app_injective _ ?_⟩
    simp only [Scheme.Modules.basicOpenRestrict_apply, D.sheaf.basicOpen_smul_def,
      M.basicOpen_smul_def, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.naturality_apply,
      ι_app_sectionMk] at hmn ⊢
    exact hmn.symm
  · -- a section of the submodule vanishing on `D(f)` is killed by a power of `f`
    have hx' : M.basicOpenRestrict f (D.ι.app U x) = M.basicOpenRestrict f 0 := by
      simpa only [Scheme.Modules.basicOpenRestrict_apply, map_zero,
        Scheme.Modules.Hom.naturality_apply] using congrArg (D.ι.app _) hx
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f) hx'
    exact ⟨n, D.ι_app_injective _ (hn.trans (smul_zero _))⟩

/-- The quotient `M / N` of `M` by the quasi-coherent submodule `N` determined by `D`: the
cokernel of the inclusion `N ⟶ M` (`AffineSubmoduleData.isColimit`). Its sections over an affine
open `U` are `Γ(M, U) ⧸ D.submodule U` (`AffineSubmoduleData.sectionsQuotientEquiv`). -/
def quotient : X.Modules :=
  cokernel D.ι

/-- The projection `M ⟶ M / N` onto the quotient by the submodule determined by `D`. -/
def π : M ⟶ D.quotient :=
  cokernel.π D.ι

/-- The projection onto the quotient kills the submodule. -/
@[reassoc (attr := simp)]
theorem ι_π : D.ι ≫ D.π = 0 :=
  cokernel.condition D.ι

/-- **The quotient is the cokernel of the inclusion of the submodule.** -/
def isColimit : IsColimit (CokernelCofork.ofπ D.π D.ι_π) :=
  cokernelIsCokernel D.ι

/-- A morphism out of `M` killing the submodule determined by `D` factors through the quotient. -/
def desc {P : X.Modules} (g : M ⟶ P) (hg : D.ι ≫ g = 0) : D.quotient ⟶ P :=
  cokernel.desc D.ι g hg

/-- The factorization through the quotient composes with the projection to the given morphism. -/
@[reassoc (attr := simp)]
theorem π_desc {P : X.Modules} (g : M ⟶ P) (hg : D.ι ≫ g = 0) : D.π ≫ D.desc g hg = g :=
  cokernel.π_desc D.ι g hg

/-- Two morphisms out of the quotient agree when they agree after the projection. -/
@[ext]
theorem hom_ext {P : X.Modules} {g h : D.quotient ⟶ P} (e : D.π ≫ g = D.π ≫ h) : g = h :=
  coequalizer.hom_ext e

instance : Epi D.π :=
  inferInstanceAs (Epi (cokernel.π D.ι))

/-- The quotient by the submodule determined by `D` is quasi-coherent. -/
instance isQuasicoherent_quotient : D.quotient.IsQuasicoherent :=
  inferInstanceAs (cokernel D.ι).IsQuasicoherent

/-- **Sections of the quotient over an affine open.** Over an affine open `U`, the sections of the
quotient `M / N` are `Γ(M, U) ⧸ D.submodule U`, `Γ(X, U)`-linearly. -/
def sectionsQuotientEquiv (U : X.affineOpens) :
    Γ(D.quotient, U) ≃ₗ[Γ(X, U)] Γ(M, U) ⧸ D.submodule U :=
  sectionsCokernelEquiv D.ι U.property ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (D.range_sectionsFunctor_map_ι U)

/-- Under `sectionsQuotientEquiv`, the projection onto the quotient is the quotient map. -/
@[simp]
theorem sectionsQuotientEquiv_π_app (U : X.affineOpens) (s : Γ(M, U)) :
    D.sectionsQuotientEquiv U (D.π.app U s) = Submodule.Quotient.mk s :=
  -- `sectionsCokernelEquiv` types sections as `(sectionsFunctor U).obj M` rather than `Γ(M, U)`,
  -- so rewriting with `LinearEquiv.trans_apply` or `Submodule.quotEquivOfEq_mk` (by `rw` or
  -- `simp`) produces ill-typed motives; we compose the two named lemmas instead.
  (congrArg (Submodule.quotEquivOfEq _ _ (D.range_sectionsFunctor_map_ι U))
    (sectionsCokernelEquiv_π_app D.ι U.property s)).trans (Submodule.quotEquivOfEq_mk _ _ _ _)

/-- Restriction of sections between affine opens `V ≤ U` is a flat base change, so the spans of
the restrictions of submodules over `U` commute with intersections. -/
private theorem span_map_image_inf {U V : X.affineOpens} (h : (V : X.Opens) ≤ U)
    (P₁ P₂ : Submodule Γ(X, U) Γ(M, U)) :
    Submodule.span Γ(X, V) (M.presheaf.map (homOfLE h).op '' ↑(P₁ ⊓ P₂)) =
      Submodule.span Γ(X, V) (M.presheaf.map (homOfLE h).op '' P₁) ⊓
        Submodule.span Γ(X, V) (M.presheaf.map (homOfLE h).op '' P₂) := by
  let := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  -- Sections over `V` are `Γ(X, U)`-modules by restriction of scalars.
  let _ : Module Γ(X, U) Γ(M, V) := Module.compHom _ (algebraMap Γ(X, U) Γ(X, V))
  have _ : IsScalarTower Γ(X, U) Γ(X, V) Γ(M, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat Γ(X, U) Γ(X, V) := Flat.flat_appLE (𝟙 X) U.property V.property h
  have hρ : ⇑(M.sectionsRestrictionLinearMap h fun _ ↦ rfl) = M.presheaf.map (homOfLE h).op :=
    funext (M.sectionsRestrictionLinearMap_apply h fun _ ↦ rfl)
  simpa only [hρ] using (M.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
    fun _ ↦ rfl).span_image_inf_of_flat P₁ P₂

/-- The **intersection** of two families of submodules over affine opens: over each affine open
`U` it is `D₁.submodule U ⊓ D₂.submodule U`. It is again compatible with restriction because
restriction of sections between affine opens is a flat base change. The quasi-coherent submodule
it determines is the intersection of those determined by `D₁` and `D₂`
(`AffineSubmoduleData.toSubmodule_submoduleSheaf_inf`). -/
instance : Min M.AffineSubmoduleData where
  min D₁ D₂ :=
    { submodule U := D₁.submodule U ⊓ D₂.submodule U
      submodule_eq_span h := by
        rw [span_map_image_inf h, ← D₁.submodule_eq_span h, ← D₂.submodule_eq_span h] }

/-- Over an affine open, the intersection of two families of submodules is the intersection of
the two submodules. -/
@[simp]
theorem submodule_inf (D₁ D₂ : M.AffineSubmoduleData) (U : X.affineOpens) :
    (D₁ ⊓ D₂).submodule U = D₁.submodule U ⊓ D₂.submodule U :=
  (rfl)

/-- Over every open, the sections of the intersection are the intersection of the sections. -/
@[simp]
theorem sections_inf (D₁ D₂ : M.AffineSubmoduleData) (W : X.Opens) :
    (D₁ ⊓ D₂).sections W = D₁.sections W ⊓ D₂.sections W := by
  ext s
  simp only [Submodule.mem_inf, mem_sections_iff, submodule_inf]
  exact forall₂_and

/-- **The submodule determined by `D₁ ⊓ D₂` is the intersection** of the submodules of `M`
determined by `D₁` and `D₂`. -/
theorem toSubmodule_submoduleSheaf_inf (D₁ D₂ : M.AffineSubmoduleData) :
    (D₁ ⊓ D₂).submoduleSheaf.toSubmodule =
      D₁.submoduleSheaf.toSubmodule ⊓ D₂.submoduleSheaf.toSubmodule :=
  PresheafOfModules.Submodule.ext fun W ↦ sections_inf D₁ D₂ W.unop

section Intersection

variable (D₁ D₂ : M.AffineSubmoduleData)

/-- The inclusion of the intersection of two quasi-coherent submodules into the first. -/
def infFst : (D₁ ⊓ D₂).sheaf ⟶ D₁.sheaf :=
  SheafOfModules.Submodule.homOfLE <|
    SheafOfModules.Submodule.le_iff.mpr (by
      rw [toSubmodule_submoduleSheaf_inf]
      exact inf_le_left)

/-- The inclusion of the intersection of two quasi-coherent submodules into the second. -/
def infSnd : (D₁ ⊓ D₂).sheaf ⟶ D₂.sheaf :=
  SheafOfModules.Submodule.homOfLE <|
    SheafOfModules.Submodule.le_iff.mpr (by
      rw [toSubmodule_submoduleSheaf_inf]
      exact inf_le_right)

/-- The first projection followed by its inclusion into the ambient module is the intersection
inclusion. -/
@[reassoc (attr := simp)]
theorem infFst_ι : D₁.infFst D₂ ≫ D₁.ι = (D₁ ⊓ D₂).ι :=
  SheafOfModules.Submodule.homOfLE_ι _

/-- The second projection followed by its inclusion into the ambient module is the intersection
inclusion. -/
@[reassoc (attr := simp)]
theorem infSnd_ι : D₁.infSnd D₂ ≫ D₂.ι = (D₁ ⊓ D₂).ι :=
  SheafOfModules.Submodule.homOfLE_ι _

end Intersection

end Quasicoherent

end AffineSubmoduleData

end AlgebraicGeometry.Scheme.Modules

end
