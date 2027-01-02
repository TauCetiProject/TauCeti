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
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Epi
import TauCeti.AlgebraicGeometry.Modules.Restriction.Exactness
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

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

For successive quotients of a flag, one also needs the quotient of one such submodule by
another. As for `Submodule.submoduleOf`, the inverse image `U.submoduleOf V` makes sense even
without nesting. Its quotient has sections `V(W) / (V(W) ∩ U(W))` over an affine open `W`
(`AffineSubmoduleData.sectionsSubquotientEquiv`). When `U(W) ≤ V(W)` on all affine opens,
the sheaf inclusion induced by `SheafOfModules.Submodule.homOfLE` gives the short exact sequence
`0 ⟶ U ⟶ V ⟶ V/U ⟶ 0` (`AffineSubmoduleData.shortExact_subquotient`).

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
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.quotientMap D D' φ h`: the morphism
  `M / N ⟶ M' / N'` induced by a morphism `φ : M ⟶ M'` mapping `N` into `N'`.
* `D₁ ⊓ D₂` for `D₁ D₂ : M.AffineSubmoduleData`: the intersection, with
  `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.submodule_inf`.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.submoduleOf U V`: the inverse image of
  `U` along the inclusion of `V` into `M`.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.inclusion U V h`: the inclusion of the
  sheaf of `U` into the sheaf of `V` when `U` is contained in `V` on every affine open.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.sectionsSubquotientEquiv U V W`: over
  an affine open `W`, the sections of the subquotient are `V(W) / (V(W) ∩ U(W))`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.range_ι_appₗ`: over any open,
  the range of the linear map on sections of the inclusion `N ⟶ M` consists of the
  sections of the submodule.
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
  of the inclusion `N ⟶ M`. In particular `N ⟶ M ⟶ M / N` is exact
  (`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.exact_ι_π`).
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.isIso_desc`: an epimorphism out of `M`
  onto a quasi-coherent module whose kernel over the members of an affine open cover is the given
  submodule induces an isomorphism from the quotient.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.mono_quotientMap`: the induced morphism
  `M / N ⟶ M' / N'` is a monomorphism when the inverse image of `N'` lies in `N`.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.exact_ι_of_ker_appₗ_eq`: a morphism
  `f : M ⟶ P` whose kernel over every affine open is the given submodule makes `N ⟶ M ⟶ P` exact.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.sections_inf` and
  `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.toSubmodule_submoduleSheaf_inf`: the
  submodule determined by `D₁ ⊓ D₂` is the intersection of those determined by `D₁` and `D₂`.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.sections_submoduleOf`: on any open,
  taking sections commutes with the inverse image along the inclusion of `V`.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.shortExact_subquotient`: for nested
  families the sequence `0 ⟶ U ⟶ V ⟶ V/U ⟶ 0` is exact.
* `AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.subquotientMap`: the morphism of
  subquotients induced by an inclusion `V ≤ V'`, a monomorphism when `U' ∩ V` lies in `U`
  (`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.mono_subquotientMap`).

## Affine ranges

For a map `f : M ⟶ N` with quasi-coherent source, `f.affineRange` records the ranges on
affine opens as affine submodule data. The span condition follows by base change of sections
of the source. For a quasi-coherent target, `Hom.toAffineRange` factors the map through the
resulting subsheaf as an epimorphism. The inclusion of this subsheaf is the monomorphism
in the `MonoFactorisation` given by `Hom.affineRangeMonoFactorization`. The universal properties
`Hom.affineRangeIsImage` and `Hom.affineRangeQuotientIsCokernel` identify the subsheaf and
quotient as an image and a cokernel in the category of all module sheaves. For a
monomorphism the map to the affine range is an isomorphism (`Hom.isIso_toAffineRange`).
For a specified cokernel, `Hom.affineRangeQuotientIso` identifies the quotient with its
target and respects the projection in both directions. Taking the affine ranges of the
inclusion of a prescribed subsheaf recovers its original data
(`AffineSubmoduleData.affineRange_ι`).

This generalizes the construction of `AlgebraicGeometry.Scheme.Modules.Hom.imageIdealSheaf`
and `Hom.toImageIdealSheaf` for maps to the structure sheaf. The formula on sections,
the affine surjectivity argument and the monomorphism case follow
`Hom.toImageIdealSheaf_app_sheafι`, `Hom.epi_toImageIdealSheaf` and
`Hom.isIso_toImageIdealSheaf` in `TauCeti/AlgebraicGeometry/IdealSheaf/Image/Basic.lean`.

## References

* A. Grothendieck and J. Dieudonné, EGA I (IHÉS, 1960), Corollary (1.3.9)(i),
  p. 87, for kernels, images and cokernels on affines, and (4.1.1), p. 119,
  for quasi-coherence on schemes.
* The Stacks Project, [Tag 01IB](https://stacks.math.columbia.edu/tag/01IB) and the
  proof of [Tag 01IC](https://stacks.math.columbia.edu/tag/01IC). The image formula
  follows by taking the kernel of the cokernel. See also
  [Tag 01LB](https://stacks.math.columbia.edu/tag/01LB).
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
@[simp]
theorem ι_app_mem (W : X.Opens) (s : Γ(D.sheaf, W)) : D.ι.app W s ∈ D.sections W :=
  D.submoduleSheaf.toSubmodule.ι_app_mem (op W) s

/-- On an affine open the inclusion sends sections into the given submodule. -/
@[simp]
theorem ι_app_mem_submodule (U : X.affineOpens) (s : Γ(D.sheaf, U)) :
    D.ι.app U s ∈ D.submodule U :=
  (D.sections_eq U).le (D.ι_app_mem U s)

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

/-- Over any open `W`, the linear map on sections of the inclusion has range
`D.sections W`. Over an affine open `U` this is `D.submodule U` by `sections_eq`. -/
@[simp]
theorem range_ι_appₗ (W : X.Opens) :
    LinearMap.range (D.ι.appₗ W) = D.sections W := by
  apply SetLike.coe_injective
  rw [LinearMap.coe_range, Hom.coe_appₗ, D.range_ι_app]

/-- **Over an affine open `U`, the image of the inclusion of the submodule is `D.submodule U`.** -/
theorem range_sectionsFunctor_map_ι (U : X.affineOpens) :
    LinearMap.range ((sectionsFunctor (U : X.Opens)).map D.ι).hom = D.submodule U := by
  rw [← D.sections_eq U, ← D.range_ι_appₗ U]
  exact congrArg LinearMap.range <| LinearMap.ext fun s ↦
    (sectionsFunctor_map_hom_apply (U : X.Opens) D.ι s).trans
      (Hom.appₗ_apply D.ι (U : X.Opens) s).symm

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

/-- Including the section corresponding to an element of `D.submodule U` recovers that element. -/
@[simp]
theorem ι_app_sectionsEquiv_symm_apply (U : X.affineOpens) (s : D.submodule U) :
    D.ι.app U ((D.sectionsEquiv U).symm s) = (s : Γ(M, U)) := by
  rw [← D.coe_sectionsEquiv_apply, LinearEquiv.apply_symm_apply]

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
    have hy := D.ι_app_mem_submodule ⟨X.basicOpen f, U.property.basicOpen f⟩ y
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

/-- The sequence `N ⟶ M ⟶ M / N` is exact. -/
theorem exact_ι_π : (ShortComplex.mk D.ι D.π D.ι_π).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ D.isColimit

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

/-- The sequence `0 ⟶ N ⟶ M ⟶ M / N ⟶ 0` is short exact. -/
theorem shortExact_ι_π : (ShortComplex.mk D.ι D.π D.ι_π).ShortExact :=
  ⟨D.exact_ι_π⟩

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

section Quotient

variable (U : M.AffineSubmoduleData)

/-- On any open the kernel of the projection consists of the sections of the submodule. -/
@[simp] theorem π_app_eq_zero_iff (W : X.Opens) (s : Γ(M, W)) :
    U.π.app W s = 0 ↔ s ∈ U.sections W := by
  rw [← SetLike.mem_coe, ← U.range_ι_app]
  exact exact_app_of_mono U.exact_ι_π W s

/-- A morphism lands in the kernel of the projection exactly when it lands in
the given submodule on every affine open. -/
theorem comp_π_eq_zero_iff {G : X.Modules} (g : G ⟶ M) :
    g ≫ U.π = 0 ↔ ∀ (W : X.affineOpens) (s : Γ(G, W)), g.app W s ∈ U.submodule W := by
  have key (W : X.affineOpens) (s : Γ(G, W)) :
      (g ≫ U.π).app W s = (0 : G ⟶ U.quotient).app W s ↔ g.app W s ∈ U.submodule W := by
    rw [Hom.comp_app, ConcreteCategory.comp_apply, Hom.zero_app, AddCommGrpCat.zero_apply,
      U.π_app_eq_zero_iff, U.sections_eq]
  constructor
  · intro he W s
    exact (key W s).mp (by rw [he])
  · intro he
    refine hom_ext_of_isAffineOpen fun W hW ↦ ?_
    ext s
    exact (key ⟨W, hW⟩ s).mpr (he ⟨W, hW⟩ s)

/-- A morphism out of `M` kills the submodule exactly when its kernel contains the given
submodule on every affine open. -/
theorem ι_comp_eq_zero_iff {P : X.Modules} (f : M ⟶ P) :
    U.ι ≫ f = 0 ↔ ∀ W : X.affineOpens, U.submodule W ≤ LinearMap.ker (f.appₗ W) := by
  have h : U.ι ≫ f = 0 ↔ ∃ r, U.π ≫ r = f :=
    ⟨fun h ↦ ⟨U.desc f h, U.π_desc f h⟩, by rintro ⟨r, rfl⟩; rw [ι_π_assoc, zero_comp]⟩
  rw [h, Hom.exists_comp_eq_iff_ker_appₗ_le_of_isBasis _ _ X.isBasis_range_affineOpens]
  simp [IsMemLE.le_iff_mem_imp_mem]

/-- **Recognising the submodule as a kernel.** If the kernel of `f : M ⟶ P` on every affine open
is the given submodule, then `N ⟶ M ⟶ P` is exact. The module `P` need not be quasi-coherent. -/
theorem exact_ι_of_ker_appₗ_eq {P : X.Modules} {f : M ⟶ P} (hf : U.ι ≫ f = 0)
    (h : ∀ W : X.affineOpens, LinearMap.ker (f.appₗ W) = U.submodule W) :
    (ShortComplex.mk U.ι f hf).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ hf fun k hk ↦
    have hk' : k ≫ U.π = 0 := (U.comp_π_eq_zero_iff k).mpr fun W s ↦ by
      have hs := ConcreteCategory.congr_hom (congrArg (Hom.app · W) hk) s
      rw [← h]
      simpa using hs
    ⟨U.exact_ι_π.lift k hk', U.exact_ι_π.lift_f k hk'⟩)

/-- If the submodule is the whole module on each affine open, its inclusion is an isomorphism. -/
theorem isIso_ι_of_top (ht : ∀ W, U.submodule W = ⊤) : IsIso U.ι := by
  have hz : 𝟙 M ≫ U.π = 0 := by
    refine (U.comp_π_eq_zero_iff _).mpr fun W s ↦ ?_
    rw [ht]
    exact Submodule.mem_top
  have : Epi U.ι := Abelian.epi_of_cokernel_π_eq_zero _ (by
    rwa [Category.id_comp, π] at hz)
  exact isIso_of_mono_of_epi _

/-- If the submodule vanishes on each affine open, its sheaf vanishes. -/
theorem isZero_sheaf_of_bot (h₀ : ∀ W, U.submodule W = ⊥) : IsZero U.sheaf := by
  apply IsZero.of_mono_eq_zero U.ι
  refine hom_ext_of_isAffineOpen fun W hW ↦ ?_
  ext s
  rw [Hom.zero_app, AddCommGrpCat.zero_apply]
  have hs := U.ι_app_mem_submodule ⟨W, hW⟩ s
  rwa [h₀, Submodule.mem_bot] at hs

/-- **Recognising the quotient.** An epimorphism `φ : M ⟶ P` onto a quasi-coherent module that
kills the submodule determined by `U`, and whose kernel over the members of an affine open cover
of `X` lies in that submodule, induces an isomorphism from the quotient onto `P`. -/
theorem isIso_desc {P : X.Modules} [P.IsQuasicoherent] (φ : M ⟶ P) [Epi φ] (hφ : U.ι ≫ φ = 0)
    {ι : Type*} {V : ι → X.Opens} (hV : ∀ i, IsAffineOpen (V i)) (hcover : ⨆ i, V i = ⊤)
    (h : ∀ i s, φ.app (V i) s = 0 → s ∈ U.submodule ⟨V i, hV i⟩) :
    IsIso (U.desc φ hφ) := by
  refine Hom.isIso_of_bijective_app _ hV hcover fun i ↦ ?_
  -- `φ` factors as the surjection `U.π` followed by the morphism, and the kernel of `φ` over
  -- `V i` lies in the submodule, which `U.π` kills
  have hcomp (s : Γ(M, V i)) : (U.desc φ hφ).app (V i) (U.π.app (V i) s) = φ.app (V i) s := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, π_desc]
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := U.π.app_surjective_of_epi_of_isAffineOpen (V i) (hV i) a
    rw [π_app_eq_zero_iff]
    exact (U.sections_eq ⟨V i, hV i⟩).ge (h i s ((hcomp s).symm.trans ha))
  · obtain ⟨s, rfl⟩ := φ.app_surjective_of_epi_of_isAffineOpen (V i) (hV i) b
    exact ⟨_, hcomp s⟩

end Quotient

section QuotientMap

variable {M' : X.Modules} [M'.IsQuasicoherent] (D' : M'.AffineSubmoduleData) (φ : M ⟶ M')

/-- The morphism `M / N ⟶ M' / N'` induced by a morphism `φ : M ⟶ M'` mapping `N` into `N'`. -/
def quotientMap (h : ∀ W, D.submodule W ≤ (D'.submodule W).comap (φ.appₗ W)) :
    D.quotient ⟶ D'.quotient :=
  D.desc (φ ≫ D'.π) <| by
    rw [← Category.assoc, comp_π_eq_zero_iff]
    intro W s
    rw [Hom.comp_app, ConcreteCategory.comp_apply]
    simpa only [Submodule.mem_comap, Hom.appₗ_apply] using h W (D.ι_app_mem_submodule W s)

variable {D D' φ} (h : ∀ W, D.submodule W ≤ (D'.submodule W).comap (φ.appₗ W))

/-- The induced morphism of quotients is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem π_quotientMap : D.π ≫ quotientMap D D' φ h = φ ≫ D'.π :=
  π_desc _ _ _

/-- The induced morphism of quotients `M / N ⟶ M' / N'` is a monomorphism when the inverse image of
`N'` along `φ` lies in `N`. -/
theorem mono_quotientMap (hcomap : ∀ W, (D'.submodule W).comap (φ.appₗ W) ≤ D.submodule W) :
    Mono (quotientMap D D' φ h) := by
  refine Hom.mono_of_injective_app_of_isBasis _ X.isBasis_range_affineOpens fun W ↦
    (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
  -- Lift the section `t` of the quotient to a section `s` of `M`.
  obtain ⟨s, rfl⟩ := D.π.app_surjective_of_epi_of_isAffineOpen W W.property t
  rw [← Hom.comp_app_apply, π_quotientMap, Hom.comp_app_apply, π_app_eq_zero_iff, sections_eq,
    ← Hom.appₗ_apply] at ht
  rw [π_app_eq_zero_iff, sections_eq]
  exact hcomap W ht

end QuotientMap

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

section Subquotient

variable (U V : M.AffineSubmoduleData)

-- The image in the ambient sheaf is the intersection. This lets us use compatibility
-- of the intersection with restriction to construct the inverse image.
private theorem map_comap_ι (W : X.affineOpens) :
    ((U.submodule W).comap (V.ι.appₗ W)).map (V.ι.appₗ W) = (V ⊓ U).submodule W := by
  rw [Submodule.map_comap_eq, V.range_ι_appₗ, V.sections_eq, submodule_inf]

/-- The inverse image of `U` along the inclusion of the sheaf of `V`. -/
def submoduleOf : V.sheaf.AffineSubmoduleData where
  submodule W := (U.submodule W).comap (V.ι.appₗ W)
  submodule_eq_span {W W'} i := by
    have hi : Function.Injective (V.ι.appₗ W') := by
      rw [Hom.coe_appₗ]
      exact V.ι_app_injective _
    apply Submodule.map_injective_of_injective hi
    rw [map_comap_ι, (V ⊓ U).submodule_eq_span i, Submodule.map_span]
    conv_lhs => rw [← map_comap_ι U V W]
    rw [Submodule.map_coe, Set.image_image, Set.image_image]
    apply congrArg (Submodule.span Γ(X, W'))
    apply Set.image_congr
    intro s _
    simp only [Hom.appₗ_apply, Hom.naturality_apply]

/-- On affine opens the inverse image is computed by the linear map on sections. -/
@[simp] theorem submodule_submoduleOf (W : X.affineOpens) :
    (U.submoduleOf V).submodule W = (U.submodule W).comap (V.ι.appₗ W) :=
  (rfl)

/-- Over any open the sections of the inverse image are the inverse image of the sections. -/
@[simp] theorem sections_submoduleOf (W : X.Opens) :
    (U.submoduleOf V).sections W = (U.sections W).comap (V.ι.appₗ W) := by
  ext s
  simp only [mem_sections_iff, submodule_submoduleOf, Submodule.mem_comap, Hom.appₗ_apply,
    Hom.naturality_apply]

/-- Sections of the subquotient `V / (V ∩ U)` on an affine open. -/
def sectionsSubquotientEquiv (W : X.affineOpens) :
    Γ((U.submoduleOf V).quotient, W) ≃ₗ[Γ(X, W)]
      (V.submodule W) ⧸ (U.submodule W).submoduleOf (V.submodule W) :=
  (U.submoduleOf V).sectionsQuotientEquiv W ≪≫ₗ
    Submodule.Quotient.equiv _ _ (V.sectionsEquiv W) (by
      rw [Submodule.map_equiv_eq_comap_symm]
      ext s
      simp only [submodule_submoduleOf, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        Hom.appₗ_apply, ι_app_sectionsEquiv_symm_apply, Submodule.mem_submoduleOf])

/-- In the subquotient coordinates the projection takes a section to its class. -/
@[simp] theorem sectionsSubquotientEquiv_π_app (W : X.affineOpens) (s : Γ(V.sheaf, W)) :
    U.sectionsSubquotientEquiv V W ((U.submoduleOf V).π.app W s) =
      Submodule.Quotient.mk (V.sectionsEquiv W s) := by
  unfold sectionsSubquotientEquiv
  simp only [LinearEquiv.trans_apply, sectionsQuotientEquiv_π_app,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_toLinearMap]

/-- The inverse equivalence sends a class to the projection of a representative. -/
@[simp] theorem sectionsSubquotientEquiv_symm_mk (W : X.affineOpens) (s : V.submodule W) :
    (U.sectionsSubquotientEquiv V W).symm (Submodule.Quotient.mk s) =
      (U.submoduleOf V).π.app W ((V.sectionsEquiv W).symm s) := by
  rw [LinearEquiv.symm_apply_eq, sectionsSubquotientEquiv_π_app, LinearEquiv.apply_symm_apply]

/-- A map to `V` vanishes in the subquotient exactly when its composite into `M`
vanishes in the quotient by `U`. -/
theorem comp_submoduleOf_π_eq_zero_iff {G : X.Modules} (g : G ⟶ V.sheaf) :
    g ≫ (U.submoduleOf V).π = 0 ↔ (g ≫ V.ι) ≫ U.π = 0 := by
  simp only [comp_π_eq_zero_iff, submodule_submoduleOf, Submodule.mem_comap, Hom.appₗ_apply,
    Hom.comp_app, ConcreteCategory.comp_apply]

/-- Over an affine open, a section of `V` vanishes in the subquotient `V / (V ∩ U)` exactly when it
lies in `U`. -/
theorem submoduleOf_π_app_eq_zero_iff (W : X.affineOpens) (s : Γ(V.sheaf, W)) :
    (U.submoduleOf V).π.app W s = 0 ↔ V.ι.app W s ∈ U.submodule W := by
  rw [π_app_eq_zero_iff, sections_eq, submodule_submoduleOf, Submodule.mem_comap, Hom.appₗ_apply]

variable (h : ∀ W, U.submodule W ≤ V.submodule W)

/-- The inclusion between the sheaves of two nested families of affine submodules. -/
def inclusion : U.sheaf ⟶ V.sheaf :=
  SheafOfModules.Submodule.homOfLE <| SheafOfModules.Submodule.le_iff.mpr fun W ↦ by
    rw [U.submoduleSheaf_obj, V.submoduleSheaf_obj]
    intro s hs
    exact V.mem_sections_iff.mpr fun A i ↦ h A (U.mem_sections_iff.mp hs A i)

/-- The inclusion is compatible with both maps into the ambient sheaf. -/
@[reassoc (attr := simp)]
theorem inclusion_ι : U.inclusion V h ≫ V.ι = U.ι := by
  unfold inclusion ι
  exact SheafOfModules.Submodule.homOfLE_ι _

instance : Mono (U.inclusion V h) := mono_of_mono_fac (U.inclusion_ι V h)

/-- The inclusion does not change the image of a section in the ambient module. -/
@[simp] theorem ι_app_inclusion_app (W : X.Opens) (s : Γ(U.sheaf, W)) :
    V.ι.app W ((U.inclusion V h).app W s) = U.ι.app W s := by
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, inclusion_ι]

/-- A family's inclusion into itself is the identity. -/
@[simp] theorem inclusion_self : U.inclusion U (fun _ ↦ le_rfl) = 𝟙 U.sheaf := by
  rw [← cancel_mono U.ι, inclusion_ι, Category.id_comp]

/-- Inclusions of nested families compose. -/
@[reassoc (attr := simp)]
theorem inclusion_inclusion (T : M.AffineSubmoduleData) (k : ∀ W, V.submodule W ≤ T.submodule W) :
    U.inclusion V h ≫ V.inclusion T k = U.inclusion T (fun W ↦ (h W).trans (k W)) := by
  rw [← cancel_mono T.ι]
  simp only [Category.assoc, inclusion_ι]

/-- Inclusion followed by projection to the subquotient is zero. -/
@[reassoc (attr := simp)]
theorem inclusion_π : U.inclusion V h ≫ (U.submoduleOf V).π = 0 :=
  (U.comp_submoduleOf_π_eq_zero_iff V _).mpr (by rw [inclusion_ι, U.ι_π])

/-- For nested affine submodules the original sheaf of `U` is the kernel of `V ⟶ V/U`. -/
theorem shortExact_subquotient : (ShortComplex.mk _ _ (U.inclusion_π V h)).ShortExact := by
  refine ⟨ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ (U.inclusion_π V h)
    fun g hg ↦ ?_)⟩
  have hg' := (U.comp_submoduleOf_π_eq_zero_iff V g).mp hg
  refine ⟨U.exact_ι_π.lift (g ≫ V.ι) hg', ?_⟩
  rw [← cancel_mono V.ι, Category.assoc, inclusion_ι]
  exact U.exact_ι_π.lift_f _ _

/-- The morphism of subquotients `V / (V ∩ U) ⟶ V' / (V' ∩ U')` induced by the inclusion `V ≤ V'`,
when `V ∩ U` lies in `U'`. -/
def subquotientMap (U V U' V' : M.AffineSubmoduleData)
    (hU : ∀ W, U.submodule W ⊓ V.submodule W ≤ U'.submodule W)
    (hV : ∀ W, V.submodule W ≤ V'.submodule W) :
    (U.submoduleOf V).quotient ⟶ (U'.submoduleOf V').quotient :=
  quotientMap _ _ (V.inclusion V' hV) fun W s hs ↦ by
    simp only [submodule_submoduleOf, Submodule.mem_comap, Hom.appₗ_apply,
      ι_app_inclusion_app] at hs ⊢
    exact hU W ⟨hs, V.ι_app_mem_submodule W s⟩

variable {U V} {U' V' : M.AffineSubmoduleData}
  (hU : ∀ W, U.submodule W ⊓ V.submodule W ≤ U'.submodule W)
  (hV : ∀ W, V.submodule W ≤ V'.submodule W)

/-- The induced morphism of subquotients is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem π_subquotientMap :
    (U.submoduleOf V).π ≫ subquotientMap U V U' V' hU hV =
      V.inclusion V' hV ≫ (U'.submoduleOf V').π :=
  π_quotientMap _

/-- The induced morphism of subquotients `V / (V ∩ U) ⟶ V' / (V' ∩ U')` is a monomorphism when
`U' ∩ V` lies in `U`. -/
theorem mono_subquotientMap (hinf : ∀ W, U'.submodule W ⊓ V.submodule W ≤ U.submodule W) :
    Mono (subquotientMap U V U' V' hU hV) :=
  mono_quotientMap _ fun W s hs ↦ by
    simp only [submodule_submoduleOf, Submodule.mem_comap, Hom.appₗ_apply,
      ι_app_inclusion_app] at hs ⊢
    exact hinf W ⟨hs, V.ι_app_mem_submodule W s⟩

end Subquotient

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

end Quasicoherent

end AffineSubmoduleData

namespace Hom

variable {M} {N Q : X.Modules} [M.IsQuasicoherent] (f : M ⟶ N)

/-- The ranges on affine opens form compatible submodule data when the source is
quasi-coherent. If the target is also quasi-coherent, `AffineSubmoduleData.sheaf`
turns this family into a quasi-coherent subsheaf. -/
def affineRange : N.AffineSubmoduleData where
  submodule U := LinearMap.range (f.appₗ U)
  submodule_eq_span {U V} h := by
    let _ := Scheme.restrictionAlgebra h
    let _ := M.restrictionModule h
    have _ := M.isScalarTower_restriction h
    have hA := DFunLike.congr_fun (Scheme.algebraMap_restrictionAlgebra h)
    have hs :=
      (M.isBaseChange_sectionsRestrictionLinearMap U.property V.property h hA).span_range_eq_top
    rw [LinearMap.range_eq_map, ← hs, Submodule.map_span]
    apply congrArg (Submodule.span _)
    rw [LinearMap.coe_range, ← Set.range_comp, ← Set.range_comp]
    apply congrArg Set.range
    funext s
    simp only [Function.comp_apply, sectionsRestrictionLinearMap_apply, Hom.appₗ_apply,
      Hom.naturality_apply]

/-- On an affine open the prescribed submodule is the range of the map on sections. -/
@[simp]
theorem affineRange_submodule (U : X.affineOpens) :
    f.affineRange.submodule U = LinearMap.range (f.appₗ U) :=
  (rfl)

/-- A section over an affine open belongs to the range exactly when it has a preimage
over the same open. -/
theorem mem_affineRange_submodule_iff (U : X.affineOpens) (s : Γ(N, U)) :
    s ∈ f.affineRange.submodule U ↔ ∃ t : Γ(M, U), f.app U t = s := by
  rw [affineRange_submodule, LinearMap.mem_range]
  simp only [Hom.appₗ_apply]

/-- The image of a section over an affine open belongs to the prescribed submodule. -/
theorem app_mem_affineRange_submodule (U : X.affineOpens) (s : Γ(M, U)) :
    f.app U s ∈ f.affineRange.submodule U :=
  (f.mem_affineRange_submodule_iff U _).mpr ⟨s, rfl⟩

variable [N.IsQuasicoherent] {g : N ⟶ Q}

/-- The quotient projection by the affine ranges kills the given morphism. -/
@[reassoc (attr := simp)]
theorem comp_affineRange_π_eq_zero : f ≫ f.affineRange.π = 0 :=
  (f.affineRange.comp_π_eq_zero_iff _).mpr f.app_mem_affineRange_submodule

/-- The factorization of a morphism through the subsheaf of its affine ranges. -/
def toAffineRange : M ⟶ f.affineRange.sheaf :=
  Abelian.monoLift f.affineRange.ι f f.comp_affineRange_π_eq_zero

/-- Composing the factorization with the inclusion recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem toAffineRange_ι : f.toAffineRange ≫ f.affineRange.ι = f :=
  Abelian.monoLift_comp _ _ _

/-- On any open, including a section of the affine range obtained from `s`
recovers the image of `s` under the original map. -/
@[simp]
theorem toAffineRange_app_ι (W : X.Opens) (s : Γ(M, W)) :
    f.affineRange.ι.app W (f.toAffineRange.app W s) = f.app W s := by
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, f.toAffineRange_ι]

/-- The map onto the affine range is an epimorphism since it is surjective on sections
over every affine open. -/
instance epi_toAffineRange : Epi f.toAffineRange :=
  Hom.epi_of_surjective_on_affineOpens _ fun U hU s ↦ by
    obtain ⟨t, ht⟩ := (f.mem_affineRange_submodule_iff ⟨U, hU⟩ _).mp
      (f.affineRange.ι_app_mem_submodule ⟨U, hU⟩ s)
    refine ⟨t, f.affineRange.ι_app_injective U ?_⟩
    exact (f.toAffineRange_app_ι U t).trans ht

/-- Any map killing `f` also kills the inclusion of its affine ranges. -/
theorem affineRange_ι_comp_eq_zero (h : f ≫ g = 0) : f.affineRange.ι ≫ g = 0 := by
  apply zero_of_epi_comp f.toAffineRange
  rw [toAffineRange_ι_assoc, h]

/-- Factor a morphism through the subsheaf given by the ranges on affine opens.
The definition is exposed and implicitly reducible so that its object `I` agrees with
the subsheaf in the types of the simplified maps `m` and `e`. -/
@[expose, implicit_reducible, simps]
def affineRangeMonoFactorization : MonoFactorisation f where
  I := f.affineRange.sheaf
  m := f.affineRange.ι
  e := f.toAffineRange
  fac := f.toAffineRange_ι

/-- The affine ranges realize the image in the category of all modules on the scheme. -/
def affineRangeIsImage : IsImage f.affineRangeMonoFactorization :=
  StrongEpiMonoFactorisation.toMonoIsImage
    { toMonoFactorisation := f.affineRangeMonoFactorization
      e_strong_epi := strongEpi_of_epi f.toAffineRange }

/-- The map to the affine range followed by the lift to another factorization `F'` is `F'.e`.
This is `IsImage.fac_lift` with the map `e` of the affine range simplified. -/
@[reassoc (attr := simp)]
theorem toAffineRange_affineRangeIsImage_lift (F' : MonoFactorisation f) :
    f.toAffineRange ≫ f.affineRangeIsImage.lift F' = F'.e :=
  f.affineRangeIsImage.fac_lift F'

/-- For any image `F'` of `f`, the lift to the affine range followed by the inclusion is `F'.m`.
This is `IsImage.lift_fac` with the map `m` of the affine range simplified. -/
@[reassoc (attr := simp)]
theorem isImage_lift_affineRange_ι {F' : MonoFactorisation f} (hF' : IsImage F') :
    hF'.lift f.affineRangeMonoFactorization ≫ f.affineRange.ι = F'.m :=
  hF'.lift_fac f.affineRangeMonoFactorization

/-- A monomorphism identifies its source with the subsheaf of its affine ranges. -/
instance isIso_toAffineRange [Mono f] : IsIso f.toAffineRange := by
  have : Mono f.toAffineRange := mono_of_mono_fac f.toAffineRange_ι
  exact isIso_of_mono_of_epi _

/-- For a monomorphism, the inverse from the affine range to the source followed
by the original map is the inclusion of the range. -/
@[reassoc (attr := simp)]
theorem inv_toAffineRange_comp [Mono f] : inv f.toAffineRange ≫ f = f.affineRange.ι :=
  (IsIso.inv_comp_eq _).mpr f.toAffineRange_ι.symm

/-- The projection onto the quotient by the affine ranges is a cokernel of `f`. -/
def affineRangeQuotientIsCokernel :
    IsColimit (CokernelCofork.ofπ f.affineRange.π f.comp_affineRange_π_eq_zero) :=
  isCokernelEpiComp f.affineRange.isColimit f.toAffineRange f.toAffineRange_ι.symm

variable {h : f ≫ g = 0} (hg : IsColimit (CokernelCofork.ofπ g h))

/-- Comparison with any specified cokernel, without a monomorphism hypothesis. -/
def affineRangeQuotientIso : f.affineRange.quotient ≅ Q :=
  f.affineRangeQuotientIsCokernel.coconePointUniqueUpToIso hg

/-- The comparison from the quotient by the affine range to the specified cokernel
carries the quotient projection to `g`. -/
@[reassoc (attr := simp)]
theorem π_affineRangeQuotientIso_hom :
    f.affineRange.π ≫ (f.affineRangeQuotientIso hg).hom = g :=
  f.affineRangeQuotientIsCokernel.comp_coconePointUniqueUpToIso_hom hg .one

/-- The inverse comparison carries the specified cokernel map `g` to the projection
onto the quotient by the affine range. -/
@[reassoc (attr := simp)]
theorem comp_affineRangeQuotientIso_inv :
    g ≫ (f.affineRangeQuotientIso hg).inv = f.affineRange.π :=
  f.affineRangeQuotientIsCokernel.comp_coconePointUniqueUpToIso_inv hg .one

end Hom

/-- Taking affine ranges of the inclusion recovers the original affine submodule data. -/
@[simp]
theorem AffineSubmoduleData.affineRange_ι {N : X.Modules} [N.IsQuasicoherent]
    (D : N.AffineSubmoduleData) : D.ι.affineRange = D := by
  apply AffineSubmoduleData.ext
  funext U
  rw [Hom.affineRange_submodule, D.range_ι_appₗ, D.sections_eq]

end AlgebraicGeometry.Scheme.Modules

end
