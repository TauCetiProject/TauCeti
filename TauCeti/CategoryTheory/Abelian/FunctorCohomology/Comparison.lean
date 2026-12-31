/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Exact.LongSequence
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction
public import TauCeti.Algebra.Homology.Ext.Map.Precomp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom

/-!
# Comparisons between cohomology theories of functors

Let `F : C ⥤ AddCommGrpCat` and `F' : C' ⥤ AddCommGrpCat` be coefficient functors on two
categories. A *comparison* from `F` to `F'` is a functor `φ : C' ⥤ C` with a natural
transformation `β : φ ⋙ F ⟶ F'`. For functors `N : C ⥤ AddCommGrpCat`, `N' : C' ⥤ AddCommGrpCat`
and a map `α : N' ⟶ φ ⋙ N` it gives the homomorphisms

`Extⁿ(N, F) ⟶ Extⁿ(φ ⋙ N, φ ⋙ F) ⟶ Extⁿ(φ ⋙ N, F') ⟶ Extⁿ(N', F')`

that restrict along `φ` (an exact functor between the categories of functors), push forward by `β`
and pull back by `α`. This is `CategoryTheory.Functor.extComparison φ β α n`: the map
`CategoryTheory.Functor.mapExtPrecomp` on `Ext` groups for the restriction functor and `α`, followed
by composition with `β`
(`CategoryTheory.Functor.extComparison_eq_mapExtPrecomp_comp`). The comparison is
*bijective along `α`* (`CategoryTheory.Functor.IsExtComparisonBijective`) if these maps are
bijective in every degree. Isomorphisms give bijective comparisons for the identity functor
(`CategoryTheory.Functor.isExtComparisonBijective_id_of_isIso`), bijective comparisons compose
(`CategoryTheory.Functor.IsExtComparisonBijective.comp`), degree-`0` classes map via
`CategoryTheory.Functor.extComparison_mk₀`, and when the positive-degree `Ext` groups of
`(N, F)` vanish (in particular when `N` is projective) bijectivity reduces to degree `0` together
with vanishing of higher `Ext` on the target
(`CategoryTheory.Functor.isExtComparisonBijective_iff_of_subsingleton_ext`,
`CategoryTheory.Functor.isExtComparisonBijective_iff_of_projective`).

Comparison maps are natural in the source and in the coefficients
(`CategoryTheory.Functor.mk₀_comp_extComparison` and
`CategoryTheory.Functor.extComparison_comp_mk₀`), compose
(`CategoryTheory.Functor.extComparison_extComparison`), reduce to pull-back and push-forward for
the identity functor (`CategoryTheory.Functor.extComparison_id_apply`), and a natural
transformation `η : φ ⟶ ψ` can be moved from the coefficients to the source
(`CategoryTheory.Functor.extComparison_whiskerRight_comp` and
`CategoryTheory.NatTrans.extComparison_whiskerRight`). They commute with the connecting
homomorphisms of short exact sequences of sources
(`CategoryTheory.Functor.extComparison_extClass_comp`). The proofs rest on the corresponding lemmas
on `CategoryTheory.Functor.mapExtPrecomp` and on Mathlib's compatibility of
`CategoryTheory.Abelian.Ext.mapExactFunctor` with composition of classes.

For module-valued coefficients there is also a linear comparison map
(`CategoryTheory.Functor.extComparisonLinearMap`), natural in the source
(`CategoryTheory.Functor.extComparisonLinearMap_natural`): the comparison as an `S`-linear map
between the cohomology groups with their scalar actions, compatible with the connecting
homomorphisms of short exact sequences of coefficients
(`CategoryTheory.Functor.extComparison_comp_extClass`). More generally, for any ring
homomorphism `σ : k →+* K` between semirings and actions `ρ : k →+* End F`, `ρ' : K →+* End F'`
intertwined by `β`, `RingHom.extComparisonSemilinearMap` makes `extComparison` `σ`-semilinear
from `ExtWithAction ρ N n` to `ExtWithAction ρ' N' n` (with `@[simp]` lemmas
`RingHom.toExt_extComparisonSemilinearMap` and `RingHom.extComparisonSemilinearMap_toExt_symm`,
source naturality `RingHom.extComparisonSemilinearMap_natural`, and bijectivity transfer
`RingHom.bijective_extComparisonSemilinearMap_iff`); in particular, for a `k`-algebra `K`,
`CategoryTheory.Functor.extComparisonAlgebraLinearMap` makes `extComparison` `k`-linear from
`G₀`-cohomology to `K`-module cohomology `Ψ`; it is natural in the source
(`CategoryTheory.Functor.extComparisonAlgebraLinearMap_natural`) and is bijective iff
`extComparison` is (`CategoryTheory.Functor.bijective_extComparisonAlgebraLinearMap_iff`).

For bounded-degree and `Type`-valued functor comparisons, this file also provides:

* transport of bijective comparisons across isomorphisms of coefficients
  (`CategoryTheory.Functor.isExtComparisonBijective_iff_of_coeff_iso`,
  `CategoryTheory.Functor.isExtComparisonBijective_whiskerRight_iff_of_iso`);
* transport of `TauCeti.BijectiveUpTo` across commuting isomorphisms
  (`CategoryTheory.Functor.bijectiveUpTo_extComparison_iff_of_iso`);
* the stepwise four-lemma along morphisms of short exact sequences
  (`CategoryTheory.Functor.bijectiveUpTo_extComparison_X₃_of_shortExact`);
* the free-functor comparison morphism `ℤ[Y'] ⟶ φ ⋙ ℤ[Y]`
  (`CategoryTheory.Functor.freeComparisonMap`,
  `CategoryTheory.Functor.freeComparisonMap_app_freeMk`,
  `CategoryTheory.Functor.whiskerRight_comp_freeComparisonMap`); and
* bijectivity of Ext comparisons along indexed coproducts
  (`CategoryTheory.Functor.isExtComparisonBijective_of_coproduct`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/Basic.lean` (declarations `New.Variety.Comparison`,
  `New.Variety.Comparison.pull`, `New.Variety.Comparison.pull_push`,
  `New.Variety.Comparison.id_pull`, `New.Variety.Comparison.pull_whiskerRight`,
  `New.Variety.Comparison.map_pull_eq_pull_map`, `New.Variety.Comparison.pull_trans`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statements are adapted from these declarations,
  with the comparison unbundled into the functor `φ` and the map `β`.
-/

public section

open CategoryTheory Abelian

universe t t' t'' w v u v' u' v'' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {C'' : Type u''} [Category.{v''} C'']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  [HasExt.{t''} (C'' ⥤ AddCommGrpCat.{w})]
  {F G N M : C ⥤ AddCommGrpCat.{w}} {F' G' N' M' : C' ⥤ AddCommGrpCat.{w}}
  {F'' N'' : C'' ⥤ AddCommGrpCat.{w}} {n : ℕ}

/-- The *comparison map* `Extⁿ(N, F) ⟶ Extⁿ(N', F')` of a comparison `(φ, β)` from `F` on `C` to
`F'` on `C'`, along `α : N' ⟶ φ ⋙ N`: restrict a class along `φ`, push it forward by
`β : φ ⋙ F ⟶ F'` and pull it back by `α`. -/
noncomputable def extComparison (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) (n : ℕ) :
    Ext.{t} N F n →+ Ext.{t'} N' F' n :=
  ((Ext.mk₀ β).postcomp N' (add_zero n)).comp
    (((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ).mapExtPrecomp α F n)

/-- The comparison map is the map on `Ext` induced by restriction along `φ` and by `α`, followed by
composition with `β`. -/
lemma extComparison_eq_mapExtPrecomp_comp (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N)
    (x : Ext.{t} N F n) :
    extComparison φ β α n x =
      (((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ).mapExtPrecomp α F n x).comp (Ext.mk₀ β)
        (add_zero n) :=
  (rfl)

/-- The comparison map restricts along `φ`, composes with `β` and precomposes with `α`. -/
lemma extComparison_apply (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) (x : Ext.{t} N F n) :
    extComparison φ β α n x = (Ext.mk₀ α).comp
      ((x.mapExactFunctor ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)).comp (Ext.mk₀ β)
        (add_zero n)) (zero_add n) := by
  rw [extComparison_eq_mapExtPrecomp_comp, mapExtPrecomp_apply, Ext.comp_assoc_of_third_deg_zero]

/-- On a degree-0 class `Ext.mk₀ f`, the comparison map restricts `f` along `φ` and composes with
`α` and `β`. -/
@[simp]
lemma extComparison_mk₀ (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) (f : N ⟶ F) :
    extComparison.{t, t'} φ β α 0 (Ext.mk₀ f) = Ext.mk₀ (α ≫ φ.whiskerLeft f ≫ β) := by
  rw [extComparison_eq_mapExtPrecomp_comp, mapExtPrecomp_mk₀, Ext.mk₀_comp_mk₀, Category.assoc,
    whiskeringLeft_obj_map]

/-- On a degree-0 class `Ext.mk₀ f`, the identity comparison map restricts `f` along `φ`. -/
lemma extComparison_id_mk₀ (φ : C' ⥤ C) (f : N ⟶ F) :
    extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) (𝟙 (φ ⋙ N)) 0 (Ext.mk₀ f) =
      Ext.mk₀ (φ.whiskerLeft f) := by
  simp only [extComparison_mk₀, Category.id_comp, Category.comp_id]

/-- Under `Ext.addEquiv₀`, the degree-0 identity comparison map corresponds to whiskering on the
left by `φ`. -/
lemma extComparison_id_zero_addEquiv₀ (φ : C' ⥤ C) (e : Ext.{t} N F 0) :
    Ext.addEquiv₀ (extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) (𝟙 (φ ⋙ N)) 0 e) =
      φ.whiskerLeft (Ext.addEquiv₀ e) := by
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective e
  rw [Ext.addEquiv₀_symm_apply, extComparison_id_mk₀, ← Ext.addEquiv₀_symm_apply,
    ← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- A comparison `(φ, β)` is *bijective along* `α` if its comparison maps are bijective in every
degree. -/
def IsExtComparisonBijective (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) : Prop :=
  ∀ n : ℕ, Function.Bijective (extComparison.{t, t'} φ β α n)

/-- A comparison is bijective along `α` if and only if its comparison maps are bijective in
every degree. This is the defining property of `IsExtComparisonBijective`, stated as an
`Iff` so that it can be used from other modules. -/
theorem isExtComparisonBijective_iff (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) :
    IsExtComparisonBijective φ β α ↔
      ∀ n : ℕ, Function.Bijective (extComparison φ β α n) :=
  Iff.rfl

/-- A bijective comparison induces a bijection in every degree `n`. -/
lemma IsExtComparisonBijective.bijective {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'} {α : N' ⟶ φ ⋙ N}
    (h : IsExtComparisonBijective.{t, t'} φ β α) (n : ℕ) :
    Function.Bijective (extComparison.{t, t'} φ β α n) :=
  h n

/-- For the identity functor the comparison map is push-forward along `β` followed by pull-back
along `α`. -/
lemma extComparison_id_apply (β : F ⟶ G) (α : M ⟶ N) (x : Ext.{t} N F n) :
    extComparison (𝟭 C) β α n x =
      (Ext.mk₀ α).comp (x.comp (Ext.mk₀ β) (add_zero n)) (zero_add n) := by
  -- `Ext.id_mapExactFunctor` is stated for `𝟭 (C ⥤ AddCommGrpCat)`, which is
  -- `(whiskeringLeft C C _).obj (𝟭 C)` by `rfl` (Mathlib's `Functor.whiskeringLeft_obj_id`).
  -- The type of `Ext.mapExactFunctor` depends on the functor, so that equality is used
  -- definitionally here.
  have hid : x.mapExactFunctor ((whiskeringLeft C C AddCommGrpCat.{w}).obj (𝟭 C)) = x :=
    Ext.id_mapExactFunctor x
  rw [extComparison_apply, hid]

/-- For the identity functor, isomorphisms `β` and `α` give a bijective comparison: its inverse
is the comparison along their inverses. -/
lemma isExtComparisonBijective_id_of_isIso (β : F ⟶ G) (α : M ⟶ N) [IsIso β] [IsIso α] :
    IsExtComparisonBijective.{t, t} (𝟭 C) β α := fun n ↦ by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨extComparison (𝟭 C) (CategoryTheory.inv β) (CategoryTheory.inv α) n, fun x ↦ ?_,
      fun x ↦ ?_⟩ <;>
  simp only [extComparison_id_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, IsIso.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_mk₀_id]

/-- Comparison maps are natural in the source: if `a' : M' ⟶ N'` lies over `γ : M ⟶ N`, in the
sense that `a' ≫ a = b ≫ φ.whiskerLeft γ`, then pulling back along `a'` after the comparison map
along `a` is the comparison map along `b` after pulling back along `γ`. -/
lemma mk₀_comp_extComparison (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {a' : M' ⟶ N'} {a : N' ⟶ φ ⋙ N}
    {γ : M ⟶ N} {b : M' ⟶ φ ⋙ M} (h : a' ≫ a = b ≫ φ.whiskerLeft γ) (x : Ext.{t} N F n) :
    (Ext.mk₀ a').comp (extComparison φ β a n x) (zero_add n) =
      extComparison φ β b n ((Ext.mk₀ γ).comp x (zero_add n)) := by
  rw [extComparison_eq_mapExtPrecomp_comp, extComparison_eq_mapExtPrecomp_comp,
    mapExtPrecomp_mk₀_comp, ← Ext.comp_assoc_of_third_deg_zero, mk₀_comp_mapExtPrecomp, h,
    whiskeringLeft_obj_map]

/-- Pulling back an `Ext` comparison map along `a' : M' ⟶ N'` equals the comparison map along
the composite `a' ≫ a`. -/
lemma mk₀_comp_extComparison_comp (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    (a' : M' ⟶ N') (a : N' ⟶ φ ⋙ N) (x : Ext.{t} N F n) :
    (Ext.mk₀ a').comp (extComparison φ β a n x) (zero_add n) =
      extComparison φ β (a' ≫ a) n x := by
  rw [extComparison_eq_mapExtPrecomp_comp, extComparison_eq_mapExtPrecomp_comp,
    ← Ext.comp_assoc_of_third_deg_zero, mk₀_comp_mapExtPrecomp]

/-- Comparison maps are natural in the coefficients: if `γ : F ⟶ G` and `γ' : F' ⟶ G'` are
compatible with `β` and `β'`, in the sense that `φ.whiskerLeft γ ≫ β' = β ≫ γ'`, then the
comparison map for `β'` after pushing forward along `γ` is pushing forward along `γ'` after the
comparison map for `β`. -/
lemma extComparison_comp_mk₀ (φ : C' ⥤ C) {β : φ ⋙ F ⟶ F'} {β' : φ ⋙ G ⟶ G'} {γ : F ⟶ G}
    {γ' : F' ⟶ G'} (h : φ.whiskerLeft γ ≫ β' = β ≫ γ') (α : N' ⟶ φ ⋙ N) (x : Ext.{t} N F n) :
    extComparison φ β' α n (x.comp (Ext.mk₀ γ) (add_zero n)) =
      (extComparison φ β α n x).comp (Ext.mk₀ γ') (add_zero n) := by
  rw [extComparison_eq_mapExtPrecomp_comp, extComparison_eq_mapExtPrecomp_comp,
    mapExtPrecomp_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, whiskeringLeft_obj_map, h]

/-- If `φ : C' ⥤ C` and `α : N' ⟶ φ ⋙ N` induce bijective comparison maps on `F` and `G`, and
`φ.whiskerLeft β` is an isomorphism, then pushforward along `β` on `Extⁿ(N, -)` is bijective. -/
theorem bijective_postcomp_of_extComparison_bijective (φ : C' ⥤ C)
    (α : N' ⟶ φ ⋙ N) (β : F ⟶ G) [IsIso (φ.whiskerLeft β)] (n : ℕ)
    (hF : Function.Bijective (extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) α n))
    (hG : Function.Bijective (extComparison.{t, t'} φ (𝟙 (φ ⋙ G)) α n)) :
    Function.Bijective ((Ext.mk₀ β).postcomp N (add_zero n)) := by
  have hcomm : extComparison.{t, t'} φ (𝟙 (φ ⋙ G)) α n ∘ (Ext.mk₀ β).postcomp N (add_zero n) =
      (Ext.mk₀ (φ.whiskerLeft β)).postcomp N' (add_zero n) ∘
        extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) α n := by
    ext x
    exact extComparison_comp_mk₀ φ (by simp) α x
  have hpost_eq : (extComparison.{t', t'} (𝟭 C') (φ.whiskerLeft β) (𝟙 N') n : _ → _) =
      (Ext.mk₀ (φ.whiskerLeft β)).postcomp N' (add_zero n) := by
    ext x
    simp [extComparison_id_apply, Ext.postcomp]
  have hpost : Function.Bijective ((Ext.mk₀ (φ.whiskerLeft β)).postcomp N' (add_zero n)) :=
    hpost_eq ▸ (isExtComparisonBijective_id_of_isIso (φ.whiskerLeft β) (𝟙 N')).bijective n
  exact (hG.of_comp_iff' _).mp (hcomm ▸ hpost.comp hF)

/-- Comparison maps compose: the comparison map of `(ψ, β')` along `α'` after that of `(φ, β)`
along `α` is the comparison map of the composite `(ψ ⋙ φ, ψ.whiskerLeft β ≫ β')` along
`α' ≫ ψ.whiskerLeft α`. -/
lemma extComparison_extComparison (φ : C' ⥤ C) (ψ : C'' ⥤ C') (β : φ ⋙ F ⟶ F')
    (β' : ψ ⋙ F' ⟶ F'') (α : N' ⟶ φ ⋙ N) (α' : N'' ⟶ ψ ⋙ N') (x : Ext.{t} N F n) :
    extComparison ψ β' α' n (extComparison φ β α n x) =
      extComparison (ψ ⋙ φ) (ψ.whiskerLeft β ≫ β') (α' ≫ ψ.whiskerLeft α) n x := by
  -- `mapExtPrecomp_mapExtPrecomp` is stated for the composite of the two restriction functors,
  -- which is `(whiskeringLeft C'' C _).obj (ψ ⋙ φ)` by `rfl` (Mathlib's
  -- `Functor.whiskeringLeft_obj_comp`).
  -- The type of `mapExtPrecomp` depends on the functor, so that equality is used definitionally
  -- here.
  have h : ((whiskeringLeft C'' C' AddCommGrpCat.{w}).obj ψ).mapExtPrecomp α' (φ ⋙ F) n
      (((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ).mapExtPrecomp α F n x) =
      ((whiskeringLeft C'' C AddCommGrpCat.{w}).obj (ψ ⋙ φ)).mapExtPrecomp
        (α' ≫ ψ.whiskerLeft α) F n x :=
    mapExtPrecomp_mapExtPrecomp ((whiskeringLeft C' C _).obj φ) α
      ((whiskeringLeft C'' C' _).obj ψ) α' x
  simp only [extComparison_eq_mapExtPrecomp_comp, mapExtPrecomp_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, whiskeringLeft_obj_map]
  exact congrArg (fun y ↦ y.comp (Ext.mk₀ (ψ.whiskerLeft β ≫ β')) (add_zero n)) h

/-- Bijective comparisons compose: if `(φ, β)` is bijective along `α` and `(ψ, β')` is bijective
along `α'`, the composite `(ψ ⋙ φ, ψ.whiskerLeft β ≫ β')` is bijective along
`α' ≫ ψ.whiskerLeft α`. -/
lemma IsExtComparisonBijective.comp {φ : C' ⥤ C} {ψ : C'' ⥤ C'} {β : φ ⋙ F ⟶ F'}
    {β' : ψ ⋙ F' ⟶ F''} {α : N' ⟶ φ ⋙ N} {α' : N'' ⟶ ψ ⋙ N'}
    (h : IsExtComparisonBijective.{t, t'} φ β α) (h' : IsExtComparisonBijective.{t', t''} ψ β' α') :
    IsExtComparisonBijective.{t, t''} (ψ ⋙ φ) (ψ.whiskerLeft β ≫ β') (α' ≫ ψ.whiskerLeft α) :=
  fun n ↦ by
    have : ⇑(extComparison.{t, t''} (ψ ⋙ φ) (ψ.whiskerLeft β ≫ β') (α' ≫ ψ.whiskerLeft α) n) =
        extComparison ψ β' α' n ∘ extComparison φ β α n :=
      funext fun x ↦ (extComparison_extComparison φ ψ β β' α α' x).symm
    rw [this]
    exact (h' n).comp (h n)

/-- A natural transformation `η : φ ⟶ ψ` can be moved from the coefficients to the source: the
comparison map of `(φ, F.whiskerRight η ≫ β)` along `α` is that of `(ψ, β)` along
`α ≫ N.whiskerRight η`. -/
lemma extComparison_whiskerRight_comp {φ ψ : C' ⥤ C} (η : φ ⟶ ψ) (β : ψ ⋙ F ⟶ F')
    (α : N' ⟶ φ ⋙ N) (x : Ext.{t} N F n) :
    extComparison φ (whiskerRight η F ≫ β) α n x =
      extComparison ψ β (α ≫ whiskerRight η N) n x := by
  have h : (((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ).mapExtPrecomp α F n x).comp
      (Ext.mk₀ (whiskerRight η F)) (add_zero n) =
      ((whiskeringLeft C' C AddCommGrpCat.{w}).obj ψ).mapExtPrecomp (α ≫ whiskerRight η N) F n x :=
    mapExtPrecomp_comp_mk₀_natTransApp _ α ((whiskeringLeft C' C AddCommGrpCat.{w}).map η) x
  rw [extComparison_eq_mapExtPrecomp_comp, extComparison_eq_mapExtPrecomp_comp,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, h]

/-- A coefficient push `F ⟶ T ⋙ F ⟶ G` through a natural transformation `η : 𝟭 C ⟶ T` vanishes on
`Ext` from `N` when `η` vanishes on `N`. -/
lemma postcomp_mk₀_eq_zero_of_whiskerRight_eq_zero {T : C ⥤ C} (η : 𝟭 C ⟶ T) (β : T ⋙ F ⟶ G)
    (hN : whiskerRight η N = 0) (x : Ext.{t} N F n) :
    x.comp (Ext.mk₀ (whiskerRight η F ≫ β)) (add_zero n) = 0 := by
  have h := extComparison_whiskerRight_comp (φ := 𝟭 C) η β (𝟙 N) x
  rw [extComparison_id_apply, Ext.mk₀_id_comp, hN, Limits.comp_zero, extComparison_apply,
    Ext.mk₀_zero, Ext.zero_comp] at h
  exact h

/-- The comparison along a pure right-whiskered natural transformation `whiskerRight η F` agrees
with the comparison for `(ψ, 𝟙 (ψ ⋙ F))` along `α ≫ whiskerRight η N`. -/
lemma _root_.CategoryTheory.NatTrans.extComparison_whiskerRight {φ ψ : C' ⥤ C} (η : φ ⟶ ψ)
    (α : N' ⟶ φ ⋙ N) (x : Ext.{t} N F n) :
    extComparison φ (whiskerRight η F) α n x =
      extComparison ψ (𝟙 (ψ ⋙ F)) (α ≫ whiskerRight η N) n x := by
  simpa only [Category.comp_id] using
    extComparison_whiskerRight_comp η (𝟙 (ψ ⋙ F)) α x

/-- When the positive-degree `Ext` groups `Ext^{n+1}(N, F)` vanish, a comparison `(φ, β)` is
bijective along `α` if and only if the degree-`0` map `f ↦ α ≫ φ.whiskerLeft f ≫ β` is bijective
and `Ext^{n+1}(N', F')` vanishes for all `n`. -/
lemma isExtComparisonBijective_iff_of_subsingleton_ext
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N)
    (h : ∀ n : ℕ, Subsingleton (Ext.{t} N F (n + 1))) :
    IsExtComparisonBijective.{t, t'} φ β α ↔
      Function.Bijective (fun f : N ⟶ F ↦ α ≫ φ.whiskerLeft f ≫ β) ∧
        ∀ n : ℕ, Subsingleton (Ext.{t'} N' F' (n + 1)) := by
  rw [IsExtComparisonBijective]
  refine Nat.and_forall_add_one.symm.trans (and_congr ?_ (forall_congr' fun n ↦ ?_))
  · have hsq :
        extComparison.{t, t'} φ β α 0 ∘ (Ext.mk₀ : (N ⟶ F) → Ext.{t} N F 0) =
          Ext.mk₀ ∘ (fun f : N ⟶ F ↦ α ≫ φ.whiskerLeft f ≫ β) :=
      funext fun f ↦ extComparison_mk₀ φ β α f
    have hmk₀ : Function.Bijective (Ext.mk₀ : (N ⟶ F) → Ext.{t} N F 0) :=
      Ext.homEquiv₀.symm.bijective
    have hmk₀' : Function.Bijective (Ext.mk₀ : (N' ⟶ F') → Ext.{t'} N' F' 0) :=
      Ext.homEquiv₀.symm.bijective
    rw [← hmk₀.of_comp_iff, hsq, hmk₀'.of_comp_iff']
  · have := h n
    exact ⟨fun hbij ↦ hbij.surjective.subsingleton, fun _ ↦ Function.bijective_of_subsingleton' _⟩

/-- When the source functor `N` is projective, a comparison `(φ, β)` is bijective along `α` if and
only if the degree-`0` map `f ↦ α ≫ φ.whiskerLeft f ≫ β` is bijective and `Ext^{n+1}(N', F')`
vanishes for all `n`. -/
lemma isExtComparisonBijective_iff_of_projective [Projective N]
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) :
    IsExtComparisonBijective.{t, t'} φ β α ↔
      Function.Bijective (fun f : N ⟶ F ↦ α ≫ φ.whiskerLeft f ≫ β) ∧
        ∀ n : ℕ, Subsingleton (Ext.{t'} N' F' (n + 1)) :=
  isExtComparisonBijective_iff_of_subsingleton_ext φ β α (Ext.subsingleton_of_projective N F)

/-- If restriction along `φ : C' ⥤ C` admits an exact left adjoint `L` and `e : L.obj M' ≅ N` is
an isomorphism compatible with `α : M' ⟶ φ ⋙ N` via the adjunction unit, then `(φ, 𝟙 (φ ⋙ F))`
is a bijective comparison along `α`. -/
lemma isExtComparisonBijective_of_leftAdjoint_iso
    (φ : C' ⥤ C) {L : (C' ⥤ AddCommGrpCat.{w}) ⥤ (C ⥤ AddCommGrpCat.{w})}
    (adj : L ⊣ (whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)
    [Limits.PreservesFiniteLimits L]
    (e : L.obj M' ≅ N) {α : M' ⟶ φ ⋙ N}
    (hα : adj.unit.app M' ≫ φ.whiskerLeft e.hom = α) :
    IsExtComparisonBijective.{t, t'} φ (𝟙 (φ ⋙ F)) α := fun n ↦ by
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  have hcomp : ⇑(extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) α n) =
      ⇑(adj.extEquiv (X := M') (Y := F) (n := n)) ∘
        ⇑(extComparison.{t, t} (𝟭 C) (𝟙 F) e.hom n) := by
    ext β
    rw [Function.comp_apply, extComparison_id_apply, extComparison_apply,
      Adjunction.extEquiv_apply]
    simp only [whiskeringLeft_obj_obj, Ext.comp_mk₀_id, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      whiskeringLeft_obj_map, hα]
  rw [hcomp]
  exact adj.extEquiv.bijective.comp (isExtComparisonBijective_id_of_isIso (𝟙 F) e.hom n)

section SemilinearComparison

variable {k K : Type*} [Semiring k] [Semiring K]

/-- Given semiring actions `ρ : k →+* End F` and `ρ' : K →+* End F'` and a natural transformation
`β : φ ⋙ F ⟶ F'` intertwining `ρ a` with `ρ' (σ a)` along a ring homomorphism `σ : k →+* K`,
the Ext comparison map lifts to a `σ`-semilinear map
`ExtWithAction ρ N n →ₛₗ[σ] ExtWithAction ρ' N' n`. -/
noncomputable def _root_.RingHom.extComparisonSemilinearMap (σ : k →+* K) {φ : C' ⥤ C}
    {ρ : k →+* End F} {ρ' : K →+* End F'}
    (β : φ ⋙ F ⟶ F')
    (hβ : ∀ a : k, φ.whiskerLeft (ρ a).asHom ≫ β = β ≫ (ρ' (σ a)).asHom)
    (α : N' ⟶ φ ⋙ N) (n : ℕ) :
    TauCeti.Abelian.ExtWithAction ρ N n →ₛₗ[σ]
      TauCeti.Abelian.ExtWithAction ρ' N' n where
  toFun x := (TauCeti.Abelian.ExtWithAction.toExt ρ').symm
    (Functor.extComparison φ β α n (TauCeti.Abelian.ExtWithAction.toExt ρ x))
  map_add' x y := by simp only [_root_.map_add]
  map_smul' a x := by
    rw [TauCeti.Abelian.ExtWithAction.smul_toExt_symm,
      TauCeti.Abelian.ExtWithAction.toExt_smul,
      Functor.extComparison_comp_mk₀ φ (hβ a) α _]

/-- Under `ExtWithAction.toExt`, `σ.extComparisonSemilinearMap` agrees with `extComparison`. -/
@[simp]
lemma _root_.RingHom.toExt_extComparisonSemilinearMap (σ : k →+* K) {φ : C' ⥤ C}
    {ρ : k →+* End F} {ρ' : K →+* End F'}
    (β : φ ⋙ F ⟶ F')
    (hβ : ∀ a : k, φ.whiskerLeft (ρ a).asHom ≫ β = β ≫ (ρ' (σ a)).asHom)
    (α : N' ⟶ φ ⋙ N) (n : ℕ)
    (x : TauCeti.Abelian.ExtWithAction ρ N n) :
    TauCeti.Abelian.ExtWithAction.toExt ρ' (σ.extComparisonSemilinearMap β hβ α n x) =
      Functor.extComparison φ β α n (TauCeti.Abelian.ExtWithAction.toExt ρ x) :=
  (TauCeti.Abelian.ExtWithAction.toExt ρ').apply_symm_apply _

/-- On a class coming from an `Ext` group via `toExt.symm`, `σ.extComparisonSemilinearMap` is
`extComparison` followed by `toExt.symm`. -/
@[simp]
lemma _root_.RingHom.extComparisonSemilinearMap_toExt_symm (σ : k →+* K) {φ : C' ⥤ C}
    {ρ : k →+* End F} {ρ' : K →+* End F'}
    (β : φ ⋙ F ⟶ F')
    (hβ : ∀ a : k, φ.whiskerLeft (ρ a).asHom ≫ β = β ≫ (ρ' (σ a)).asHom)
    (α : N' ⟶ φ ⋙ N) (n : ℕ)
    (y : Ext N F n) :
    σ.extComparisonSemilinearMap β hβ α n
        ((TauCeti.Abelian.ExtWithAction.toExt ρ).symm y) =
      (TauCeti.Abelian.ExtWithAction.toExt ρ').symm (Functor.extComparison φ β α n y) := by
  apply (TauCeti.Abelian.ExtWithAction.toExt ρ').injective
  rw [σ.toExt_extComparisonSemilinearMap, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Naturality of `σ.extComparisonSemilinearMap` in the source functors. -/
lemma _root_.RingHom.extComparisonSemilinearMap_natural (σ : k →+* K) {φ : C' ⥤ C}
    {ρ : k →+* End F} {ρ' : K →+* End F'}
    (β : φ ⋙ F ⟶ F')
    (hβ : ∀ a : k, φ.whiskerLeft (ρ a).asHom ≫ β = β ≫ (ρ' (σ a)).asHom)
    {f₀ : M ⟶ N} {f : M' ⟶ N'} {α₁ : N' ⟶ φ ⋙ N} {α₂ : M' ⟶ φ ⋙ M}
    (h : f ≫ α₁ = α₂ ≫ φ.whiskerLeft f₀) (n : ℕ)
    (x : TauCeti.Abelian.ExtWithAction ρ N n) :
    σ.extComparisonSemilinearMap β hβ α₂ n
        (TauCeti.Abelian.ExtWithAction.precompLinearMap ρ (Ext.mk₀ f₀) (zero_add n) x) =
      TauCeti.Abelian.ExtWithAction.precompLinearMap ρ' (Ext.mk₀ f) (zero_add n)
        (σ.extComparisonSemilinearMap β hβ α₁ n x) := by
  apply (TauCeti.Abelian.ExtWithAction.toExt ρ').injective
  rw [σ.toExt_extComparisonSemilinearMap, TauCeti.Abelian.ExtWithAction.toExt_precompLinearMap,
    TauCeti.Abelian.ExtWithAction.toExt_precompLinearMap, σ.toExt_extComparisonSemilinearMap]
  exact (Functor.mk₀_comp_extComparison φ β h (TauCeti.Abelian.ExtWithAction.toExt ρ x)).symm

/-- `σ.extComparisonSemilinearMap` is bijective iff the underlying `extComparison` is. -/
lemma _root_.RingHom.bijective_extComparisonSemilinearMap_iff (σ : k →+* K) {φ : C' ⥤ C}
    {ρ : k →+* End F} {ρ' : K →+* End F'}
    (β : φ ⋙ F ⟶ F')
    (hβ : ∀ a : k, φ.whiskerLeft (ρ a).asHom ≫ β = β ≫ (ρ' (σ a)).asHom)
    (α : N' ⟶ φ ⋙ N) (n : ℕ) :
    Function.Bijective (σ.extComparisonSemilinearMap.{t, t'} β hβ α n) ↔
      Function.Bijective (Functor.extComparison.{t, t'} φ β α n) := by
  have hcomp :
      ⇑(TauCeti.Abelian.ExtWithAction.toExt ρ') ∘
        ⇑(σ.extComparisonSemilinearMap.{t, t'} β hβ α n) =
      ⇑(Functor.extComparison.{t, t'} φ β α n) ∘
        ⇑(TauCeti.Abelian.ExtWithAction.toExt ρ) :=
    funext (σ.toExt_extComparisonSemilinearMap β hβ α n)
  rw [← (TauCeti.Abelian.ExtWithAction.toExt ρ').bijective.of_comp_iff',
    hcomp, (TauCeti.Abelian.ExtWithAction.toExt ρ).bijective.of_comp_iff]

end SemilinearComparison

section LinearComparison

/-! ### Module-valued coefficients -/

variable {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}

/-- The comparison map `Extⁿ(N, Φ) → Extⁿ(N', Φ')` along `φ`, `β` and `α`, as an `S`-linear
map between the cohomology groups with their scalar actions. -/
noncomputable def extComparisonLinearMap {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)
    (n : ℕ) :
    TauCeti.Abelian.ExtWithAction (moduleScalarAction Φ) N n →ₗ[S]
      TauCeti.Abelian.ExtWithAction (moduleScalarAction Φ') N' n :=
  (RingHom.id S).extComparisonSemilinearMap (moduleCoeffMap β)
    (fun _ ↦ whiskerLeft_moduleScalarAction_comp_moduleCoeffMap β) α n

/-- The linear comparison map is the Ext comparison map, under the identification of
cohomology groups with Ext groups. -/
@[simp]
lemma extComparisonLinearMap_apply {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)
    (n : ℕ) (x : TauCeti.Abelian.ExtWithAction (moduleScalarAction Φ) N n) :
    TauCeti.Abelian.ExtWithAction.toExt _ (extComparisonLinearMap β α n x) =
      extComparison φ (moduleCoeffMap β) α n (TauCeti.Abelian.ExtWithAction.toExt _ x) :=
  (RingHom.id S).toExt_extComparisonSemilinearMap (moduleCoeffMap β)
    (fun _ ↦ whiskerLeft_moduleScalarAction_comp_moduleCoeffMap β) α n x

/-- The linear comparison map commutes with the identification of cohomology groups
with Ext groups: on a class coming from an Ext group it is the Ext comparison map. -/
@[simp]
lemma extComparisonLinearMap_toExt_symm {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)
    (n : ℕ) (y : Ext N (moduleCoeff Φ) n) :
    extComparisonLinearMap β α n ((TauCeti.Abelian.ExtWithAction.toExt _).symm y) =
      (TauCeti.Abelian.ExtWithAction.toExt _).symm
        (extComparison φ (moduleCoeffMap β) α n y) :=
  (RingHom.id S).extComparisonSemilinearMap_toExt_symm (moduleCoeffMap β)
    (fun _ ↦ whiskerLeft_moduleScalarAction_comp_moduleCoeffMap β) α n y

/-- Naturality of `extComparisonLinearMap` in the source functors. -/
lemma extComparisonLinearMap_natural {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ')
    {f₀ : M ⟶ N} {f : M' ⟶ N'} {α₁ : N' ⟶ φ ⋙ N} {α₂ : M' ⟶ φ ⋙ M}
    (h : f ≫ α₁ = α₂ ≫ φ.whiskerLeft f₀) (n : ℕ)
    (x : TauCeti.Abelian.ExtWithAction (moduleScalarAction Φ) N n) :
    extComparisonLinearMap β α₂ n
        (TauCeti.Abelian.ExtWithAction.precompLinearMap _ (Ext.mk₀ f₀) (zero_add n) x) =
      TauCeti.Abelian.ExtWithAction.precompLinearMap _ (Ext.mk₀ f) (zero_add n)
        (extComparisonLinearMap β α₁ n x) :=
  (RingHom.id S).extComparisonSemilinearMap_natural (moduleCoeffMap β)
    (fun _ ↦ whiskerLeft_moduleScalarAction_comp_moduleCoeffMap β) h n x

/-- The `S`-linear comparison map on `ExtWithAction` is bijective if and only if the underlying
Ext comparison map on `AddCommGrpCat`-valued coefficients is bijective. -/
lemma bijective_extComparisonLinearMap_iff {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)
    (n : ℕ) :
    Function.Bijective (extComparisonLinearMap.{t, t'} β α n) ↔
      Function.Bijective (extComparison.{t, t'} φ (moduleCoeffMap β) α n) :=
  (RingHom.id S).bijective_extComparisonSemilinearMap_iff (moduleCoeffMap β)
    (fun _ ↦ whiskerLeft_moduleScalarAction_comp_moduleCoeffMap β) α n

/-- `IsExtComparisonBijective` for `moduleCoeffMap β` is equivalent to bijectivity of
`extComparisonLinearMap β α n` in every degree `n`. -/
lemma isExtComparisonBijective_moduleCoeffMap_iff {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N) :
    IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap β) α ↔
      ∀ n, Function.Bijective (extComparisonLinearMap.{t, t'} β α n) := by
  rw [isExtComparisonBijective_iff]
  exact forall_congr' fun n ↦ (bijective_extComparisonLinearMap_iff β α n).symm

end LinearComparison

section AlgebraComparison

/-! ### Module-valued coefficients over an algebra `Algebra k K` -/

variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
variable {G₀ : C ⥤ ModuleCat.{w} k} {Ψ : C' ⥤ ModuleCat.{w} K}

/-- Given a `k`-module-valued coefficient functor `G₀` and a `K`-module-valued coefficient
functor `Ψ` over an algebra `Algebra k K`, a `k`-linear comparison map
`Extⁿ(N, G₀) →ₗ[k] Extⁿ(N', Ψ)` induced by an additive natural transformation
`β : φ ⋙ G₀ ⋙ forget₂ _ _ ⟶ Ψ ⋙ forget₂ _ _` intertwining `k`-scalar multiplication on `G₀` with
`algebraMap k K`-scalar multiplication on `Ψ`. -/
noncomputable def extComparisonAlgebraLinearMap {φ : C' ⥤ C}
    (β : φ ⋙ moduleCoeff G₀ ⟶ moduleCoeff Ψ)
    (hβ : ∀ a : k, φ.whiskerLeft (moduleScalarAction G₀ a).asHom ≫ β =
      β ≫ (moduleScalarAction Ψ (algebraMap k K a)).asHom)
    (α : N' ⟶ φ ⋙ N) (n : ℕ)
    [Module k (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) N' n)]
    [IsScalarTower k K (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) N' n)] :
    TauCeti.Abelian.ExtWithAction (moduleScalarAction G₀) N n →ₗ[k]
      TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) N' n :=
  ((algebraMap k K).extComparisonSemilinearMap β hβ α n).toLinearMapOfCompHom fun a m ↦
    (algebraMap_smul K a m).symm

/-- Under `ExtWithAction.toExt`, `extComparisonAlgebraLinearMap` agrees with `extComparison`. -/
@[simp]
lemma toExt_extComparisonAlgebraLinearMap {φ : C' ⥤ C}
    (β : φ ⋙ moduleCoeff G₀ ⟶ moduleCoeff Ψ)
    (hβ : ∀ a : k, φ.whiskerLeft (moduleScalarAction G₀ a).asHom ≫ β =
      β ≫ (moduleScalarAction Ψ (algebraMap k K a)).asHom)
    (α : N' ⟶ φ ⋙ N) (n : ℕ)
    [Module k (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) N' n)]
    [IsScalarTower k K (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) N' n)]
    (x : TauCeti.Abelian.ExtWithAction (moduleScalarAction G₀) N n) :
    TauCeti.Abelian.ExtWithAction.toExt _ (extComparisonAlgebraLinearMap β hβ α n x) =
      extComparison φ β α n (TauCeti.Abelian.ExtWithAction.toExt _ x) := by
  rw [extComparisonAlgebraLinearMap, LinearMap.coe_toLinearMapOfCompHom]
  exact (algebraMap k K).toExt_extComparisonSemilinearMap β hβ α n x

/-- On a class coming from an `Ext` group via `toExt.symm`, `extComparisonAlgebraLinearMap`
is `extComparison` followed by `toExt.symm`. -/
@[simp]
lemma extComparisonAlgebraLinearMap_toExt_symm {φ : C' ⥤ C}
    (β : φ ⋙ moduleCoeff G₀ ⟶ moduleCoeff Ψ)
    (hβ : ∀ a : k, φ.whiskerLeft (moduleScalarAction G₀ a).asHom ≫ β =
      β ≫ (moduleScalarAction Ψ (algebraMap k K a)).asHom)
    (α : N' ⟶ φ ⋙ N) (n : ℕ)
    [Module k (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) N' n)]
    [IsScalarTower k K (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) N' n)]
    (y : Ext N (moduleCoeff G₀) n) :
    extComparisonAlgebraLinearMap β hβ α n ((TauCeti.Abelian.ExtWithAction.toExt _).symm y) =
      (TauCeti.Abelian.ExtWithAction.toExt _).symm (extComparison φ β α n y) := by
  rw [extComparisonAlgebraLinearMap, LinearMap.coe_toLinearMapOfCompHom]
  exact (algebraMap k K).extComparisonSemilinearMap_toExt_symm β hβ α n y

/-- Naturality of `extComparisonAlgebraLinearMap` in the source functors. -/
lemma extComparisonAlgebraLinearMap_natural {φ : C' ⥤ C}
    (β : φ ⋙ moduleCoeff G₀ ⟶ moduleCoeff Ψ)
    (hβ : ∀ a : k, φ.whiskerLeft (moduleScalarAction G₀ a).asHom ≫ β =
      β ≫ (moduleScalarAction Ψ (algebraMap k K a)).asHom)
    {f₀ : M ⟶ N} {f : M' ⟶ N'} {α₁ : N' ⟶ φ ⋙ N} {α₂ : M' ⟶ φ ⋙ M}
    (h : f ≫ α₁ = α₂ ≫ φ.whiskerLeft f₀) (n : ℕ)
    [Module k (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) N' n)]
    [IsScalarTower k K (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) N' n)]
    [Module k (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) M' n)]
    [IsScalarTower k K (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) M' n)]
    (x : TauCeti.Abelian.ExtWithAction (moduleScalarAction G₀) N n) :
    extComparisonAlgebraLinearMap β hβ α₂ n
        (TauCeti.Abelian.ExtWithAction.precompLinearMap _ (Ext.mk₀ f₀) (zero_add n) x) =
      TauCeti.Abelian.ExtWithAction.precompLinearMap _ (Ext.mk₀ f) (zero_add n)
        (extComparisonAlgebraLinearMap β hβ α₁ n x) := by
  simp only [extComparisonAlgebraLinearMap, LinearMap.coe_toLinearMapOfCompHom]
  exact (algebraMap k K).extComparisonSemilinearMap_natural β hβ h n x

/-- `extComparisonAlgebraLinearMap` is bijective iff the underlying `extComparison` is. -/
lemma bijective_extComparisonAlgebraLinearMap_iff {φ : C' ⥤ C}
    (β : φ ⋙ moduleCoeff G₀ ⟶ moduleCoeff Ψ)
    (hβ : ∀ a : k, φ.whiskerLeft (moduleScalarAction G₀ a).asHom ≫ β =
      β ≫ (moduleScalarAction Ψ (algebraMap k K a)).asHom)
    (α : N' ⟶ φ ⋙ N) (n : ℕ)
    [Module k (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) N' n)]
    [IsScalarTower k K (TauCeti.Abelian.ExtWithAction (moduleScalarAction Ψ) N' n)] :
    Function.Bijective (extComparisonAlgebraLinearMap.{t, t'} β hβ α n) ↔
      Function.Bijective (extComparison.{t, t'} φ β α n) := by
  rw [extComparisonAlgebraLinearMap, LinearMap.coe_toLinearMapOfCompHom]
  exact (algebraMap k K).bijective_extComparisonSemilinearMap_iff β hβ α n

end AlgebraComparison

/-- Bijectivity of `Ext` comparison maps is invariant under compatible natural isomorphisms of
the coefficient functors. -/
lemma isExtComparisonBijective_iff_of_coeff_iso
    {G : C ⥤ AddCommGrpCat.{w}} {G' : C' ⥤ AddCommGrpCat.{w}}
    {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'} {β' : φ ⋙ G ⟶ G'} {α : N' ⟶ φ ⋙ N}
    (γ : F ≅ G) (γ' : F' ≅ G') (hcomm : β ≫ γ'.hom = φ.whiskerLeft γ.hom ≫ β') :
    IsExtComparisonBijective.{t, t'} φ β α ↔ IsExtComparisonBijective.{t, t'} φ β' α := by
  rw [isExtComparisonBijective_iff, isExtComparisonBijective_iff]
  refine forall_congr' fun n ↦ ?_
  have hsq : (TauCeti.extAddEquivOfIso (Iso.refl N') γ' n) ∘ extComparison.{t, t'} φ β α n =
      extComparison.{t, t'} φ β' α n ∘ (TauCeti.extAddEquivOfIso (Iso.refl N) γ n) := by
    funext x
    simp only [Function.comp_apply, TauCeti.extAddEquivOfIso_apply, Iso.refl_inv, Ext.mk₀_id_comp]
    exact (extComparison_comp_mk₀ φ hcomm.symm α x).symm
  rw [← (TauCeti.extAddEquivOfIso (Iso.refl N') γ' n).bijective.of_comp_iff', hsq,
    (TauCeti.extAddEquivOfIso (Iso.refl N) γ n).bijective.of_comp_iff]

/-- Let `β : φ ⋙ ψ ⟶ ψ'` compare functors to a category `D`. For isomorphic coefficient functors
`H`, `H'` on `D`, the `Ext` comparison map for `β` with coefficients in `H` is bijective if and only
if it is so with coefficients in `H'`. -/
lemma isExtComparisonBijective_whiskerRight_iff_of_iso {D : Type*} [Category* D]
    {H H' : D ⥤ AddCommGrpCat.{w}} (e : H ≅ H') {φ : C' ⥤ C} {ψ : C ⥤ D} {ψ' : C' ⥤ D}
    (β : φ ⋙ ψ ⟶ ψ') (α : N' ⟶ φ ⋙ N) :
    IsExtComparisonBijective.{t, t'} φ
        ((Functor.associator φ ψ H).inv ≫ Functor.whiskerRight β H) α ↔
      IsExtComparisonBijective.{t, t'} φ
        ((Functor.associator φ ψ H').inv ≫ Functor.whiskerRight β H') α :=
  isExtComparisonBijective_iff_of_coeff_iso (ψ.isoWhiskerLeft e) (ψ'.isoWhiskerLeft e) <|
    NatTrans.ext <| funext fun A ↦ by simp

/-- Comparison maps commute with the connecting homomorphisms of the long exact sequences
of two short exact sequences of coefficients related by a ladder `(β₁, β₂, γ)`. -/
lemma extComparison_comp_extClass {φ : C' ⥤ C}
    {S : ShortComplex (C ⥤ AddCommGrpCat.{w})} {S' : ShortComplex (C' ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (hS' : S'.ShortExact)
    {β₁ : φ ⋙ S.X₁ ⟶ S'.X₁} {β₂ : φ ⋙ S.X₂ ⟶ S'.X₂} {γ : φ ⋙ S.X₃ ⟶ S'.X₃}
    (h₁₂ : β₁ ≫ S'.f = (S.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)).f ≫ β₂)
    (h₂₃ : β₂ ≫ S'.g = (S.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)).g ≫ γ)
    (α : N' ⟶ φ ⋙ N) {n : ℕ} (x : Ext N S.X₃ n) :
    extComparison φ β₁ α (n + 1) (x.comp hS.extClass rfl) =
      (extComparison φ γ α n x).comp hS'.extClass rfl := by
  classical
  let F : (C ⥤ AddCommGrpCat.{w}) ⥤ (C' ⥤ AddCommGrpCat.{w}) :=
    (whiskeringLeft C' C AddCommGrpCat.{w}).obj φ
  let Ψ : S.map F ⟶ S' :=
    { τ₁ := β₁, τ₂ := β₂, τ₃ := γ, comm₁₂ := h₁₂, comm₂₃ := h₂₃ }
  have hnat : (hS.map_of_exact F).extClass.comp (Ext.mk₀ β₁) (add_zero 1) =
      (Ext.mk₀ γ).comp hS'.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact F) hS' Ψ
  have hext : hS.extClass.mapExactFunctor F = (hS.map_of_exact F).extClass :=
    Ext.mapExactFunctor_extClass ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) hS
  rw [extComparison_apply, extComparison_apply, Ext.mapExactFunctor_comp, hext]
  rw [Ext.comp_assoc_of_third_deg_zero, hnat, ← Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc]
  omega

/-- Comparison maps commute with the connecting homomorphisms of the long exact sequences of two
short exact sequences of sources: for `f : S' ⟶ S.map (whiskeringLeft φ)`, the comparison of
`[S] ∘ y` along `(φ, β, f.τ₃)` is `[S']` followed by the comparison of `y` along `(φ, β, f.τ₁)`. -/
lemma extComparison_extClass_comp (φ : C' ⥤ C)
    {S : ShortComplex (C ⥤ AddCommGrpCat.{w})} (hS : S.ShortExact)
    {S' : ShortComplex (C' ⥤ AddCommGrpCat.{w})} (hS' : S'.ShortExact)
    (f : S' ⟶ S.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ))
    (β : φ ⋙ F ⟶ F') {m : ℕ} (y : Ext.{t} S.X₁ F n) (h : 1 + n = m) :
    extComparison.{t, t'} φ β f.τ₃ m (hS.extClass.comp y h) =
      hS'.extClass.comp (extComparison.{t, t'} φ β f.τ₁ n y) h := by
  rw [extComparison_apply, extComparison_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_extClass, Ext.comp_assoc_of_third_deg_zero]
  exact hS'.mk₀_τ₃_comp_extClass_comp (hS.map_of_exact _) f h _


/-- `TauCeti.BijectiveUpTo` for `extComparison` is invariant across commuting isomorphisms
`e : M ≅ N` and `e' : M' ≅ N'`. -/
lemma bijectiveUpTo_extComparison_iff_of_iso (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    (e : M ≅ N) (e' : M' ≅ N') {α : M' ⟶ φ ⋙ M} {α' : N' ⟶ φ ⋙ N}
    (hsq : e'.hom ≫ α' = α ≫ φ.whiskerLeft e.hom) {r : ℕ} :
    TauCeti.BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α n : _ → _)) r ↔
      TauCeti.BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α' n : _ → _)) r :=
  (TauCeti.bijectiveUpTo_iff_of_comm (fun n ↦ TauCeti.extAddEquivOfIso e.symm (Iso.refl F) n)
    (fun n ↦ TauCeti.extAddEquivOfIso e'.symm (Iso.refl F') n)
    (fun n ↦ (TauCeti.extAddEquivOfIso e.symm (Iso.refl F) n).bijective)
    (fun n ↦ (TauCeti.extAddEquivOfIso e'.symm (Iso.refl F') n).bijective)
    fun n x ↦ by
      simp only [TauCeti.extAddEquivOfIso_apply, Iso.symm_inv, Iso.refl_hom, Ext.comp_mk₀_id]
      exact mk₀_comp_extComparison.{t, t'} φ β hsq x).symm

/-- Stepwise four-lemma for `extComparison` along a morphism of short exact sequences:
`r + 1` conditions of `TauCeti.BijectiveUpTo` on the middle terms and `r` on the left terms yield
`r + 1` conditions on the right terms. -/
theorem bijectiveUpTo_extComparison_X₃_of_shortExact (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {S : ShortComplex (C ⥤ AddCommGrpCat.{w})} {S' : ShortComplex (C' ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (hS' : S'.ShortExact)
    {α₁ : S'.X₁ ⟶ φ ⋙ S.X₁} {α₂ : S'.X₂ ⟶ φ ⋙ S.X₂} {α₃ : S'.X₃ ⟶ φ ⋙ S.X₃}
    (h₁₂ : S'.f ≫ α₂ = α₁ ≫ φ.whiskerLeft S.f) (h₂₃ : S'.g ≫ α₃ = α₂ ≫ φ.whiskerLeft S.g)
    {r : ℕ}
    (h₂ : TauCeti.BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α₂ n : _ → _)) (r + 1))
    (h₁ : TauCeti.BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α₁ n : _ → _)) r) :
    TauCeti.BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ β α₃ n : _ → _)) (r + 1) :=
  TauCeti.LongExactSeq.IsHom.four_lemma
    (L := hS.extContravariantLongExactSeq F) (L' := hS'.extContravariantLongExactSeq F')
    { comm_f_apply := fun n (x : Ext.{t} S.X₃ F n) ↦
        (congrArg (extComparison φ β α₂ n) (hS.extContravariantLongExactSeq_f F n x)).trans
          ((mk₀_comp_extComparison φ β h₂₃ x).symm.trans
            (hS'.extContravariantLongExactSeq_f F' n _).symm)
      comm_g_apply := fun n (x : Ext.{t} S.X₂ F n) ↦
        (congrArg (extComparison φ β α₁ n) (hS.extContravariantLongExactSeq_g F n x)).trans
          ((mk₀_comp_extComparison φ β h₁₂ x).symm.trans
            (hS'.extContravariantLongExactSeq_g F' n _).symm)
      comm_delta_apply := fun n (x : Ext.{t} S.X₁ F n) ↦ by
        refine (congrArg (extComparison φ β α₃ (n + 1))
          (hS.extContravariantLongExactSeq_δ F n x)).trans ?_
        refine Eq.trans ?_ (hS'.extContravariantLongExactSeq_δ F' n (extComparison φ β α₁ n x)).symm
        exact extComparison_extClass_comp φ hS hS' ⟨α₁, α₂, α₃, h₁₂.symm, h₂₃.symm⟩ β x
          (add_comm 1 n) }
    (r := r + 1) h₂ h₁

end CategoryTheory.Functor

namespace CategoryTheory.Functor

/-- The free-functor comparison morphism `ℤ[Y'] ⟶ φ ⋙ ℤ[Y]` induced by `u : Y' ⟶ φ ⋙ Y`. -/
abbrev freeComparisonMap {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    (φ : C' ⥤ C) {Y : C ⥤ Type w} {Y' : C' ⥤ Type w} (u : Y' ⟶ φ ⋙ Y) :
    Y' ⋙ AddCommGrpCat.free ⟶ φ ⋙ (Y ⋙ AddCommGrpCat.free) :=
  Functor.whiskerRight u AddCommGrpCat.free ≫ (Functor.associator φ Y AddCommGrpCat.free).hom

/-- `freeComparisonMap φ u` sends the generator of `x` to the generator of `u x`. -/
theorem freeComparisonMap_app_freeMk {C : Type u} [Category.{v} C] {C' : Type u'}
    [Category.{v'} C'] (φ : C' ⥤ C) {Y : C ⥤ Type w} {Y' : C' ⥤ Type w} (u : Y' ⟶ φ ⋙ Y)
    (D : C') (x : Y'.obj D) :
    (freeComparisonMap φ u).app D (AddCommGrpCat.freeMk x) = AddCommGrpCat.freeMk (u.app D x) := by
  rw [NatTrans.comp_app, Functor.associator_hom_app, Category.comp_id, Functor.whiskerRight_app,
    AddCommGrpCat.free_map_apply]

/-- Naturality of `freeComparisonMap`: a commuting square `f' ≫ u = v ≫ φ.whiskerLeft f` of
`Type`-valued functors induces a commuting square on free abelian functors. -/
@[reassoc]
lemma whiskerRight_comp_freeComparisonMap {C : Type u} [Category.{v} C]
    {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
    {X Y : C ⥤ Type w} {X' Y' : C' ⥤ Type w}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {u : Y' ⟶ φ ⋙ Y} {v : X' ⟶ φ ⋙ X}
    (h : f' ≫ u = v ≫ φ.whiskerLeft f) :
    Functor.whiskerRight f' AddCommGrpCat.free ≫ freeComparisonMap φ u =
      freeComparisonMap φ v ≫ φ.whiskerLeft (Functor.whiskerRight f AddCommGrpCat.free) := by
  ext D : 2
  simp only [freeComparisonMap, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Category.comp_id,
    ← Functor.map_comp]
  exact congrArg AddCommGrpCat.free.map (NatTrans.congr_app h D)

/-- The free-functor comparison morphism of the identity is the identity. -/
lemma freeComparisonMap_id {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    (φ : C' ⥤ C) (Y : C ⥤ Type w) :
    freeComparisonMap φ (𝟙 (φ ⋙ Y)) = 𝟙 (φ ⋙ (Y ⋙ AddCommGrpCat.free)) := by
  ext D : 2
  simp only [freeComparisonMap, NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.id_app,
    AddCommGrpCat.free.map_id, Functor.associator_hom_app, Category.comp_id]
  -- both sides are the identity of `free.obj (Y.obj (φ.obj D))`, for the two bracketings of
  -- `φ ⋙ Y ⋙ free`
  rfl

/-- Pointwise criterion for `whiskerRight_comp_freeComparisonMap`: a square of `Type`-valued
functors commutes on free abelian functors if it commutes pointwise at every object. -/
@[reassoc]
lemma whiskerRight_comp_freeComparisonMap_of_app {C : Type u} [Category.{v} C]
    {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
    {X Y : C ⥤ Type w} {X' Y' : C' ⥤ Type w}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {u : Y' ⟶ φ ⋙ Y} {v : X' ⟶ φ ⋙ X}
    (h : ∀ (D : C') (x : X'.obj D), u.app D (f'.app D x) = f.app (φ.obj D) (v.app D x)) :
    Functor.whiskerRight f' AddCommGrpCat.free ≫ freeComparisonMap φ u =
      freeComparisonMap φ v ≫ φ.whiskerLeft (Functor.whiskerRight f AddCommGrpCat.free) :=
  whiskerRight_comp_freeComparisonMap φ <| NatTrans.ext <| funext fun D ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ h D x

/-- If `cL` and `cL'` are coproduct cocones for families `X` and `X'` indexed by `J`, and a map
`v₁ : cL'.pt ⟶ φ ⋙ cL.pt` restricts on each summand `j` to `v_j : X' j ⟶ φ ⋙ X j` along which
the Ext comparison is bijective, then the Ext comparison is bijective along `v₁`. -/
lemma isExtComparisonBijective_of_coproduct
    {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    [EnoughInjectives (C ⥤ AddCommGrpCat.{w})] [EnoughInjectives (C' ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}}
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {J : Type*} {X : J → C ⥤ Type w} {X' : J → C' ⥤ Type w}
    {cL : Limits.Cofan X} {cL' : Limits.Cofan X'}
    (hcL : Limits.IsColimit cL) (hcL' : Limits.IsColimit cL')
    (v₁ : cL'.pt ⟶ φ ⋙ cL.pt) (vj : ∀ j, X' j ⟶ φ ⋙ X j)
    (hsq : ∀ j, cL'.inj j ≫ v₁ = vj j ≫ φ.whiskerLeft (cL.inj j))
    (hj : ∀ j, IsExtComparisonBijective.{t, t'} φ β (freeComparisonMap φ (vj j))) :
    IsExtComparisonBijective.{t, t'} φ β (freeComparisonMap φ v₁) := by
  rw [isExtComparisonBijective_iff]
  intro n
  have hcomm : ∀ z : Ext.{t} (cL.pt ⋙ AddCommGrpCat.free) F n,
      extFreeCoproductAddEquiv hcL' F' n (extComparison.{t, t'} φ β (freeComparisonMap φ v₁) n z) =
        fun j ↦ extComparison.{t, t'} φ β (freeComparisonMap φ (vj j)) n
          (extFreeCoproductAddEquiv hcL F n z j) := fun z ↦ funext fun j ↦ by
    simp only [extFreeCoproductAddEquiv_apply]
    exact mk₀_comp_extComparison.{t, t'} φ β (whiskerRight_comp_freeComparisonMap φ (hsq j)) z
  have hpi := Function.Bijective.piMap fun j ↦ (hj j).bijective n
  have heq : ⇑(extFreeCoproductAddEquiv hcL' F' n) ∘
      ⇑(extComparison.{t, t'} φ β (freeComparisonMap φ v₁) n) =
      (fun f j ↦ extComparison.{t, t'} φ β (freeComparisonMap φ (vj j)) n (f j)) ∘
        ⇑(extFreeCoproductAddEquiv hcL F n) := funext hcomm
  exact ((extFreeCoproductAddEquiv hcL' F' n).bijective.of_comp_iff' _).mp
    (heq ▸ hpi.comp (extFreeCoproductAddEquiv hcL F n).bijective)

end CategoryTheory.Functor
