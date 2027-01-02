/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.Homology.Ext.Coproduct
public import TauCeti.Algebra.Homology.Ext.EquivFor.Basic
public import TauCeti.CategoryTheory.Subfunctor.Annihilator
public import TauCeti.CategoryTheory.Subfunctor.RelativeFree
public import TauCeti.CategoryTheory.Yoneda

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import TauCeti.CategoryTheory.Subfunctor.MayerVietoris

/-!
# Cohomology of functors as Ext groups

Let `C` be a category. For a functor `Y : C ⥤ Type w`, write `ℤ[Y] = Y ⋙ AddCommGrpCat.free` for
the functor `c ↦ ℤ[Y(c)]`. For functors `N, F : C ⥤ AddCommGrpCat` the groups `Extⁿ(N, F)` are
Mathlib's Ext groups of the abelian category `C ⥤ AddCommGrpCat`, and `Extⁿ(ℤ[Y], F)` is the
*cohomology of `Y` with coefficients in `F`*. Pull-back along `α : N' ⟶ N` is
`(Ext.mk₀ α).precomp F _`, push-forward along `β : F ⟶ F'` is `(Ext.mk₀ β).postcomp N _`, and a
subfunctor `U` of `V` gives the relative groups `Extⁿ(ℤ[V] / ℤ[U], F)`, with `ℤ[V] / ℤ[U]` the
cokernel of the monomorphism `ℤ[U] ⟶ ℤ[V]` (`CategoryTheory.Subfunctor.shortExact_free`), which
sends the generator of a point of `U` to the generator of the same point of `V`
(`CategoryTheory.Subfunctor.whiskerRight_ι_free_comp_app_freeMk`). Points
of `U` vanish in `ℤ[V] / ℤ[U]` (`CategoryTheory.Subfunctor.cokernel_π_free_app_freeMk_of_mem`), so
the class of a point `y` is annihilated by every map moving `y` into `U`
(`CategoryTheory.Subfunctor.preimage_le_annihilatorSubfunctor_cokernel`), and `ℤ[V] / ℤ[U]` is zero
at an object over which `U` contains every point of `V`
(`CategoryTheory.Subfunctor.subsingleton_cokernel_free_obj`). Restricting `ℤ[V] / ℤ[U]` along a
functor `G` gives the relative chains of the restricted pair
(`CategoryTheory.Subfunctor.whiskerLeftCokernelFreeIso`), compatibly with the classes of points
(`CategoryTheory.Subfunctor.whiskerLeftCokernelFreeIso_hom_app_freeMk`) and with maps of pairs
(`CategoryTheory.Subfunctor.whiskerLeft_relativeFreeMap_comp_whiskerLeftCokernelFreeIso_hom`).
Whether a functor out of `C ⥤ Type w` sends a monomorphism to an equivalence for `F` depends only on
its range (`CategoryTheory.isExtEquivFor_map_iff_of_range_eq`). When `C` is essentially small these
Ext groups exist by `CategoryTheory.Functor.isGrothendieckAbelian`.

This file fixes the vocabulary built on these groups and proves the basic facts about them. The
general notion of a morphism inducing bijections on `Extⁿ(-, F)`
(`CategoryTheory.IsExtEquivFor`) is in `TauCeti.Algebra.Homology.Ext.EquivFor.Basic`.

* `CategoryTheory.Subfunctor.IsDenseFor F U`: a subfunctor `U` of `Y` is *dense for `F`* if its
  preimage under every map `y : R ⟶ Y` from a corepresentable functor gives an equivalence
  `ℤ[y⁻¹ U] ⟶ ℤ[R]` for `F`; and `CategoryTheory.IsCoverFor F p`: a map `p : E ⟶ Y` is a *cover
  for `F`* if the inclusion of its image gives an equivalence for `F`.
* `CategoryTheory.Functor.CorepresentableBy.freeHomAddEquiv`: the additive Yoneda lemma: if `Y`
  is corepresented by `A`, morphisms `ℤ[Y] ⟶ F` are the elements of `F(A)`. Hence `ℤ[Y]` is
  projective, so its cohomology vanishes in positive degrees (`Ext.eq_zero_of_projective`). For
  `uliftCoyoneda.obj (op c)`, the morphism attached to `s ∈ F(c)` sends the generator of
  `f : c ⟶ d` to `F(f)(s)` (`CategoryTheory.uliftCoyoneda_freeHomAddEquiv_symm_app_freeMk`). In
  degree `0` the cohomology of `Y` is `Ext⁰(ℤ[Y], F) ≃ F(A)`
  (`CategoryTheory.Functor.CorepresentableBy.extZeroAddEquiv`). For a map `u : Y' ⟶ Y` between
  functors corepresented by `A'` and `A`, these bijections turn pull-back along `ℤ[u]` into `F`
  applied to the morphism `A ⟶ A'` classifying `u`
  (`CategoryTheory.Functor.CorepresentableBy.extZeroAddEquiv_mk₀_whiskerRight_comp`); for the
  endomorphism of `Y` induced by `g : A ⟶ A`, this is `F(g)`
  (`CategoryTheory.Functor.CorepresentableBy.extZeroAddEquiv_mk₀_whiskerRight_precompEndo_comp`).
  Hence `u` is an equivalence for `F` exactly when `F` maps the morphism classifying `u` to a
  bijection (`CategoryTheory.Functor.CorepresentableBy.isExtEquivFor_whiskerRight_free_iff`).
  If `F(A) = 0`, then `Extⁿ(ℤ[Y], F) = 0` in every degree
  (`CategoryTheory.Functor.CorepresentableBy.subsingleton_ext_free`). Let `Y` and the members of
  a family of subfunctors closed under binary intersections be corepresented by objects at which
  `F` vanishes. Then `Extⁿ(ℤ[Y] / ℤ[⋃ U i], F) = 0` for finitely many members `U i`
  (`CategoryTheory.Subfunctor.subsingleton_ext_cokernel_free_iSup`).
* `CategoryTheory.univLE_of_hasExt`: the universe of these Ext groups contains that of the values of
  the functors.
* `CategoryTheory.extFreeCoproductAddEquiv`: the cohomology of a disjoint union of functors is
  the product of the cohomology groups of its pieces, by restriction to the summands.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/Basic.lean` (declarations `New.Variety.IsCohomDense`,
  `New.Variety.homReprEquiv`, `New.Variety.relFreeAb`) and
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean` (`New.Variety.IsCover`), and
  `src/Lib/General/Algebra/LongExactSequences.lean` (`New.Variety.H.sigma_bijective`); Apache 2.0,
  Copyright 2026 Anthropic, PBC. The statements here are adapted from these declarations and
  restated with Mathlib's Ext groups, subfunctors and corepresentable functors.
* https://github.com/TauCetiProject/TauCeti/pull/55517 (Zariski excision for relative functor
  cohomology and `IsFiniteLerayHirsch`):
  `CategoryTheory.Subfunctor.cokernel_π_free_app_freeMk_of_mem` is adapted from it.
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CategoryTheory

/-! ### Free abelian functors and relative chains -/

section Free

variable {C : Type u} [Category.{v} C]

/-- For a subfunctor `U` of `Y`, the sequence `ℤ[U] ⟶ ℤ[Y] ⟶ ℤ[Y] / ℤ[U]` is short exact. Its
long exact Ext sequence is the long exact sequence of the pair `(Y, U)`. -/
lemma Subfunctor.shortExact_free {Y : C ⥤ Type w} (U : Subfunctor Y) :
    (ShortComplex.mk (Functor.whiskerRight U.ι AddCommGrpCat.free)
      (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))
      (cokernel.condition _)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

/-- If `A = B`, then `Extᵏ(ℤ[Y] / ℤ[A], F)` is a subsingleton exactly when `Extᵏ(ℤ[Y] / ℤ[B], F)`
is: equality of subfunctors preserves the vanishing of relative Ext in each degree. Rewriting along
`A = B` directly fails, since the cokernel depends on an instance argument stated in terms of
`A`. -/
lemma subsingleton_ext_cokernel_congr [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {Y : C ⥤ Type w} {A B : Subfunctor Y} (e : A = B) (k : ℕ) :
    Subsingleton (Ext.{t} (cokernel (Functor.whiskerRight A.ι AddCommGrpCat.free)) F k) ↔
      Subsingleton (Ext.{t} (cokernel (Functor.whiskerRight B.ι AddCommGrpCat.free)) F k) := by
  subst e
  rfl

/-- In the relative free abelian functor `ℤ[Y] / ℤ[U]`, the class of a point of `U` vanishes. -/
lemma Subfunctor.cokernel_π_free_app_freeMk_of_mem {Y : C ⥤ Type w} (U : Subfunctor Y) {d : C}
    {y : Y.obj d} (hy : y ∈ U.obj d) :
    (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app d
      (AddCommGrpCat.freeMk y) = 0 := by
  have hcond := congrArg (fun g ↦ g.app d (AddCommGrpCat.freeMk ⟨y, hy⟩))
    (cokernel.condition (Functor.whiskerRight U.ι AddCommGrpCat.free))
  rwa [U.whiskerRight_ι_free_comp_app_freeMk] at hcond

/-- In the relative free abelian functor `ℤ[Y] / ℤ[U]`, the group at an object `d` is zero if `U`
contains every point of `Y` over `d`. -/
lemma Subfunctor.subsingleton_cokernel_free_obj {Y : C ⥤ Type w} (U : Subfunctor Y) {d : C}
    (h : ∀ y : Y.obj d, y ∈ U.obj d) :
    Subsingleton ((cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)).obj d) := by
  have h0 : (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app d = 0 :=
    AddCommGrpCat.free_hom_ext fun y ↦
      U.cokernel_π_free_app_freeMk_of_mem (h y)
  exact AddCommGrpCat.subsingleton_of_isZero (IsZero.of_epi_eq_zero _ h0)

/-- Pushing a projected free generator `[y]` in `ℤ[Y] / ℤ[U]` along a morphism `f : c ⟶ d` gives
`[Y.map f y]`. -/
lemma Subfunctor.cokernel_map_cokernel_π_freeMk {Y : C ⥤ Type w} (U : Subfunctor Y)
    {c d : C} (f : c ⟶ d) (y : Y.obj c) :
    (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)).map f
        ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
          (AddCommGrpCat.freeMk y)) =
      (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app d
        (AddCommGrpCat.freeMk (Y.map f y)) := by
  rw [← NatTrans.naturality_apply (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)) f
    (AddCommGrpCat.freeMk y), Functor.comp_map, AddCommGrpCat.free_map_apply]

/-- The morphism of relative free abelian functors `ℤ[E] / ℤ[u⁻¹ U] ⟶ ℤ[Y] / ℤ[U]` induced by a
morphism `u : E ⟶ Y` and a subfunctor `U : Subfunctor Y`. -/
noncomputable def Subfunctor.relFreeMap {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y) :
    cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) ⟶
      cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.map _ _ (Functor.whiskerRight (U.fromPreimage u) AddCommGrpCat.free)
    (Functor.whiskerRight u AddCommGrpCat.free) <| by
    rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, U.fromPreimage_ι u]

/-- Compatibility of `Subfunctor.relFreeMap` with the cokernel projections. -/
@[reassoc (attr := simp)]
lemma Subfunctor.cokernel_π_relFreeMap {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y) :
    cokernel.π (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) ≫
        Subfunctor.relFreeMap u U =
      Functor.whiskerRight u AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.π_desc _ _ _

/-- Pointwise action of `Subfunctor.relFreeMap u U` on a projected free generator `[x]`. -/
lemma Subfunctor.relFreeMap_app_cokernel_π_freeMk {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    {d : C} (x : E.obj d) :
    (Subfunctor.relFreeMap u U).app d
        ((cokernel.π (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)).app d
          (AddCommGrpCat.freeMk x)) =
      (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app d
        (AddCommGrpCat.freeMk (u.app d x)) := by
  have h := congrArg (fun g ↦ g.app d (AddCommGrpCat.freeMk x))
    (Subfunctor.cokernel_π_relFreeMap u U)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply] at h
  rwa [AddCommGrpCat.free_map_apply] at h

/-- Restricting the relative chains `ℤ[Y] / ℤ[U]` along a functor `G` gives the relative chains of
the restricted subfunctor `U.whiskerLeft G`, since precomposition with `G` preserves cokernels. -/
noncomputable def Subfunctor.whiskerLeftCokernelFreeIso {D : Type*} [Category* D] (G : D ⥤ C)
    {Y : C ⥤ Type w} (U : Subfunctor Y) :
    G ⋙ cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) ≅
      cokernel (Functor.whiskerRight (U.whiskerLeft G).ι AddCommGrpCat.free) :=
  have h : Functor.whiskerRight (U.whiskerLeft G).ι AddCommGrpCat.free =
      Functor.whiskerRight (U.whiskerLeftToFunctorIso G).inv AddCommGrpCat.free ≫
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{w}).obj G).map
          (Functor.whiskerRight U.ι AddCommGrpCat.free) := by
    ext X : 2
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskeringLeft_obj_map,
      Functor.whiskerLeft_app, ← Functor.map_comp]
    congr 1
    ext x
    exact (Subfunctor.whiskerLeftToFunctorIso_inv_app_val _ _ X x).symm
  PreservesCokernel.iso ((Functor.whiskeringLeft _ _ AddCommGrpCat.{w}).obj G) _ ≪≫
    (cokernelIsoOfEq h ≪≫ cokernelEpiComp _ _).symm

/-- `Subfunctor.whiskerLeftCokernelFreeIso` is compatible with the cokernel projections. -/
@[reassoc (attr := simp)]
lemma Subfunctor.whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom {D : Type*} [Category* D]
    (G : D ⥤ C) {Y : C ⥤ Type w} (U : Subfunctor Y) :
    Functor.whiskerLeft G (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)) ≫
        (U.whiskerLeftCokernelFreeIso G).hom =
      cokernel.π (Functor.whiskerRight (U.whiskerLeft G).ι AddCommGrpCat.free) := by
  simp only [whiskerLeftCokernelFreeIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    cokernelEpiComp]
  exact (PreservesCokernel.π_iso_hom_assoc (G := (Functor.whiskeringLeft _ _ _).obj G) ..).trans
    (by simp)

/-- `Subfunctor.whiskerLeftCokernelFreeIso` sends the class of a point to the class of the same
point. -/
lemma Subfunctor.whiskerLeftCokernelFreeIso_hom_app_freeMk {D : Type*} [Category* D] (G : D ⥤ C)
    {Y : C ⥤ Type w} (U : Subfunctor Y) (Z : D) (y : Y.obj (G.obj Z)) :
    (U.whiskerLeftCokernelFreeIso G).hom.app Z
        ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app (G.obj Z)
          (AddCommGrpCat.freeMk y)) =
      (cokernel.π (Functor.whiskerRight (U.whiskerLeft G).ι AddCommGrpCat.free)).app Z
        (AddCommGrpCat.freeMk y) :=
  (NatTrans.comp_app_apply _ _ Z _).symm.trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app (Subfunctor.whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom G U) Z) _)

/-- `Subfunctor.whiskerLeftCokernelFreeIso` is natural in maps of pairs: restricting
`U'.relativeFreeMap U u h` along `G` is the relative map of the restricted pairs. -/
@[reassoc]
lemma Subfunctor.whiskerLeft_relativeFreeMap_comp_whiskerLeftCokernelFreeIso_hom {D : Type*}
    [Category* D] (G : D ⥤ C) {V' V : C ⥤ Type w}
    (U' : Subfunctor V') (U : Subfunctor V) (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    Functor.whiskerLeft G (U'.relativeFreeMap U u h) ≫ (U.whiskerLeftCokernelFreeIso G).hom =
      (U'.whiskerLeftCokernelFreeIso G).hom ≫ (U'.whiskerLeft G).relativeFreeMap (U.whiskerLeft G)
        (Functor.whiskerLeft G u) (Subfunctor.whiskerLeft_le_preimage_whiskerLeft G h) := by
  -- Restricting the cokernel projection along `G` is an epimorphism.
  have : Epi (Functor.whiskerLeft G (cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free))) :=
    ((Functor.whiskeringLeft D C AddCommGrpCat).obj G).map_epi _
  rw [← cancel_epi (Functor.whiskerLeft G
      (cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free))),
    ← Functor.whiskerLeft_comp_assoc, π_comp_relativeFreeMap, Functor.whiskerLeft_comp_assoc,
    whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom,
    whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom_assoc, π_comp_relativeFreeMap]
  -- Both `G.whiskerLeft (whiskerRight u free)` and `whiskerRight (G.whiskerLeft u) free` have
  -- components `free.map (u.app (G.obj X))`.
  rfl

/-- In `ℤ[Y] / ℤ[U]`, the class of a point `y ∈ Y(d)` is killed by every map `g : d ⟶ e` that moves
`y` into `U`. -/
lemma Subfunctor.preimage_le_annihilatorSubfunctor_cokernel {Y : C ⥤ Type (max v w)}
    (U : Subfunctor Y) {d : C} (y : Y.obj d) :
    U.preimage (uliftCoyonedaEquiv.{w}.symm y) ≤
      (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)).annihilatorSubfunctor
        ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app d
          (AddCommGrpCat.freeMk y)) := fun e g hg ↦ by
  rw [Subfunctor.preimage_obj, Set.mem_preimage, uliftCoyonedaEquiv_symm_apply_app] at hg
  simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk] at hg
  rw [Functor.mem_annihilatorSubfunctor_iff, U.cokernel_map_cokernel_π_freeMk]
  exact U.cokernel_π_free_app_freeMk_of_mem hg

/-- Let `L` be a functor out of `C ⥤ Type w`. For a monomorphism `g : E ⟶ Y` with range `U`, the
morphism `L.map g` is an equivalence for `F` exactly when `L.map U.ι` is. -/
lemma isExtEquivFor_map_iff_of_range_eq {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{t} 𝒜]
    {F : 𝒜} (L : (C ⥤ Type w) ⥤ 𝒜) {E Y : C ⥤ Type w} (g : E ⟶ Y) [Mono g] {U : Subfunctor Y}
    (h : Subfunctor.range g = U) :
    IsExtEquivFor.{t} F (L.map g) ↔ IsExtEquivFor.{t} F (L.map U.ι) := by
  rw [← Subfunctor.isoOfRangeEq_hom_ι g h, L.map_comp]
  exact (isExtEquivFor_of_isIso _).comp_iff_right _

/-! ### The additive Yoneda lemma -/

/-- **Additive Yoneda lemma.** If `Y : C ⥤ Type w` is corepresented by `A`, morphisms from the
free abelian functor `ℤ[Y]` to `F` are the elements of `F(A)`: a morphism is sent to the image of
the universal element. -/
def Functor.CorepresentableBy.freeHomAddEquiv {Y : C ⥤ Type w} {A : C}
    (e : Y.CorepresentableBy A) (F : C ⥤ AddCommGrpCat.{w}) :
    (Y ⋙ AddCommGrpCat.free ⟶ F) ≃+ F.obj A where
  toEquiv := ((Adjunction.whiskerRight C AddCommGrpCat.adj).homEquiv Y F).trans
    (e.natTransEquiv (F ⋙ forget AddCommGrpCat))
  map_add' f g := by
    simp only [Equiv.toFun_as_coe, Equiv.trans_apply]
    rw [natTransEquiv_apply, natTransEquiv_apply, natTransEquiv_apply]
    -- The adjunction transposes `f + g` componentwise, and addition of morphisms in
    -- `AddCommGrpCat` is pointwise.
    rfl

/-- The additive Yoneda bijection sends a morphism to its value at the generator given by the
universal element. -/
@[simp]
lemma Functor.CorepresentableBy.freeHomAddEquiv_apply {Y : C ⥤ Type w} {A : C}
    (e : Y.CorepresentableBy A) (F : C ⥤ AddCommGrpCat.{w}) (f : Y ⋙ AddCommGrpCat.free ⟶ F) :
    e.freeHomAddEquiv F f = f.app A (FreeAddCommGroup.of (e.homEquiv (𝟙 A))) :=
  e.natTransEquiv_apply _ _

/-- The morphism `ℤ[Y] ⟶ F` corresponding to `g ∈ F(A)` sends the generator of `y ∈ Y(c)`, the
image of a morphism `A ⟶ c`, to the image of `g` under that morphism. Not a `simp` lemma: its
left-hand side is not in simp normal form, since `simp` rewrites the type of `FreeAddCommGroup.of y`
through `Functor.comp_obj`. -/
lemma Functor.CorepresentableBy.freeHomAddEquiv_symm_apply_app_of {Y : C ⥤ Type w} {A : C}
    (e : Y.CorepresentableBy A) (F : C ⥤ AddCommGrpCat.{w}) (g : F.obj A) {c : C} (y : Y.obj c) :
    ((e.freeHomAddEquiv F).symm g).app c (FreeAddCommGroup.of y) = F.map (e.homEquiv.symm y) g := by
  -- `y` is the image of the universal element under `k : A ⟶ c`, so naturality of the morphism
  -- reduces the claim to its value at the universal element, which is `g`.
  set f := (e.freeHomAddEquiv F).symm g
  have hf : f.app A (FreeAddCommGroup.of (e.homEquiv (𝟙 A))) = g :=
    (e.freeHomAddEquiv_apply F f).symm.trans ((e.freeHomAddEquiv F).apply_symm_apply g)
  obtain ⟨k, rfl⟩ := e.homEquiv.surjective y
  have hk : e.homEquiv k = Y.map k (e.homEquiv (𝟙 A)) := by
    rw [← e.homEquiv_comp, Category.id_comp]
  rw [Equiv.symm_apply_apply, ← hf, hk]
  exact NatTrans.naturality_apply f k (FreeAddCommGroup.of (e.homEquiv (𝟙 A)))

/-- For the corepresentation of `uliftCoyoneda.obj (op c)` by `c`, the morphism
`ℤ[uliftCoyoneda.obj (op c)] ⟶ N` corresponding to `s ∈ N(c)` sends the generator of `f : c ⟶ d`
to `N(f)(s)`. -/
lemma uliftCoyoneda_freeHomAddEquiv_symm_app_freeMk (N : C ⥤ AddCommGrpCat.{max w v}) {c : C}
    (s : N.obj c) {d : C} (f : (uliftCoyoneda.{w}.obj (Opposite.op c)).obj d) :
    (((Functor.CorepresentableBy.uliftCoyoneda.{w} (Opposite.op c)).freeHomAddEquiv N).symm s).app d
        (AddCommGrpCat.freeMk f) = N.map f.down s := by
  rw [AddCommGrpCat.freeMk_eq_of, Functor.CorepresentableBy.freeHomAddEquiv_symm_apply_app_of]
  simp

/-- The additive Yoneda bijection is natural in the coefficients. -/
lemma Functor.CorepresentableBy.freeHomAddEquiv_comp {Y : C ⥤ Type w} {A : C}
    (e : Y.CorepresentableBy A) {F G : C ⥤ AddCommGrpCat.{w}} (f : Y ⋙ AddCommGrpCat.free ⟶ F)
    (g : F ⟶ G) : e.freeHomAddEquiv G (f ≫ g) = g.app A (e.freeHomAddEquiv F f) := by
  rw [freeHomAddEquiv_apply, freeHomAddEquiv_apply, NatTrans.comp_app]
  -- Applying `f.app A ≫ g.app A` is applying `f.app A` and then `g.app A`.
  -- `ConcreteCategory.comp_apply` does not match here, because the generator has type
  -- `(Y ⋙ free).obj A` only up to unfolding.
  rfl

/-- Naturality of the inverse additive Yoneda bijection in the coefficients. -/
lemma Functor.CorepresentableBy.freeHomAddEquiv_symm_comp {Y : C ⥤ Type w} {A : C}
    (e : Y.CorepresentableBy A) {F G : C ⥤ AddCommGrpCat.{w}} (g : F ⟶ G) (x : F.obj A) :
    (e.freeHomAddEquiv F).symm x ≫ g = (e.freeHomAddEquiv G).symm (g.app A x) :=
  (e.freeHomAddEquiv G).injective <| by
    rw [e.freeHomAddEquiv_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- The free abelian functor on a corepresentable functor is projective. -/
instance projective_free {Y : C ⥤ Type w} [Y.IsCorepresentable] :
    Projective (Y ⋙ AddCommGrpCat.free) where
  factors {E X} f g _ := by
    let e := Y.corepresentableBy
    obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective (g.app _)).1 inferInstance
      (e.freeHomAddEquiv X f)
    refine ⟨(e.freeHomAddEquiv E).symm x, ?_⟩
    rw [e.freeHomAddEquiv_symm_comp, hx, AddEquiv.symm_apply_apply]

/-- The additive Yoneda bijection is natural in the functor: for functors `Y` and `Y'`
corepresented by `A` and `A'`, precomposing a morphism `ℤ[Y] ⟶ F` with `ℤ[u]` for `u : Y' ⟶ Y`
applies `F` to the morphism `A ⟶ A'` that classifies `u`, the one corresponding to the image under
`u` of the universal element of `Y'`. -/
lemma Functor.CorepresentableBy.freeHomAddEquiv_whiskerRight_comp {Y Y' : C ⥤ Type w} {A A' : C}
    (e : Y.CorepresentableBy A) (e' : Y'.CorepresentableBy A') (u : Y' ⟶ Y)
    (F : C ⥤ AddCommGrpCat.{w}) (f : Y ⋙ AddCommGrpCat.free ⟶ F) :
    e'.freeHomAddEquiv F (Functor.whiskerRight u AddCommGrpCat.free ≫ f) =
      F.map (e.homEquiv.symm (u.app A' (e'.homEquiv (𝟙 A')))) (e.freeHomAddEquiv F f) := by
  -- Write `f` as the morphism corresponding to some `g ∈ F(A)`; both sides are then the value of
  -- that morphism at the generator of the image under `u` of the universal element of `Y'`.
  obtain ⟨g, rfl⟩ := (e.freeHomAddEquiv F).symm.surjective f
  rw [AddEquiv.apply_symm_apply, freeHomAddEquiv_apply, NatTrans.comp_app,
    Functor.whiskerRight_app]
  exact e.freeHomAddEquiv_symm_apply_app_of F g (u.app A' (e'.homEquiv (𝟙 A')))

section ExtZero

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

variable (C) in
/-- If the Ext groups of functors `C ⥤ AddCommGrpCat.{w}` exist in `Type t`, for `C` nonempty, then
every type in `Type w` is `t`-small: a type `A` embeds into the maps from the constant functor `ℤ`
to the constant functor `ℤ[A]`, that is, into an Ext group of degree `0`. -/
theorem univLE_of_hasExt [Nonempty C] : UnivLE.{w, t} where
  small A := by
    let G : AddCommGrpCat.{w} := AddCommGrpCat.free.obj PUnit
    let Z (M : AddCommGrpCat.{w}) : C ⥤ AddCommGrpCat.{w} := (Functor.const C).obj M
    have : Small.{t} (Z G ⟶ Z (AddCommGrpCat.free.obj A)) :=
      ⟨_, ⟨Equiv.ofBijective _ (Ext.mk₀_bijective.{t} _ _)⟩⟩
    refine small_of_injective (f := fun a : A ↦ show Z G ⟶ Z _ from
      (Functor.const C).map (AddCommGrpCat.free.map (↾fun _ ↦ a))) fun a b h ↦ ?_
    -- evaluate at the generator of `ℤ`
    have h' := ConcreteCategory.congr_hom (congr_app h (Classical.arbitrary C))
      (AddCommGrpCat.freeMk PUnit.unit)
    rw [Functor.const_map_app, Functor.const_map_app, AddCommGrpCat.free_map_apply,
      AddCommGrpCat.free_map_apply, AddCommGrpCat.freeMk_eq_of, AddCommGrpCat.freeMk_eq_of] at h'
    exact FreeAddCommGroup.of_injective h'

/-- **The additive Yoneda lemma in degree `0`.** If `Y` is corepresented by `A`, then
`Ext⁰(ℤ[Y], F) ≃ F(A)`: a class of degree `0` is a morphism `ℤ[Y] ⟶ F`
(`CategoryTheory.Abelian.Ext.addEquiv₀`), which is an element of `F(A)`
(`CategoryTheory.Functor.CorepresentableBy.freeHomAddEquiv`). -/
noncomputable def Functor.CorepresentableBy.extZeroAddEquiv {Y : C ⥤ Type w} {A : C}
    (e : Y.CorepresentableBy A) (F : C ⥤ AddCommGrpCat.{w}) :
    Ext.{t} (Y ⋙ AddCommGrpCat.free) F 0 ≃+ F.obj A :=
  Ext.addEquiv₀.trans (e.freeHomAddEquiv F)

/-- `e.extZeroAddEquiv F` reads a class of degree `0` as a morphism `ℤ[Y] ⟶ F` and applies the
additive Yoneda lemma. -/
lemma Functor.CorepresentableBy.extZeroAddEquiv_apply {Y : C ⥤ Type w} {A : C}
    (e : Y.CorepresentableBy A) (F : C ⥤ AddCommGrpCat.{w})
    (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F 0) :
    e.extZeroAddEquiv F x = e.freeHomAddEquiv F (Ext.addEquiv₀ x) :=
  (rfl)

/-- The class of degree `0` corresponding to an element `a` of `F(A)` is that of the morphism
`ℤ[Y] ⟶ F` corresponding to `a`. -/
@[simp]
lemma Functor.CorepresentableBy.extZeroAddEquiv_symm_apply {Y : C ⥤ Type w} {A : C}
    (e : Y.CorepresentableBy A) (F : C ⥤ AddCommGrpCat.{w}) (a : F.obj A) :
    (e.extZeroAddEquiv F).symm a = Ext.mk₀ ((e.freeHomAddEquiv F).symm a) :=
  (rfl)

/-- Under the additive Yoneda lemma in degree `0`, for functors `Y` and `Y'` corepresented by `A`
and `A'`, pull-back along `ℤ[u]` for `u : Y' ⟶ Y` applies `F` to the morphism `A ⟶ A'` that
classifies `u`. -/
lemma Functor.CorepresentableBy.extZeroAddEquiv_mk₀_whiskerRight_comp {Y Y' : C ⥤ Type w}
    {A A' : C} (e : Y.CorepresentableBy A) (e' : Y'.CorepresentableBy A') (u : Y' ⟶ Y)
    (F : C ⥤ AddCommGrpCat.{w}) (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F 0) :
    e'.extZeroAddEquiv F ((Ext.mk₀ (Functor.whiskerRight u AddCommGrpCat.free)).comp x
      (zero_add 0)) =
      F.map (e.homEquiv.symm (u.app A' (e'.homEquiv (𝟙 A')))) (e.extZeroAddEquiv F x) := by
  rw [extZeroAddEquiv_apply, extZeroAddEquiv_apply, TauCeti.ext_addEquiv₀_mk₀_comp,
    e.freeHomAddEquiv_whiskerRight_comp e']

/-- Under the additive Yoneda lemma in degree `0`, pull-back along `ℤ[e.precompEndo g]` applies
`F(g)`: the morphism `A ⟶ A` classifying `e.precompEndo g` is `g`. -/
lemma Functor.CorepresentableBy.extZeroAddEquiv_mk₀_whiskerRight_precompEndo_comp
    {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A) (g : A ⟶ A) (F : C ⥤ AddCommGrpCat.{w})
    (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F 0) :
    e.extZeroAddEquiv F ((Ext.mk₀ (Functor.whiskerRight (e.precompEndo g) AddCommGrpCat.free)).comp
      x (zero_add 0)) = F.map g (e.extZeroAddEquiv F x) := by
  rw [e.extZeroAddEquiv_mk₀_whiskerRight_comp e, e.homEquiv_symm_precompEndo_app_homEquiv_id]

/-- If `Y` is corepresented by `A` and `H(A) = 0`, then `Extⁿ(ℤ[Y], H) = 0` for every `n`. -/
theorem Functor.CorepresentableBy.subsingleton_ext_free {Y : C ⥤ Type w} {A : C}
    (e : Y.CorepresentableBy A) {H : C ⥤ AddCommGrpCat.{w}}
    (hH : Subsingleton (H.obj A)) (n : ℕ) :
    Subsingleton (Ext.{t} (Y ⋙ AddCommGrpCat.free) H n) := by
  have := e.isCorepresentable
  cases n with
  | zero => exact (e.extZeroAddEquiv H).injective.subsingleton
  | succ n => exact Ext.subsingleton_of_projective _ _ n

/-- Let `Y` be corepresented by an object at which `H` vanishes, and let `𝒮` be a family of
subfunctors of `Y`, closed under binary intersections, each corepresented by an object at which
`H` vanishes. Then `Extⁿ(ℤ[Y] / ℤ[⋃ i, U i], H) = 0` for every finite family `U` in `𝒮` and every
`n`. -/
theorem Subfunctor.subsingleton_ext_cokernel_free_iSup {Y : C ⥤ Type w}
    {H : C ⥤ AddCommGrpCat.{w}} {A : C} (e : Y.CorepresentableBy A)
    (hA : Subsingleton (H.obj A)) (𝒮 : Set (Subfunctor Y)) (h𝒮 : ∀ U ∈ 𝒮, ∀ V ∈ 𝒮, U ⊓ V ∈ 𝒮)
    (hrep : ∀ U ∈ 𝒮, ∃ B : C, Nonempty (U.toFunctor.CorepresentableBy B) ∧
      Subsingleton (H.obj B))
    {ι : Type*} [Finite ι] (U : ι → Subfunctor Y) (hU : ∀ i, U i ∈ 𝒮) (n : ℕ) :
    Subsingleton
      (Ext.{t} (cokernel (Functor.whiskerRight (⨆ i, U i).ι AddCommGrpCat.free)) H n) := by
  let P : ObjectProperty (C ⥤ AddCommGrpCat.{w}) := fun X ↦ ∀ n, Subsingleton (Ext.{t} X H n)
  have hsup : P ((⨆ i, U i).toFunctor ⋙ AddCommGrpCat.free) :=
    ObjectProperty.IsClosedClass.prop_free_iSup h𝒮 (fun V hV ↦ by
      obtain ⟨B, ⟨eV⟩, hB⟩ := hrep V hV
      exact eV.subsingleton_ext_free hB) hU
  exact (ObjectProperty.IsClosedClass.prop_X₂_iff_prop_X₃
    (Subfunctor.shortExact_free (⨆ i, U i)) hsup).1 (e.subsingleton_ext_free hA) n

end ExtZero

/-- Let `Y` and `Y'` be corepresented by `A` and `A'`. A map `u : Y' ⟶ Y` is an equivalence for
`F` exactly when `F` maps the morphism `A ⟶ A'` classifying `u` to a bijection: both free functors
are projective, so their cohomology vanishes in positive degrees, and in degree `0` the additive
Yoneda lemma turns pull-back along `u` into this map. -/
lemma Functor.CorepresentableBy.isExtEquivFor_whiskerRight_free_iff
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y Y' : C ⥤ Type w} {A A' : C}
    (e : Y.CorepresentableBy A) (e' : Y'.CorepresentableBy A') (u : Y' ⟶ Y)
    (F : C ⥤ AddCommGrpCat.{w}) :
    IsExtEquivFor.{t} F (Functor.whiskerRight u AddCommGrpCat.free) ↔
      Function.Bijective (F.map (e.homEquiv.symm (u.app A' (e'.homEquiv (𝟙 A'))))) := by
  have := e.isCorepresentable
  have := e'.isCorepresentable
  -- In degree `0`, pull-back along `u` becomes `F.map` of the classifying morphism.
  let E : Ext.{t} (Y ⋙ AddCommGrpCat.free) F 0 ≃+ F.obj A := e.extZeroAddEquiv F
  let E' : Ext.{t} (Y' ⋙ AddCommGrpCat.free) F 0 ≃+ F.obj A' := e'.extZeroAddEquiv F
  have hcomm : ⇑E' ∘ ⇑((Ext.mk₀ (Functor.whiskerRight u AddCommGrpCat.free)).precomp.{t} F
      (zero_add 0)) = ⇑(F.map (e.homEquiv.symm (u.app A' (e'.homEquiv (𝟙 A'))))) ∘ ⇑E := by
    funext x
    simp only [E, E', Function.comp_apply, Ext.precomp, Ext.bilinearComp_apply_apply,
      e.extZeroAddEquiv_mk₀_whiskerRight_comp e']
  rw [isExtEquivFor_iff]
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · rw [← Function.Bijective.of_comp_iff _ E.bijective, ← hcomm]
    exact E'.bijective.comp (h 0)
  · cases n with
    | zero =>
      rw [← E'.bijective.of_comp_iff', hcomm]
      exact h.comp E.bijective
    | succ n =>
      -- In positive degrees both groups vanish, the free functors being projective.
      have := Ext.subsingleton_of_projective.{t} (Y ⋙ AddCommGrpCat.free) F n
      have := Ext.subsingleton_of_projective.{t} (Y' ⋙ AddCommGrpCat.free) F n
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-! ### Disjoint unions -/

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [EnoughInjectives (C ⥤ AddCommGrpCat.{w})]

/-- The cohomology of a disjoint union of functors is the product of the cohomology groups of the
pieces: for a coproduct `∐ Xᵢ` of functors `C ⥤ Type w`, restriction to the summands is an
isomorphism `Extⁿ(ℤ[∐ Xᵢ], F) ≃+ ∀ i, Extⁿ(ℤ[Xᵢ], F)`. -/
noncomputable def extFreeCoproductAddEquiv {J : Type*} {X : J → C ⥤ Type w} {c : Cofan X}
    (hc : IsColimit c) (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Ext.{t} (c.pt ⋙ AddCommGrpCat.free) F n ≃+ ∀ i, Ext.{t} (X i ⋙ AddCommGrpCat.free) F n :=
  have := (Adjunction.whiskerRight C AddCommGrpCat.adj).leftAdjoint_preservesColimits
  Ext.coproductAddEquiv
    (isColimitCofanMkObjOfIsColimit ((Functor.whiskeringRight C _ _).obj AddCommGrpCat.free)
      X c.inj hc) F n

/-- The restriction of a class on a disjoint union to a summand. -/
@[simp]
lemma extFreeCoproductAddEquiv_apply {J : Type*} {X : J → C ⥤ Type w} {c : Cofan X}
    (hc : IsColimit c) (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ)
    (x : Ext.{t} (c.pt ⋙ AddCommGrpCat.free) F n) (i : J) :
    extFreeCoproductAddEquiv hc F n x i =
      (Ext.mk₀ (Functor.whiskerRight (c.inj i) AddCommGrpCat.free)).comp x (zero_add n) := by
  rw [extFreeCoproductAddEquiv, Ext.coproductAddEquiv_apply, cofan_mk_inj,
    Functor.whiskeringRight_obj_map]

/-- Restriction to a summand of the class on a disjoint union assembled from a family of classes
recovers the indicated member of the family. -/
@[simp]
lemma mk₀_comp_extFreeCoproductAddEquiv_symm {J : Type*} {X : J → C ⥤ Type w} {c : Cofan X}
    (hc : IsColimit c) (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ)
    (x : ∀ i, Ext.{t} (X i ⋙ AddCommGrpCat.free) F n) (i : J) :
    (Ext.mk₀ (Functor.whiskerRight (c.inj i) AddCommGrpCat.free)).comp
      ((extFreeCoproductAddEquiv hc F n).symm x) (zero_add n) = x i := by
  rw [← extFreeCoproductAddEquiv_apply, AddEquiv.apply_symm_apply]

end Free

/-! ### Density and covers -/

section Density

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  (F : C ⥤ AddCommGrpCat.{w})

/-- A subfunctor `U` of `Y : C ⥤ Type w` is *dense for* `F` if for every map `y : R ⟶ Y` from a
corepresentable functor (a point of `Y` with values in an object of `C`), the inclusion of the
preimage `y⁻¹ U` into `R` induces an equivalence `ℤ[y⁻¹ U] ⟶ ℤ[R]` for `F`. -/
def Subfunctor.IsDenseFor {Y : C ⥤ Type w} (U : Subfunctor Y) : Prop :=
  ∀ ⦃R : C ⥤ Type w⦄ [R.IsCorepresentable] (y : R ⟶ Y),
    IsExtEquivFor.{t} F (Functor.whiskerRight (U.preimage y).ι AddCommGrpCat.free)

/-- A map `p : E ⟶ Y` of functors `C ⥤ Type w` is a *cover for* `F` if the inclusion of its image
into `Y` induces an equivalence `ℤ[im p] ⟶ ℤ[Y]` for `F`. -/
def IsCoverFor {E Y : C ⥤ Type w} (p : E ⟶ Y) : Prop :=
  IsExtEquivFor.{t} F (Functor.whiskerRight (Subfunctor.range p).ι AddCommGrpCat.free)

variable {F}

/-- The whole functor is dense in itself. -/
lemma Subfunctor.isDenseFor_top (Y : C ⥤ Type w) : (⊤ : Subfunctor Y).IsDenseFor.{t} F :=
  fun R _ y ↦ by
    rw [(Subfunctor.preimage_eq_top_iff _ _).2 le_top]
    exact isExtEquivFor_of_isIso _

/-- A subfunctor `U` of `Y` is dense for `F` exactly when, for every map `y : R ⟶ Y` from a
corepresentable functor, the relative cohomology `Extⁿ(ℤ[R] / ℤ[y⁻¹ U], F)` vanishes in every
degree. -/
lemma Subfunctor.isDenseFor_iff_forall_subsingleton_ext {Y : C ⥤ Type w} (U : Subfunctor Y) :
    U.IsDenseFor.{t} F ↔ ∀ ⦃R : C ⥤ Type w⦄ [R.IsCorepresentable] (y : R ⟶ Y) (n : ℕ),
      Subsingleton (Ext.{t} (cokernel (Functor.whiskerRight (U.preimage y).ι
        AddCommGrpCat.free)) F n) :=
  ⟨fun h _ _ y ↦ (isExtEquivFor_iff_of_shortExact (U.preimage y).shortExact_free).1 (h y),
    fun h _ _ y ↦ (isExtEquivFor_iff_of_shortExact (U.preimage y).shortExact_free).2 (h y)⟩

/-- Unfolding `CategoryTheory.Subfunctor.IsDenseFor`: `U` is dense for `F` exactly when, over every
map `y : R ⟶ Y` from a corepresentable functor, the inclusion `ℤ[y⁻¹ U] ⟶ ℤ[R]` is an equivalence
for `F`. -/
lemma Subfunctor.isDenseFor_iff_forall_isExtEquivFor {Y : C ⥤ Type w} (U : Subfunctor Y) :
    U.IsDenseFor.{t} F ↔ ∀ ⦃R : C ⥤ Type w⦄ [R.IsCorepresentable] (y : R ⟶ Y),
      IsExtEquivFor.{t} F (Functor.whiskerRight (U.preimage y).ι AddCommGrpCat.free) :=
  Iff.rfl

/-- Unfolding `CategoryTheory.IsCoverFor`: `p` is a cover for `F` exactly when the inclusion
`ℤ[im p] ⟶ ℤ[Y]` of its image is an equivalence for `F`. -/
lemma isCoverFor_iff {E Y : C ⥤ Type w} (p : E ⟶ Y) :
    IsCoverFor.{t} F p ↔
      IsExtEquivFor.{t} F (Functor.whiskerRight (Subfunctor.range p).ι AddCommGrpCat.free) :=
  Iff.rfl

/-- A pointwise surjective map is a cover for every coefficient functor. -/
lemma isCoverFor_of_epi {E Y : C ⥤ Type w} (p : E ⟶ Y) [Epi p] : IsCoverFor.{t} F p := by
  have : IsIso (Subfunctor.range p).ι := by
    rw [← Subfunctor.eq_top_iff_isIso]
    exact Subfunctor.range_eq_top p
  exact isExtEquivFor_of_isIso _

end Density

end CategoryTheory
