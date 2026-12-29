/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Ext.FilteredColimit
import TauCeti.Algebra.Homology.Ext.Biproduct
import TauCeti.CategoryTheory.Sites.FilteredColimit
import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Presentable.Finite
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.FreeResolution
import TauCeti.CategoryTheory.Sites.SheafCohomology.LocalVanishing
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import TauCeti.CategoryTheory.Sites.Whiskering
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Cohomology on a site commutes with filtered colimits

Let `B` be a class of objects of a site, and let `Cov` be a collection of finite coverings of the
objects of `B`, whose nonempty finite fibre products exist and lie in `B`. Suppose that every
covering of an object of `B` is refined by a covering in `Cov`. Then for `U` in `B` and every `n`,
the functor `Hⁿ(U, -)` on abelian sheaves commutes with small filtered colimits.

Sections of abelian sheaves and sheaves of modules over an object of `B` also commute with
filtered colimits. Thus the free module sheaf on such an object is finitely presentable.

The class `B` need not contain a terminal object. When it does, the cohomology of the site commutes
with small filtered colimits as well.

In degree zero, finiteness of the coverings lets the sections of a filtered colimit over `U` be
glued at one stage of the diagram. The positive degrees then follow from
`CategoryTheory.Abelian.Ext.isColimitOn_of_isResolved`, since a class of positive degree vanishes
on some covering in `Cov`, and the free abelian sheaf on `U` is resolved by the finite biproducts
of the free abelian sheaves on the fibre products of the members of that covering.

## Main definitions

* `TauCeti.CategoryTheory.IsFiniteCechBasis`: the conditions on `B` and `Cov`.

## Main results

In the namespace `TauCeti.CategoryTheory`:

* `IsFiniteCechBasis.preservesColimitsOfShape_sheafSections`: sections of abelian sheaves
  over an object of `B` preserve filtered colimits.
* `IsFiniteCechBasis.preservesColimitsOfShape_sheafSections_moduleCat`: the same for modules.
* `IsFiniteCechBasis.isFinitelyPresentable_freeModuleYonedaSheafFunctor_obj`: the free module
  sheaf on an object of `B` is finitely presentable.
* `IsFiniteCechBasis.preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation`:
  `Hⁿ(U, -)` preserves small filtered colimits for `U` in `B`.
* `IsFiniteCechBasis.isIso_colimit_post_cohomologyPresheafFunctor_comp_evaluation`:
  the comparison map `colim Hⁿ(U, K_i) ⟶ Hⁿ(U, colim K_i)` is an isomorphism.
* `IsFiniteCechBasis.preservesColimitsOfShape_functorH`: the same for the
  cohomology of the site, when it has a terminal object in `B`.

## References

* [Stacks: Tag 0739](https://stacks.math.columbia.edu/tag/0739), in the section with
  [Tag 0737](https://stacks.math.columbia.edu/tag/0737).
-/

public section

noncomputable section

universe w w' v u

open CategoryTheory Limits Opposite Abelian

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A class `B` of objects of a site and a collection `Cov` of finite coverings of the objects of
`B`, such that the nonempty finite fibre products of members of a covering in `Cov` exist and lie in
`B`, and every covering of an object of `B` is refined by a covering in `Cov`. Nothing is asked of
the families which `Cov` assigns to an object outside `B`. -/
structure IsFiniteCechBasis (J : GrothendieckTopology C) (B : ObjectProperty C)
    (Cov : ∀ U : C, Set (PreZeroHypercover.{v} U)) : Prop where
  /-- The coverings in `Cov` are finite. -/
  finite {U : C} (hU : B U) {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) : Finite E.I₀
  /-- The families in `Cov` are coverings. -/
  sieve₀_mem {U : C} (hU : B U) {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) : E.sieve₀ ∈ J U
  /-- The nonempty finite fibre products of members of a covering in `Cov` exist. -/
  hasWidePullback {U : C} (hU : B U) {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) (n : ℕ)
    (a : Fin (n + 1) → E.I₀) : HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)
  /-- The nonempty finite fibre products of members of a covering in `Cov` lie in `B`. -/
  widePullback_mem {U : C} (hU : B U) {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) (n : ℕ)
    (a : Fin (n + 1) → E.I₀) [HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)] :
    B (widePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k))
  /-- Every covering of an object of `B` is refined by a covering in `Cov`. -/
  exists_sieve₀_le {U : C} (hU : B U) {S : Sieve U} (hS : S ∈ J U) :
    ∃ E ∈ Cov U, E.sieve₀ ≤ S

namespace IsFiniteCechBasis

variable {J : GrothendieckTopology C} {B : ObjectProperty C}
  {Cov : ∀ U : C, Set (PreZeroHypercover.{v} U)}
  {I : Type v} [SmallCategory I] [IsFiltered I]

section Sections

variable [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  {K : I ⥤ Sheaf J AddCommGrpCat.{v}} {c : Cocone K}

/-- Over an object of `B`, a section of a member of a filtered diagram which vanishes in the
colimit vanishes at a later stage. -/
private lemma exists_map_app_eq_zero (h : IsFiniteCechBasis J B Cov) (hc : IsColimit c) {U : C}
    (hU : B U) (i : I) (t : (K.obj i).obj.obj (op U)) (ht : (c.ι.app i).hom.app (op U) t = 0) :
    ∃ (j : I) (φ : i ⟶ j), (K.map φ).hom.app (op U) t = 0 := by
  obtain ⟨S, hS, H⟩ := Sheaf.exists_sieve_exists_map_app_eq hc i t 0 (by rw [ht, map_zero])
  obtain ⟨E, hE, hES⟩ := h.exists_sieve₀_le hU hS
  have := h.finite hU hE
  have := Fintype.ofFinite E.I₀
  choose k φ hφ using fun a ↦ H (E.f a) (hES _ (E.sieve₀_f a))
  obtain ⟨m, ψ, θ, hθ⟩ := IsFiltered.wideSpan φ
  refine ⟨m, ψ, E.ext_of_sieve₀_mem _ (h.sieve₀_mem hU hE) fun a ↦ ?_⟩
  rw [← NatTrans.naturality_apply, map_zero, ← hθ a, K.map_comp, Sheaf.comp_hom_app_apply, hφ a,
    map_zero, map_zero, map_zero]

/-- Let `t` and `t'` be sections of a member of a filtered diagram over two members of a covering
in `Cov`. If their images in the colimit are restrictions of one section, then at a later stage `t`
and `t'` agree on every object over both members of the covering. -/
private lemma exists_restrict_eq (h : IsFiniteCechBasis J B Cov) (hc : IsColimit c) {U : C}
    (hU : B U) {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) (s : c.pt.obj.obj (op U))
    {k : I} {a b : E.I₀} (t : (K.obj k).obj.obj (op (E.X a))) (t' : (K.obj k).obj.obj (op (E.X b)))
    (ht : (c.ι.app k).hom.app _ t = c.pt.obj.map (E.f a).op s)
    (ht' : (c.ι.app k).hom.app _ t' = c.pt.obj.map (E.f b).op s) :
    ∃ (j : I) (ψ : k ⟶ j), ∀ ⦃Z : C⦄ (g : Z ⟶ E.X a) (g' : Z ⟶ E.X b), g ≫ E.f a = g' ≫ E.f b →
      (K.obj j).obj.map g.op ((K.map ψ).hom.app _ t) =
        (K.obj j).obj.map g'.op ((K.map ψ).hom.app _ t') := by
  have := h.hasWidePullback hU hE 1 ![a, b]
  let P : C := widePullback U (fun j ↦ E.X (![a, b] j)) fun j ↦ E.f (![a, b] j)
  let p : P ⟶ E.X a := WidePullback.π (fun j ↦ E.f (![a, b] j)) 0
  let p' : P ⟶ E.X b := WidePullback.π (fun j ↦ E.f (![a, b] j)) 1
  have hp : p ≫ E.f a = p' ≫ E.f b :=
    (WidePullback.π_arrow (fun j ↦ E.f (![a, b] j)) 0).trans
      (WidePullback.π_arrow (fun j ↦ E.f (![a, b] j)) 1).symm
  have hs : c.pt.obj.map p.op (c.pt.obj.map (E.f a).op s) =
      c.pt.obj.map p'.op (c.pt.obj.map (E.f b).op s) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp, hp]
  -- The difference of the restrictions to the fibre product vanishes in the colimit.
  obtain ⟨j, ψ, hψ⟩ := h.exists_map_app_eq_zero hc (h.widePullback_mem hU hE 1 ![a, b]) k
    ((K.obj k).obj.map p.op t - (K.obj k).obj.map p'.op t') (by
      rw [map_sub, sub_eq_zero, NatTrans.naturality_apply, NatTrans.naturality_apply, ht, ht']
      exact hs)
  rw [map_sub, sub_eq_zero, NatTrans.naturality_apply, NatTrans.naturality_apply] at hψ
  refine ⟨j, ψ, fun Z g g' hg ↦ ?_⟩
  let l : Z ⟶ P := WidePullback.lift (g ≫ E.f a) (Fin.cons g (Fin.cons g' finZeroElim))
    (by intro j; fin_cases j; exacts [rfl, hg.symm])
  have hl : l ≫ p = g := WidePullback.lift_π _ _ _ _ 0
  have hl' : l ≫ p' = g' := WidePullback.lift_π _ _ _ _ 1
  rw [← hl, ← hl', op_comp, op_comp, Functor.map_comp, Functor.map_comp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hψ]

/-- Over an object of `B`, a section of a filtered colimit of sheaves comes from a member of the
diagram. -/
private lemma exists_ι_app_eq (h : IsFiniteCechBasis J B Cov) (hc : IsColimit c) {U : C}
    (hU : B U) (s : c.pt.obj.obj (op U)) :
    ∃ (i : I) (t : (K.obj i).obj.obj (op U)), (c.ι.app i).hom.app (op U) t = s := by
  classical
  obtain ⟨S, hS, H⟩ := Sheaf.exists_sieve_exists_ι_app_eq hc s
  obtain ⟨E, hE, hES⟩ := h.exists_sieve₀_le hU hS
  have := h.finite hU hE
  have := Fintype.ofFinite E.I₀
  -- Lift the restrictions of `s` to the members of a finite covering, at a common stage `k`.
  choose i t ht using fun a ↦ H (E.f a) (hES _ (E.sieve₀_f a))
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
  let φ (a : E.I₀) : i a ⟶ k := (hk (Finset.mem_image_of_mem i (Finset.mem_univ a))).some
  let t' (a : E.I₀) : (K.obj k).obj.obj (op (E.X a)) := (K.map (φ a)).hom.app _ (t a)
  have ht' (a : E.I₀) : (c.ι.app k).hom.app _ (t' a) = c.pt.obj.map (E.f a).op s :=
    (Sheaf.ι_app_map_app c (φ a) (t a)).trans (ht a)
  -- At a later stage `m`, the lifts agree on overlaps, so they glue.
  choose j ψ hψ using fun a : E.I₀ × E.I₀ ↦
    h.exists_restrict_eq hc hU hE s (t' a.1) (t' a.2) (ht' a.1) (ht' a.2)
  obtain ⟨m, χ, θ, hθ⟩ := IsFiltered.wideSpan ψ
  have hF := (K.obj m).isSheaf_obj_comp (forget AddCommGrpCat.{v})
  obtain ⟨r, hr, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    ((Presieve.isSheafFor_iff_generate _).2 (hF _ (h.sieve₀_mem hU hE)))
    (fun a ↦ (K.map χ).hom.app _ (t' a)) (by
      intro a b Z g g' hg
      have hχ {W : Cᵒᵖ} (y : (K.obj k).obj.obj W) : (K.map χ).hom.app W y =
          (K.map (θ (a, b))).hom.app W ((K.map (ψ (a, b))).hom.app W y) := by
        rw [← hθ (a, b), K.map_comp, Sheaf.comp_hom_app_apply]
      have h₁ := congrArg ((K.map (θ (a, b))).hom.app _) (hψ (a, b) g g' hg)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ← hχ, ← hχ] at h₁
      -- The goal is `h₁` for the underlying presheaf of sets, whose restriction maps are the
      -- functions underlying those of `(K.obj m).obj`.
      exact h₁)
  refine ⟨m, r, E.ext_of_sieve₀_mem _ (h.sieve₀_mem hU hE) fun a ↦ ?_⟩
  rw [← NatTrans.naturality_apply]
  exact (congrArg ((c.ι.app m).hom.app _) (hr a)).trans
    ((Sheaf.ι_app_map_app c χ (t' a)).trans (ht' a))

end Sections

section Cohomology

variable [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- The free abelian sheaves on the objects of `B`. -/
private def freeSheaves (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]
    (B : ObjectProperty C) : ObjectProperty (Sheaf J AddCommGrpCat.{v}) := fun M ↦
  ∃ U, B U ∧ (freeYonedaSheafFunctor J).obj U = M

/-- The finite biproducts of free abelian sheaves on objects of `B`. -/
private def finiteFreeSheaves (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]
    (B : ObjectProperty C) : ObjectProperty (Sheaf J AddCommGrpCat.{v}) := fun M ↦
  ∃ (κ : Type v) (_ : Finite κ) (Y : κ → Sheaf J AddCommGrpCat.{v}) (b : Bicone Y),
    Nonempty b.IsBilimit ∧ (∀ k, freeSheaves J B (Y k)) ∧ b.pt = M

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- For a covering in `Cov`, the sheaves `cechFreeSheaf` with at least one lift are finite
biproducts of free abelian sheaves on objects of `B`. -/
private lemma finiteFreeSheaves_cechFreeSheaf (h : IsFiniteCechBasis J B Cov) {U : C}
    (hU : B U) {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) (n : ℕ) :
    finiteFreeSheaves J B (E.cechFreeSheaf J (n + 1)) := by
  have := h.finite hU hE
  have := h.hasWidePullback hU hE n
  exact ⟨_, inferInstance, _, E.cechFreeSheafBicone J, ⟨E.isBilimitCechFreeSheafBicone J⟩,
    fun a ↦ ⟨_, h.widePullback_mem hU hE n a, rfl⟩, E.cechFreeSheafBicone_pt J⟩

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- The free abelian sheaf on an object of `B` has a resolution by finite biproducts of free abelian
sheaves on objects of `B`. -/
private lemma isResolved_freeYonedaSheaf (h : IsFiniteCechBasis J B Cov) {U : C} (hU : B U) :
    (finiteFreeSheaves J B).IsResolved ((freeYonedaSheafFunctor J).obj U) := by
  obtain ⟨E, hE, -⟩ := h.exists_sieve₀_le hU (J.top_mem U)
  obtain ⟨N, f, w, hN, hNS⟩ := E.exists_shortExact_cechFreeSheafπ J (h.sieve₀_mem hU hE)
    fun n ↦ h.finiteFreeSheaves_cechFreeSheaf hU hE (n + 1)
  exact .of_shortExact hNS hN (h.finiteFreeSheaves_cechFreeSheaf hU hE 0)

/-- A class of positive degree on an object of `B` is killed by the free resolution of a covering
in `Cov`. -/
private lemma exists_shortExact_comp_eq_zero [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (h : IsFiniteCechBasis J B Cov) {U : C} (hU : B U) (n : ℕ) (F : Sheaf J AddCommGrpCat.{v})
    (x : Ext ((freeYonedaSheafFunctor J).obj U) F (n + 1)) :
    ∃ (N X : Sheaf J AddCommGrpCat.{v}) (f : N ⟶ X) (g : X ⟶ (freeYonedaSheafFunctor J).obj U)
      (w : f ≫ g = 0), (finiteFreeSheaves J B).IsResolved N ∧ finiteFreeSheaves J B X ∧
        (ShortComplex.mk f g w).ShortExact ∧ (Ext.mk₀ g).comp x (zero_add (n + 1)) = 0 := by
  -- The class vanishes on a covering sieve, so on the members of a covering `E` in `Cov`.
  obtain ⟨E, hE, hES⟩ := h.exists_sieve₀_le hU
    (F.cohomologyPresheaf_equalizerSieve_zero_mem n ((F.H'AddEquivExt (n + 1) U).symm x))
  have := h.finite hU hE
  have := h.hasWidePullback hU hE 0
  obtain ⟨N, f, w, hN, hNS⟩ := E.exists_shortExact_cechFreeSheafπ J (h.sieve₀_mem hU hE)
    fun n ↦ h.finiteFreeSheaves_cechFreeSheaf hU hE (n + 1)
  refine ⟨N, _, f, _, w, hN, h.finiteFreeSheaves_cechFreeSheaf hU hE 0, hNS, ?_⟩
  refine Ext.ext_of_isBilimit (E.isBilimitCechFreeSheafBicone J (n := 1)) fun a ↦ ?_
  have hbase : E.sieve₀ (WidePullback.base fun k ↦ E.f (a k)) := by
    rw [← WidePullback.π_arrow (fun k ↦ E.f (a k)) 0]
    exact E.sieve₀.downward_closed (E.sieve₀_f _) _
  refine ((Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_).trans (Ext.comp_zero _ _ _ _ _).symm
  have hx := hES _ hbase
  rw [Presheaf.equalizerSieve_apply, map_zero] at hx
  rw [PreZeroHypercover.cechFreeSheafBicone_ι_comp_cechFreeSheafπ, ← F.cohomologyPresheaf_map_apply]
  -- `Sheaf.H'AddEquivExt` is the identity, so `hx` is the statement about `x` itself.
  exact hx

variable {K : I ⥤ Sheaf J AddCommGrpCat.{v}} {c : Cocone K}
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- In degree zero, `Ext` out of the free abelian sheaf on an object of `B` sends a colimit cocone
to a colimit cocone. -/
private lemma isColimitOn_zero (h : IsFiniteCechBasis J B Cov) (hc : IsColimit c) {U : C}
    (hU : B U) :
    Ext.IsColimitOn c ((freeYonedaSheafFunctor J).obj U) 0 where
  surj x := by
    obtain ⟨i, t, ht⟩ := h.exists_ι_app_eq hc hU
      (freeYonedaSheafSectionsEquiv J U c.pt (Ext.addEquiv₀ x))
    refine ⟨i, Ext.mk₀ ((freeYonedaSheafSectionsEquiv J U _).symm t), ?_⟩
    rw [Ext.mk₀_comp_mk₀, ← Ext.mk₀_addEquiv₀_apply x]
    congr 1
    apply (freeYonedaSheafSectionsEquiv J U c.pt).injective
    refine (freeYonedaSheafSectionsEquiv_naturality_right J _ _).trans ?_
    rw [AddEquiv.apply_symm_apply, ht]
  inj i y hy := by
    obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective y
    rw [Ext.addEquiv₀_symm_apply, Ext.mk₀_comp_mk₀] at hy
    have hf : f ≫ c.ι.app i = 0 := by
      simpa using congrArg Ext.addEquiv₀ hy
    obtain ⟨j, φ, hφ⟩ := h.exists_map_app_eq_zero hc hU i (freeYonedaSheafSectionsEquiv J U _ f)
      ((freeYonedaSheafSectionsEquiv_naturality_right J _ _).symm.trans
        ((congrArg _ hf).trans (map_zero _)))
    refine ⟨j, φ, ?_⟩
    rw [Ext.addEquiv₀_symm_apply, Ext.mk₀_comp_mk₀]
    have : f ≫ K.map φ = 0 := (freeYonedaSheafSectionsEquiv J U _).injective (by
      rw [freeYonedaSheafSectionsEquiv_naturality_right, hφ, map_zero])
    rw [this, Ext.mk₀_zero]

/-- For `U` in `B` and a filtered colimit cocone `c` of abelian sheaves, `Hⁿ(U, c.pt)` is the
colimit of the groups `Hⁿ(U, K_i)`, in elementwise form. -/
theorem isColimitOn_freeYonedaSheaf (h : IsFiniteCechBasis J B Cov) (hc : IsColimit c) {U : C}
    (hU : B U) (n : ℕ) : Ext.IsColimitOn c ((freeYonedaSheafFunctor J).obj U) n := by
  refine Ext.isColimitOn_of_isResolved (G := freeSheaves J B) (P := finiteFreeSheaves J B)
    (fun _ hX ↦ hX) ?_ ?_ n (h.isResolved_freeYonedaSheaf hU)
  · rintro _ ⟨V, hV, rfl⟩
    exact h.isColimitOn_zero hc hV
  · rintro _ ⟨V, hV, rfl⟩ n F x
    exact h.exists_shortExact_comp_eq_zero hV n F x

/-- **Cohomology commutes with filtered colimits.** Let `B` be a class of objects of a site and
`Cov` a collection of finite coverings of the objects of `B`, whose nonempty finite fibre products
exist and lie in `B`, and which refine every covering of an object of `B`. Then for `U` in `B` and
every `n`, the functor `Hⁿ(U, -)` on abelian sheaves preserves essentially small filtered
colimits. -/
theorem preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation
    (h : IsFiniteCechBasis J B Cov) {U : C} (hU : B U) (n : ℕ)
    (I : Type w) [Category.{w'} I] [EssentiallySmall.{v} I] [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.cohomologyPresheafFunctor J n ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)) := by
  let e := equivSmallModel.{v} I
  have : IsFiltered (SmallModel.{v} I) := .of_equivalence e
  have : ReflectsColimitsOfShape (SmallModel.{v} I) (forget AddCommGrpCat.{v}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  have : PreservesColimitsOfShape (SmallModel.{v} I)
      (extFunctorObj ((freeYonedaSheafFunctor J).obj U) n) :=
    ⟨⟨fun hc ↦ ⟨(h.isColimitOn_freeYonedaSheaf hc hU n).isColimit⟩⟩⟩
  have := preservesColimitsOfShape_of_equiv e.symm
    (extFunctorObj ((freeYonedaSheafFunctor J).obj U) n)
  exact preservesColimitsOfShape_of_natIso
    (Sheaf.cohomologyPresheafEvaluationIsoExtFunctorObj J n U).symm

/-- For `U` in `B` and an essentially small filtered diagram `K` of abelian sheaves, the comparison
map `colim Hⁿ(U, K_i) ⟶ Hⁿ(U, colim K_i)` is an isomorphism, the colimit on the right being taken in
abelian sheaves. -/
theorem isIso_colimit_post_cohomologyPresheafFunctor_comp_evaluation
    (h : IsFiniteCechBasis J B Cov) {U : C} (hU : B U) (n : ℕ) {I : Type w} [Category.{w'} I]
    [EssentiallySmall.{v} I] [IsFiltered I] [HasColimitsOfShape I AddCommGrpCat.{v}]
    (K : I ⥤ Sheaf J AddCommGrpCat.{v}) :
    IsIso (colimit.post K (Sheaf.cohomologyPresheafFunctor J n ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U))) := by
  have := h.preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation hU n I
  infer_instance

/-- **Global cohomology commutes with filtered colimits** when the site has a terminal object in
`B`. -/
theorem preservesColimitsOfShape_functorH (h : IsFiniteCechBasis J B Cov) {T : C}
    (hT : IsTerminal T) (hTB : B T) (n : ℕ) (I : Type w) [Category.{w'} I]
    [EssentiallySmall.{v} I] [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.functorH J n : Sheaf J AddCommGrpCat.{v} ⥤ _) :=
  have := h.preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation hTB n I
  preservesColimitsOfShape_of_natIso (Sheaf.cohomologyPresheafEvaluationIsoFunctorH J n hT)

end Cohomology

variable [HasSheafify J AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- On a finite Čech basis, sections of abelian sheaves over a basis object `U`
preserve essentially small filtered colimits. -/
theorem preservesColimitsOfShape_sheafSections (h : IsFiniteCechBasis J B Cov) {U : C}
    (hU : B U) (I : Type w) [Category.{w'} I] [EssentiallySmall.{v} I] [IsFiltered I] :
    PreservesColimitsOfShape I ((sheafSections J AddCommGrpCat.{v}).obj (op U)) := by
  let e := equivSmallModel.{v} I
  have : IsFiltered (SmallModel.{v} I) := .of_equivalence e
  have : ReflectsColimitsOfShape (SmallModel.{v} I) (forget AddCommGrpCat.{v}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  let S := (sheafSections J AddCommGrpCat.{v}).obj (op U)
  have : PreservesColimitsOfShape (SmallModel.{v} I) (S ⋙ forget AddCommGrpCat.{v}) := by
    refine ⟨?_⟩
    intro K
    refine ⟨fun {c} hc ↦ ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩⟩
    · intro x
      obtain ⟨i, t, ht⟩ := h.exists_ι_app_eq hc hU x
      exact ⟨i, t, ht.symm⟩
    · intro i x y hxy
      -- Work in the group of sections before applying the forgetful functor.
      let a : (K.obj i).obj.obj (op U) := x
      let b : (K.obj i).obj.obj (op U) := y
      change (c.ι.app i).hom.app (op U) a = (c.ι.app i).hom.app (op U) b at hxy
      obtain ⟨j, φ, hφ⟩ := h.exists_map_app_eq_zero hc hU i (a - b)
        (by rw [map_sub, hxy, sub_self])
      rw [map_sub] at hφ
      have he := sub_eq_zero.mp hφ
      exact ⟨j, φ, he⟩
  have : PreservesColimitsOfShape (SmallModel.{v} I) S :=
    preservesColimitsOfShape_of_reflects_of_preserves S (forget AddCommGrpCat.{v})
  exact preservesColimitsOfShape_of_equiv e.symm S

variable (Λ : Type v) [Ring Λ] [HasWeakSheafify J (ModuleCat.{v} Λ)]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v})]
  [J.PreservesSheafification (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v})]

/-- On a finite Čech basis, sections of sheaves of modules over a basis object `U`
preserve essentially small filtered colimits. -/
theorem preservesColimitsOfShape_sheafSections_moduleCat (h : IsFiniteCechBasis J B Cov)
    {U : C} (hU : B U) (I : Type w) [Category.{w'} I] [EssentiallySmall.{v} I] [IsFiltered I] :
    PreservesColimitsOfShape I ((sheafSections J (ModuleCat.{v} Λ)).obj (op U)) := by
  let K := SmallModel.{v} I
  have : IsFiltered K := .of_equivalence (equivSmallModel I)
  have := h.preservesColimitsOfShape_sheafSections hU K
  have := Functor.preservesColimitsOfShape_sheafCompose_of_preservesSheafification
    (J := J) (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v}) K
  -- the abelian group of sections of the underlying abelian sheaf is that of the module of sections
  have : PreservesColimitsOfShape K
      ((sheafSections J (ModuleCat.{v} Λ)).obj (op U) ⋙
        forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v}) :=
    inferInstanceAs (PreservesColimitsOfShape K
      (sheafCompose J (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v}) ⋙
        (sheafSections J AddCommGrpCat.{v}).obj (op U)))
  have : PreservesColimitsOfShape K
      ((sheafSections J (ModuleCat.{v} Λ)).obj (op U)) :=
    preservesColimitsOfShape_of_reflects_of_preserves _
      (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v})
  exact preservesColimitsOfShape_of_equiv (equivSmallModel I).symm _

/-- The free module sheaf on an object of a finite Čech basis is finitely presentable. -/
theorem isFinitelyPresentable_freeModuleYonedaSheafFunctor_obj (h : IsFiniteCechBasis J B Cov)
    {U : C} (hU : B U) :
    IsFinitelyPresentable.{v} ((freeModuleYonedaSheafFunctor J Λ).obj U) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun I _ _ ↦ ?_⟩
  have := h.preservesColimitsOfShape_sheafSections_moduleCat Λ hU I
  -- Morphisms of sheaves live in the maximum of the object and morphism universes.
  let e : (((sheafSections J (ModuleCat.{v} Λ)).obj (op U) ⋙ forget (ModuleCat.{v} Λ)) ⋙
      uliftFunctor.{u}).CorepresentableBy ((freeModuleYonedaSheafFunctor J Λ).obj U) :=
    Functor.corepresentableByUliftFunctorEquiv.symm (freeModuleYonedaSheafCorepresentableBy J Λ U)
  exact preservesColimitsOfShape_of_natIso e.toIso.symm

end IsFiniteCechBasis

end TauCeti.CategoryTheory
