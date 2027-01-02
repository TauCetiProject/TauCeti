/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Mono
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Represented

/-!
# The quotient sheaf as a quotient of the functor of points

Let `J` be a subcanonical topology on a category `C` with morphisms in `Type v`, such that
presheaves of `Type v` on `C` have a `J`-sheafification. This holds on a small site, and on a large
one with cofinal small covers, such as the big fppf site of schemes. For a pre-relation
`s, t : R ⟶ U`, the quotient sheaf `TauCeti.CategoryTheory.quotientSheaf.{0} J s t` then has values
in `Type v`, like the presheaf `yoneda.obj U`. The general API of the quotient sheaf uses the
universe-lifted `J.uliftYoneda`. This file restates its universal property and the recognition of
quotients for `yoneda` and morphisms of presheaves, by transport along
`CategoryTheory.GrothendieckTopology.uliftYonedaIsoYoneda`. This is the form needed for sheaves
given as presheaves with a property, such as algebraic spaces.

## Main definitions

* `TauCeti.CategoryTheory.quotientSheaf.yonedaπ J s t`: the projection from `yoneda.obj U` to the
  underlying presheaf of `U/R`.
* `TauCeti.CategoryTheory.quotientSheaf.yonedaDesc`: the factorisation of an `R`-invariant morphism
  `yoneda.obj U ⟶ F` to a sheaf through `U/R`.
* `TauCeti.CategoryTheory.quotientSheaf.isoOfIsKernelPair`: a sheaf `F` with a locally surjective
  morphism `yoneda.obj U ⟶ F` with kernel pair `yoneda.obj R` is `U/R`.
* `TauCeti.CategoryTheory.quotientSheaf.yonedaIso`: an isomorphism of `U/R` with the representable
  sheaf `J.uliftYoneda.obj M`, as an isomorphism with `yoneda.obj M`.

## Main results

* `TauCeti.CategoryTheory.quotientSheaf.isKernelPair_yonedaπ`: for an equivalence relation, the
  kernel pair of the projection is `yoneda.obj R`.
* `TauCeti.CategoryTheory.quotientSheaf.isKernelPair_of_yonedaπ_comp_eq`: if moreover `U/R` embeds
  in `yoneda.obj X`, then `R` is the kernel pair of the resulting morphism `U ⟶ X`.
* `TauCeti.CategoryTheory.quotientSheaf.isPullback_yoneda_map_comp_yonedaπ`: for an equivalence
  relation, the base change of `yoneda.obj V ⟶ yoneda.obj U ⟶ U/R` along the projection is
  `V ×_U R ⟶ U`.
* `TauCeti.CategoryTheory.quotientSheaf.exists_isPullback_yoneda_map_restrictRel`: for an
  equivalence relation restricted along a morphism `g : U' ⟶ U`, the base change of `U'/R' ⟶ U/R`
  along the projection is the image of `U' ×_U R ⟶ U`, when this map is a covering of a subobject
  of `U`.
* `TauCeti.CategoryTheory.quotientSheaf.yoneda_hom_ext`: morphisms from `U/R` to a sheaf agree when
  they agree after the projection.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]
  {R U : C} (s t : R ⟶ U)

section HasWeakSheafify

variable [HasWeakSheafify J (Type v)]

/-- The projection `yoneda.obj U ⟶ U/R` onto the underlying presheaf of the quotient sheaf, sending
a point of `U` to its class. -/
noncomputable def quotientSheaf.yonedaπ : yoneda.obj U ⟶ (quotientSheaf.{0} J s t).obj :=
  ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J).inv.app U ≫
    quotientSheaf.π.{0} J s t).hom

/-- `quotientSheaf.yonedaπ` is the underlying morphism of presheaves of `quotientSheaf.π`,
precomposed with the comparison of `J.yoneda` with `J.uliftYoneda`. -/
theorem quotientSheaf.yonedaπ_def :
    quotientSheaf.yonedaπ J s t = ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J).inv.app U ≫
      quotientSheaf.π.{0} J s t).hom :=
  (rfl)

/-- The projection `quotientSheaf.yonedaπ` followed by a morphism `f` of sheaves out of the quotient
sheaf, as the underlying morphism of a composite of morphisms of sheaves. -/
theorem quotientSheaf.yonedaπ_comp_hom {G : Sheaf J (Type v)} (f : quotientSheaf.{0} J s t ⟶ G) :
    quotientSheaf.yonedaπ J s t ≫ f.hom =
      ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J).inv.app U ≫
        quotientSheaf.π.{0} J s t ≫ f).hom := by
  rw [quotientSheaf.yonedaπ_def, ← ObjectProperty.FullSubcategory.comp_hom, Category.assoc]

/-- The morphism `yoneda.map i` followed by the projection onto `U/R`, as the underlying morphism of
a composite of morphisms of sheaves. -/
private theorem quotientSheaf.yoneda_map_comp_yonedaπ {V : C} (i : V ⟶ U) :
    yoneda.map i ≫ quotientSheaf.yonedaπ J s t =
      ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J).inv.app V ≫
        J.uliftYoneda.{0}.map i ≫ quotientSheaf.π.{0} J s t).hom := by
  rw [← NatTrans.naturality_assoc, ObjectProperty.FullSubcategory.comp_hom,
    GrothendieckTopology.yoneda_map_hom, quotientSheaf.yonedaπ_def]

/-- The projection coequalises the two morphisms `yoneda.obj R ⟶ yoneda.obj U`. -/
@[reassoc]
theorem quotientSheaf.yonedaπ_condition :
    yoneda.map t ≫ quotientSheaf.yonedaπ J s t = yoneda.map s ≫ quotientSheaf.yonedaπ J s t := by
  rw [quotientSheaf.yoneda_map_comp_yonedaπ, quotientSheaf.yoneda_map_comp_yonedaπ,
    quotientSheaf.condition]

/-- The morphism `U/R ⟶ V/R'` of quotient sheaves induced by compatible morphisms `a : U ⟶ V` and
`r : R ⟶ R'` is compatible with the projections from `yoneda.obj U` and `yoneda.obj V`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.yonedaπ_map_hom {R' V : C} {s' t' : R' ⟶ V} (a : U ⟶ V) (r : R ⟶ R')
    (hs : r ≫ s' = s ≫ a) (ht : r ≫ t' = t ≫ a) :
    quotientSheaf.yonedaπ J s t ≫ (quotientSheaf.map.{0} J a r hs ht).hom =
      yoneda.map a ≫ quotientSheaf.yonedaπ J s' t' := by
  rw [quotientSheaf.yonedaπ_comp_hom, quotientSheaf.π_map, quotientSheaf.yoneda_map_comp_yonedaπ]

variable {J s t}

/-- An isomorphism of the quotient sheaf `U/R` with the representable sheaf `J.uliftYoneda.obj M`,
as an isomorphism of its underlying presheaf with `yoneda.obj M`. -/
noncomputable def quotientSheaf.yonedaIso {M : C}
    (e : quotientSheaf.{0} J s t ≅ J.uliftYoneda.{0}.obj M) :
    (quotientSheaf.{0} J s t).obj ≅ yoneda.obj M :=
  (sheafToPresheaf _ _).mapIso (e ≪≫ (GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J).app M)

/-- `quotientSheaf.yonedaIso e` is the underlying isomorphism of presheaves of `e` followed by the
comparison of `J.uliftYoneda` with `J.yoneda`. -/
theorem quotientSheaf.yonedaIso_def {M : C}
    (e : quotientSheaf.{0} J s t ≅ J.uliftYoneda.{0}.obj M) :
    quotientSheaf.yonedaIso e = (sheafToPresheaf _ _).mapIso
      (e ≪≫ (GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J).app M) :=
  (rfl)

/-- If the projection onto the quotient sheaf followed by `e` is induced by `q : U ⟶ M`, then so is
`quotientSheaf.yonedaπ` followed by `quotientSheaf.yonedaIso e`. -/
@[reassoc]
theorem quotientSheaf.yonedaπ_yonedaIso_hom {M : C}
    (e : quotientSheaf.{0} J s t ≅ J.uliftYoneda.{0}.obj M) {q : U ⟶ M}
    (he : quotientSheaf.π.{0} J s t ≫ e.hom = J.uliftYoneda.{0}.map q) :
    quotientSheaf.yonedaπ J s t ≫ (quotientSheaf.yonedaIso e).hom = yoneda.map q := by
  let c := GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J
  -- The identity of morphisms of sheaves, by naturality of the comparison `c`.
  have h : c.inv.app U ≫ quotientSheaf.π.{0} J s t ≫ e.hom ≫ c.hom.app M = J.yoneda.map q := by
    simp only [reassoc_of% he, NatTrans.naturality, Iso.inv_hom_id_app_assoc]
  simpa only [quotientSheaf.yonedaIso_def, Functor.mapIso_hom, Iso.trans_hom, Iso.app_hom,
    ObjectProperty.ι_map, quotientSheaf.yonedaπ_comp_hom, GrothendieckTopology.yoneda_map_hom]
    using congrArg (·.hom) h

/-- If the projection onto the quotient sheaf followed by `e` is induced by `q : U ⟶ M`, then
`yoneda.map q` followed by the inverse of `quotientSheaf.yonedaIso e` is the projection
`quotientSheaf.yonedaπ`. -/
@[reassoc]
theorem quotientSheaf.yoneda_map_yonedaIso_inv {M : C}
    (e : quotientSheaf.{0} J s t ≅ J.uliftYoneda.{0}.obj M) {q : U ⟶ M}
    (he : quotientSheaf.π.{0} J s t ≫ e.hom = J.uliftYoneda.{0}.map q) :
    yoneda.map q ≫ (quotientSheaf.yonedaIso e).inv = quotientSheaf.yonedaπ J s t :=
  (Iso.comp_inv_eq _).2 (quotientSheaf.yonedaπ_yonedaIso_hom e he).symm

variable {F : Cᵒᵖ ⥤ Type v} (hF : Presheaf.IsSheaf J F)

omit [HasWeakSheafify J (Type v)] in
/-- An `R`-invariant morphism `φ : yoneda.obj U ⟶ F` to a sheaf gives an `R`-invariant morphism of
sheaves out of `J.uliftYoneda.obj U`, as needed for `quotientSheaf.desc`. -/
theorem quotientSheaf.uliftYoneda_condition_of_yoneda (φ : yoneda.obj U ⟶ F)
    (hφ : yoneda.map t ≫ φ = yoneda.map s ≫ φ) :
    J.uliftYoneda.{0}.map t ≫ (GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J).hom.app U ≫
        (ObjectProperty.homMk φ : J.yoneda.obj U ⟶ ⟨F, hF⟩) =
      J.uliftYoneda.{0}.map s ≫ (GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J).hom.app U ≫
        (ObjectProperty.homMk φ : J.yoneda.obj U ⟶ ⟨F, hF⟩) := by
  rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc]
  refine congrArg _ (ObjectProperty.hom_ext _ ?_)
  simpa only [ObjectProperty.FullSubcategory.comp_hom, GrothendieckTopology.yoneda_map_hom,
    ObjectProperty.homMk_hom] using hφ

/-- A morphism `φ : yoneda.obj U ⟶ F` to a sheaf which agrees on `t r` and `s r` for every point `r`
of `R` factors through the quotient sheaf. -/
noncomputable def quotientSheaf.yonedaDesc (φ : yoneda.obj U ⟶ F)
    (hφ : yoneda.map t ≫ φ = yoneda.map s ≫ φ) : (quotientSheaf.{0} J s t).obj ⟶ F :=
  (quotientSheaf.desc (F := ⟨F, hF⟩)
    ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J).hom.app U ≫ ObjectProperty.homMk φ)
    (quotientSheaf.uliftYoneda_condition_of_yoneda hF φ hφ)).hom

/-- `quotientSheaf.yonedaDesc` is the underlying morphism of presheaves of `quotientSheaf.desc`. -/
theorem quotientSheaf.yonedaDesc_def (φ : yoneda.obj U ⟶ F)
    (hφ : yoneda.map t ≫ φ = yoneda.map s ≫ φ) :
    quotientSheaf.yonedaDesc hF φ hφ = (quotientSheaf.desc (F := ⟨F, hF⟩)
      ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J).hom.app U ≫ ObjectProperty.homMk φ)
      (quotientSheaf.uliftYoneda_condition_of_yoneda hF φ hφ)).hom :=
  (rfl)

/-- The projection followed by the factorisation through the quotient sheaf is the original
morphism. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.yonedaπ_yonedaDesc (φ : yoneda.obj U ⟶ F)
    (hφ : yoneda.map t ≫ φ = yoneda.map s ≫ φ) :
    quotientSheaf.yonedaπ J s t ≫ quotientSheaf.yonedaDesc hF φ hφ = φ := by
  rw [quotientSheaf.yonedaDesc_def, quotientSheaf.yonedaπ_comp_hom, quotientSheaf.π_desc,
    Iso.inv_hom_id_app_assoc, ObjectProperty.homMk_hom]

include hF in
/-- Two morphisms from the quotient `U/R` to a sheaf agree if they agree after composition with the
projection. -/
theorem quotientSheaf.yoneda_hom_ext {f g : (quotientSheaf.{0} J s t).obj ⟶ F}
    (h : quotientSheaf.yonedaπ J s t ≫ f = quotientSheaf.yonedaπ J s t ≫ g) : f = g := by
  let f' : quotientSheaf.{0} J s t ⟶ ⟨F, hF⟩ := ObjectProperty.homMk f
  let g' : quotientSheaf.{0} J s t ⟶ ⟨F, hF⟩ := ObjectProperty.homMk g
  have h' : quotientSheaf.yonedaπ J s t ≫ f'.hom = quotientSheaf.yonedaπ J s t ≫ g'.hom := by
    simpa only [f', g', ObjectProperty.homMk_hom] using h
  rw [quotientSheaf.yonedaπ_comp_hom, quotientSheaf.yonedaπ_comp_hom] at h'
  have := quotientSheaf.hom_ext ((cancel_epi _).1 (ObjectProperty.hom_ext _ h'))
  simpa only [f', g', ObjectProperty.homMk_hom] using congrArg (·.hom) this

end HasWeakSheafify

section HasSheafify

variable [HasSheafify J (Type v)]

/-- The projection `yoneda.obj U ⟶ U/R` is `J`-locally surjective. -/
instance quotientSheaf.isLocallySurjective_yonedaπ :
    Presheaf.IsLocallySurjective J (quotientSheaf.yonedaπ J s t) :=
  have : Sheaf.IsLocallySurjective (quotientSheaf.π.{0} J s t) :=
    quotientSheaf.isLocallySurjective_π.{0}
  quotientSheaf.yonedaπ_def J s t ▸ Sheaf.isLocallySurjective_comp _ _

variable {J s t}

/-- **The kernel pair of the projection is the relation**: for an equivalence relation `(t, s)` on
`U`, the square `yoneda.obj R ⇉ yoneda.obj U ⟶ U/R` is a kernel pair (for schemes and the fppf
topology, Stacks, Lemma 65.10.4 (0265)). -/
theorem quotientSheaf.isKernelPair_yonedaπ (h : IsEquivalenceRelation t s) :
    IsKernelPair (quotientSheaf.yonedaπ J s t) (yoneda.map t) (yoneda.map s) := by
  let e := GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J
  have h' : IsKernelPair
      ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J).inv.app U ≫
        quotientSheaf.π.{0} J s t) (J.yoneda.map t) (J.yoneda.map s) :=
    (quotientSheaf.kernelPair.{0} h).of_iso (e.app R) (e.app U) (e.app U)
      (Iso.refl _) (e.hom.naturality t) (e.hom.naturality s) (by simp [e]) (by simp [e])
  simpa only [ObjectProperty.ι_map, GrothendieckTopology.yoneda_map_hom,
    ← quotientSheaf.yonedaπ_def] using h'.map (sheafToPresheaf _ _)

/-- Let `(t, s)` be an equivalence relation on `U` and `i : U/R ⟶ yoneda.obj X` a monomorphism, for
instance an isomorphism. Then `R` is the kernel pair of the morphism `q : U ⟶ X` given by `i`. -/
theorem quotientSheaf.isKernelPair_of_yonedaπ_comp_eq (h : IsEquivalenceRelation t s) {X : C}
    {q : U ⟶ X} (i : (quotientSheaf.{0} J s t).obj ⟶ yoneda.obj X) [Mono i]
    (hq : quotientSheaf.yonedaπ J s t ≫ i = yoneda.map q) : IsKernelPair q t s := by
  refine .of_map_of_faithful yoneda ?_
  rw [← hq]
  exact (quotientSheaf.isKernelPair_yonedaπ h).comp_of_mono

/-- For an equivalence relation `(t, s)` on `U` and a morphism `σ : V ⟶ U`, the base change of
`yoneda.obj V ⟶ U/R` along the projection `yoneda.obj U ⟶ U/R` is the morphism `(v, r) ↦ s r` on the
pairs with `σ v = t r`. -/
theorem quotientSheaf.isPullback_yoneda_map_comp_yonedaπ (h : IsEquivalenceRelation t s) {V : C}
    (σ : V ⟶ U) [HasPullback σ t] :
    IsPullback (yoneda.map (pullback.fst σ t)) (yoneda.map (pullback.snd σ t ≫ s))
      (yoneda.map σ ≫ quotientSheaf.yonedaπ J s t) (quotientSheaf.yonedaπ J s t) := by
  rw [Functor.map_comp]
  exact ((IsPullback.of_hasPullback σ t).map yoneda).paste_vert
    (quotientSheaf.isKernelPair_yonedaπ h)

/-- Let `(t, s)` be an equivalence relation on `U` and let `g : U' ⟶ U` be a morphism. Suppose that
the map `U' ×_U R ⟶ U`, `(u', r) ↦ s r` with `g u' = t r`, factors as a `J`-covering
`c : U' ×_U R ⟶ W` followed by a monomorphism `i : W ⟶ U`. Then the base change of `U'/R' ⟶ U/R`
along the projection `yoneda.obj U ⟶ U/R` is `yoneda.map i`, where `R'` is the restriction of the
relation along `g`. This is `quotientSheaf.exists_isPullback_map_restrictRel` for underlying
presheaves. -/
theorem quotientSheaf.exists_isPullback_yoneda_map_restrictRel [IsEquivalenceRelation t s]
    {U' W : C} (g : U' ⟶ U) [HasPullback g t] [HasPullback (pullback.snd g t ≫ s) g] (i : W ⟶ U)
    [Mono i] (c : pullback g t ⟶ W) (hc : c ≫ i = pullback.snd g t ≫ s)
    (hcov : Sieve.generate (Presieve.singleton c) ∈ J W) :
    ∃ p, IsPullback (yoneda.map i) p (quotientSheaf.yonedaπ J s t)
      (quotientSheaf.map.{0} J g (restrictRel.proj g t s) (restrictRel.proj_p₂ g t s)
        (restrictRel.proj_p₁ g t s)).hom := by
  let e := GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J
  obtain ⟨p, hp⟩ := quotientSheaf.exists_isPullback_map_restrictRel.{0} (J := J) g i c hc hcov
  have h : IsPullback (J.yoneda.map i) (e.inv.app W ≫ p) (e.inv.app U ≫ quotientSheaf.π.{0} J s t)
      (quotientSheaf.map.{0} J g (restrictRel.proj g t s) (restrictRel.proj_p₂ g t s)
        (restrictRel.proj_p₁ g t s)) :=
    hp.of_iso (e.app W) (e.app U) (Iso.refl _) (Iso.refl _) (e.hom.naturality i) (by simp)
      (by simp) (by simp)
  exact ⟨_, by simpa only [e, ObjectProperty.ι_map, GrothendieckTopology.yoneda_map_hom,
    ← quotientSheaf.yonedaπ_def] using h.map (sheafToPresheaf _ _)⟩

variable {F : Cᵒᵖ ⥤ Type v} (hF : Presheaf.IsSheaf J F)

/-- **Recognition of the quotient.** A sheaf `F` with a locally surjective morphism
`a : yoneda.obj U ⟶ F` whose kernel pair is `yoneda.obj R` is the quotient `U/R`. -/
noncomputable def quotientSheaf.isoOfIsKernelPair (a : yoneda.obj U ⟶ F)
    [Presheaf.IsLocallySurjective J a] (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    (quotientSheaf.{0} J s t).obj ≅ F :=
  have : IsIso (quotientSheaf.yonedaDesc hF a hk.w) := by
    let e := GrothendieckTopology.uliftYonedaIsoYoneda.{0, v} J
    let a' : J.yoneda.obj U ⟶ ⟨F, hF⟩ := ObjectProperty.homMk a
    have : Sheaf.IsLocallySurjective a' := by
      simpa only [a', ObjectProperty.homMk_hom]
    have hk' : IsKernelPair a' (J.yoneda.map t) (J.yoneda.map s) :=
      IsPullback.of_map_of_faithful (sheafToPresheaf _ _)
        (by simpa only [a', ObjectProperty.ι_map, GrothendieckTopology.yoneda_map_hom,
          ObjectProperty.homMk_hom] using hk)
    have := quotientSheaf.isIso_desc_of_isKernelPair (e.hom.app U ≫ a')
      (hk'.of_iso (e.app R).symm (e.app U).symm (e.app U).symm (Iso.refl _)
        (e.inv.naturality t) (e.inv.naturality s) (by simp) (by simp))
    rw [quotientSheaf.yonedaDesc_def, ← ObjectProperty.ι_map]
    exact (sheafToPresheaf _ _).map_isIso _
  asIso (quotientSheaf.yonedaDesc hF a hk.w)

/-- `quotientSheaf.isoOfIsKernelPair hF a hk` is the factorisation of `a` through the quotient. -/
@[simp]
theorem quotientSheaf.isoOfIsKernelPair_hom (a : yoneda.obj U ⟶ F)
    [Presheaf.IsLocallySurjective J a] (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    (quotientSheaf.isoOfIsKernelPair hF a hk).hom = quotientSheaf.yonedaDesc hF a hk.w :=
  (rfl)

/-- The projection followed by `quotientSheaf.isoOfIsKernelPair hF a hk` is `a`. -/
@[reassoc]
theorem quotientSheaf.yonedaπ_isoOfIsKernelPair_hom (a : yoneda.obj U ⟶ F)
    [Presheaf.IsLocallySurjective J a] (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    quotientSheaf.yonedaπ J s t ≫ (quotientSheaf.isoOfIsKernelPair hF a hk).hom = a := by
  rw [quotientSheaf.isoOfIsKernelPair_hom, quotientSheaf.yonedaπ_yonedaDesc]

/-- The morphism `a` followed by the inverse of `quotientSheaf.isoOfIsKernelPair hF a hk` is the
projection. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.comp_isoOfIsKernelPair_inv (a : yoneda.obj U ⟶ F)
    [Presheaf.IsLocallySurjective J a] (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    a ≫ (quotientSheaf.isoOfIsKernelPair hF a hk).inv = quotientSheaf.yonedaπ J s t :=
  (Iso.comp_inv_eq _).2 (quotientSheaf.yonedaπ_isoOfIsKernelPair_hom hF a hk).symm

end HasSheafify

end TauCeti.CategoryTheory
