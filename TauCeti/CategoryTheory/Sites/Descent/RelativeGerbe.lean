/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Bicategory.Functor.SingleObj
public import TauCeti.CategoryTheory.Sites.Descent.Gerbe.LocalCovers
public import TauCeti.CategoryTheory.Sites.Descent.IsGerbe
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda

import TauCeti.CategoryTheory.Sites.Descent.Gerbe.MorphismPullback

/-!
# Relative gerbes

Let `η : F ⟶ G` be a strong transformation of pseudofunctors `LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` and `J`
a Grothendieck topology on `C`. Following Stacks, Lemma 8.11.3 and Definition 8.11.4 (06NY), `η`
is a *relative gerbe* for `J` (`StrongTrans.IsRelativeGerbe`) if

* every object `y` of `G` over `U` lifts along `η` up to isomorphism after pullback along every
  arrow of some `J`-covering sieve of `U`: `η` is *locally essentially surjective*
  (`StrongTrans.IsLocallyEssSurj`), and
* for objects `x`, `x'` of `F` over `U`, every isomorphism `b : η x ≅ η x'` lifts after pullback
  along every arrow `f : V ⟶ U` of some `J`-covering sieve of `U` to an isomorphism
  `F(f) x ≅ F(f) x'` whose image under `η` is the pullback `G(f) b`, read through the naturality
  isomorphisms of `η`. In other words, the maps that `η` induces on the presheaves of
  isomorphisms are locally surjective.

Local essential surjectivity alone does not suffice: on a nonempty category with the trivial
topology `⊥`, in which only maximal sieves cover, a relative gerbe is a transformation whose
components are essentially surjective and surjective on isomorphisms
(`StrongTrans.isRelativeGerbe_bot_iff`), and for the inclusion of a proper subgroup `H < G` the
induced transformation of constant pseudofunctors with fibres the one-object groupoids of `H` and
of `G` is locally essentially surjective but no relative gerbe
(`TauCeti.not_isRelativeGerbe_bot_constSingleObjMap_subtype`).
Every transformation whose components are equivalences, in particular every identity, is a
relative gerbe.

Conversely, if `F` is a stack, `G` a prestack and the components of `η` are fully faithful, then
local essential surjectivity descends: `η` is locally essentially surjective exactly when its
components are essentially surjective, and then they are equivalences of categories
(`StrongTrans.isLocallyEssSurj_iff_essSurj`, `StrongTrans.isEquivalence_of_isLocallyEssSurj`).

Stacks states the equivalent form that the projection of the iso-comma stack of `η` to `G` is a
gerbe over `G`, for the topology induced from `C`. Here this is tested on each object `y` of `G`
over `U`: the *relative fibre* `StrongTrans.relativeFiber η y` is the 2-fibre product
`TauCeti.Stack.twoFiberProduct` of the restriction of `η` to the slice `Over U` with the strong
transformation `ofPresheaf (yoneda.obj (Over.mk (𝟙 U))) ⟶ G.over U` that the 2-Yoneda lemma
attaches to `y`. Its objects over `V ⟶ U` are, up to the unique morphism `V ⟶ Over.mk (𝟙 U)`,
pairs of an object `x` of `F` over `V` and an isomorphism `η x ≅ y|_V`: in the language of fibred
categories, the 2-fibre product of `η` with the morphism `y : U ⟶ G`, which is the fibre over `y` of
that projection. When `F` is a stack with groupoid fibres and `G` is a prestack, `η` is a relative
gerbe exactly when every relative fibre is a gerbe for `J.over U`
(`StrongTrans.isRelativeGerbe_iff_isGerbe_relativeFiber`). The iso-comma stack itself is not
constructed here.

The relative fibre uses the 2-Yoneda lemma, which needs the morphisms of the fibres of `G` to lie in
the universe `v` of the morphisms of `C`; this holds for pseudofunctors with values in
`Cat.{u, u + 1}` on the big site `Over S` of a scheme `S : Scheme.{u}`.

## Main declarations

* `CategoryTheory.Pseudofunctor.StrongTrans.IsRelativeGerbe`: relative gerbes, extending
  `StrongTrans.IsLocallyEssSurj` from `Descent/LocallyEssSurj.lean` with the local lifting statement
  `exists_covering_liftIso`.
* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_of_isGerbe`: every transformation
  between gerbes is locally essentially surjective.
* `CategoryTheory.Pseudofunctor.StrongTrans.exists_covering_iso_of_isLocallyEssSurj`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isGerbe_of_isLocallyEssSurj`: a pseudofunctor
  receiving a locally essentially surjective transformation from a locally connected one is
  locally connected; if it is a stack in groupoids and the source is also locally nonempty, it is
  a gerbe.
* `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_of_fullyFaithful`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_of_isEquivalence`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_id`: locally essentially surjective
  transformations with fully faithful components, in particular transformations whose components
  are equivalences, and identities, are relative gerbes.
* `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_of_iso`: being a relative gerbe is
  invariant under invertible modifications.
* `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_terminal_lift_of_isLocallyEssSurj`: a
  pseudofunctor which locally comes from a presheaf with exactly one section over every object is a
  relative gerbe over the terminal pseudofunctor.
* `CategoryTheory.Pseudofunctor.isRelativeGerbe_terminal_lift_iff`: a stack in groupoids is a
  gerbe exactly when it is a relative gerbe over the terminal pseudofunctor.
* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyFull_of_isRelativeGerbe`: a relative gerbe to
  a pseudofunctor with groupoid fibres is locally full.
* `CategoryTheory.Pseudofunctor.StrongTrans.essSurj_of_isLocallyEssSurj`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_iff_essSurj`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_of_isLocallyEssSurj`: for a
  transformation with fully faithful components from a stack to a prestack, local essential
  surjectivity is essential surjectivity of the components.
* `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_of_isLocallyFullyFaithful`: a locally
  essentially surjective, locally fully faithful transformation from a stack to a prestack is an
  equivalence on fibres; so a locally faithful relative gerbe from a stack to a prestack in
  groupoids is one.
* `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_twoFiberProduct_snd`:
  relative gerbes are stable under arbitrary base change.
* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_bot_iff`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_bot_iff`: the two notions for the
  trivial topology.
* `CategoryTheory.Pseudofunctor.StrongTrans.relativeFiber`: the relative fibre over an object,
  unfolded to a 2-fibre product by `relativeFiber_def`; it is a stack when `F` is a stack and `G`
  a prestack (`isStack_relativeFiber`), and its fibre over `V` is a groupoid when that of `F` over
  `V.left` is (`isGroupoid_relativeFiber_obj`).
* `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_iff_isGerbe_relativeFiber`: for `F` a
  stack with groupoid fibres and `G` a prestack, `η` is a relative gerbe if and only if its
  relative fibres are gerbes.
* `MonoidHom.isLocallyEssSurj_constSingleObjMap`,
  `MonoidHom.isRelativeGerbe_bot_constSingleObjMap_iff`,
  `TauCeti.not_isRelativeGerbe_bot_constSingleObjMap_subtype`: the transformation
  `TauCeti.constSingleObjMap` of constant pseudofunctors with one-object fibres induced by a
  monoid homomorphism `φ` is locally essentially surjective for every topology; for groups and the
  trivial topology on a nonempty category it is a relative gerbe if and only if `φ` is surjective.

## References

* [Stacks Project, Section 06NY](https://stacks.math.columbia.edu/tag/06NY), Lemma 8.11.3 and
  Definition 8.11.4
* [Stacks Project, Lemma 8.11.5](https://stacks.math.columbia.edu/tag/06P3), base change
-/

public section

universe w w' v u v' u'

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- A strong transformation `η : F ⟶ G` is a *relative gerbe* for a Grothendieck topology `J`
(Stacks, Lemma 8.11.3 (2) and Definition 8.11.4 (06NY)) if it is locally essentially surjective
and, for objects `x`, `x'` of `F` over `U`, every isomorphism `η x ≅ η x'` lifts to an isomorphism
`F(f) x ≅ F(f) x'` after pullback along every arrow `f` of some covering sieve of `U`. -/
class IsRelativeGerbe (η : StrongTrans F G) (J : GrothendieckTopology C) : Prop
    extends η.IsLocallyEssSurj J where
  /-- Every isomorphism `b : η x ≅ η x'` lifts after pullback along every arrow `f : V ⟶ U` of
  some covering sieve of `U`: there is an isomorphism `a : F(f) x ≅ F(f) x'` whose image under
  `η` is the pullback `G(f) b`, read through the naturality isomorphisms of `η` at `f`. -/
  exists_covering_liftIso {U : C} {x x' : F.obj (.mk (op U))}
    (b : (η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj x') :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      ∃ a : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj x',
        (η.app (.mk (op V))).toFunctor.map a.hom =
          (η.naturality f.op.toLoc).hom.toNatTrans.app x ≫
            (G.map f.op.toLoc).toFunctor.map b.hom ≫ (η.naturality f.op.toLoc).inv.toNatTrans.app x'

variable {J : GrothendieckTopology C} (η : StrongTrans F G)

/-- Local lifting of isomorphisms expressed using `mapPullHom`. -/
theorem exists_covering_liftIso_mapPullHom [η.IsRelativeGerbe J] {U : C}
    {x x' : F.obj (.mk (op U))}
    (b : (η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj x') :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      ∃ a : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj x',
        η.mapPullHom a.hom = (G.map f.op.toLoc).toFunctor.map b.hom := by
  obtain ⟨R, hR, h⟩ := IsRelativeGerbe.exists_covering_liftIso (η := η) (J := J) b
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨a, ha⟩ := h f hf
  exact ⟨a, (η.mapPullHom_eq_map_iff a.hom ((G.map f.op.toLoc).toFunctor.map b.hom)).2 ha⟩

/-- A relative gerbe to a pseudofunctor with groupoid fibres is locally full: every morphism
`η x ⟶ η x'` is an isomorphism, which lifts locally. -/
instance isLocallyFull_of_isRelativeGerbe [η.IsRelativeGerbe J]
    [∀ U : C, IsGroupoid (G.obj (.mk (op U)))] : η.IsLocallyFull J where
  exists_covering_lift {U M N} z := by
    obtain ⟨R, hR, h⟩ := exists_covering_liftIso_mapPullHom η (J := J) (asIso z)
    exact ⟨R, hR, fun V f hf ↦ (h f hf).imp' Iso.hom fun _ ha ↦ ha⟩

/-- A strong transformation between gerbes is locally essentially surjective: `F` has objects
locally, and their images become isomorphic to the restrictions of any object of `G` locally. -/
instance isLocallyEssSurj_of_isGerbe [F.IsGerbe J] [G.IsGerbe J] : η.IsLocallyEssSurj J :=
  η.isLocallyEssSurj_of_exists_covering_iso (IsGerbe.exists_covering_nonempty (F := F) (J := J))
    fun x y ↦ IsGerbe.exists_covering_iso (J := J) x y

/-- **Local connectedness passes to the target of a locally essentially surjective
transformation**: if any two objects of `F` are locally isomorphic, then so are any two objects of
`G`. -/
theorem exists_covering_iso_of_isLocallyEssSurj [η.IsLocallyEssSurj J]
    (hiso : ∀ {U : C} (x y : F.obj (.mk (op U))), ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y))
    {U : C} (y₁ y₂ : G.obj (.mk (op U))) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((G.map f.op.toLoc).toFunctor.obj y₁ ≅ (G.map f.op.toLoc).toFunctor.obj y₂) := by
  -- Locally `y₁` and `y₂` are images of objects `x₁`, `x₂`, which are locally isomorphic.
  refine ⟨_, ?_, fun _ _ hf ↦ (GerbeLocalCovers.mem_isomCover_iff y₁ y₂ _).1 hf⟩
  refine J.transitive (J.intersection_covering (η.localImageSieve_mem J y₁)
    (η.localImageSieve_mem J y₂)) _ fun V f ⟨hf₁, hf₂⟩ ↦ ?_
  obtain ⟨x₁, ⟨e₁⟩⟩ := (η.mem_localImageSieve_iff y₁ f).1 hf₁
  obtain ⟨x₂, ⟨e₂⟩⟩ := (η.mem_localImageSieve_iff y₂ f).1 hf₂
  rw [GerbeLocalCovers.pullback_isomCover, GerbeLocalCovers.isomCover_congr e₁.symm e₂.symm]
  obtain ⟨S, hS, h⟩ := GerbeMorphismPullback.exists_covering_iso_map η (hiso x₁ x₂)
  exact J.superset_covering
    (fun _ g hg ↦ (GerbeLocalCovers.mem_isomCover_iff _ _ _).2 (h g hg)) hS

/-- **A stack in groupoids receiving a locally essentially surjective transformation from a
locally nonempty and locally connected pseudofunctor is a gerbe.** The source need not be a stack
nor have groupoid fibres; this applies to the unit of a stackification. -/
theorem isGerbe_of_isLocallyEssSurj [G.IsStack J] [∀ U : C, IsGroupoid (G.obj (.mk (op U)))]
    [η.IsLocallyEssSurj J]
    (hne : ∀ U : C, ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → Nonempty (F.obj (.mk (op V))))
    (hiso : ∀ {U : C} (x y : F.obj (.mk (op U))), ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)) :
    G.IsGerbe J where
  isGroupoid _ := inferInstance
  exists_covering_nonempty U := η.exists_covering_nonempty (hne U)
  exists_covering_iso := η.exists_covering_iso_of_isLocallyEssSurj hiso

/-- A locally essentially surjective strong transformation with fully faithful components is a
relative gerbe. -/
theorem isRelativeGerbe_of_fullyFaithful [η.IsLocallyEssSurj J]
    (hη : ∀ U : C, (η.app (.mk (op U))).toFunctor.FullyFaithful) : η.IsRelativeGerbe J where
  exists_covering_liftIso {U} x x' b := ⟨⊤, J.top_mem U, fun V f _ ↦
    ⟨(hη V).preimageIso (η.naturalityObjIso f.op.toLoc x ≪≫
      (G.map f.op.toLoc).toFunctor.mapIso b ≪≫ (η.naturalityObjIso f.op.toLoc x').symm), by simp⟩⟩

/-- A strong transformation whose components are equivalences of categories is a relative gerbe,
for every topology. -/
theorem isRelativeGerbe_of_isEquivalence
    (hη : ∀ U : C, (η.app (.mk (op U))).toFunctor.IsEquivalence) : η.IsRelativeGerbe J :=
  have : η.IsLocallyEssSurj J :=
    isLocallyEssSurj_of_essSurj η fun U ↦ have := hη U; inferInstance
  isRelativeGerbe_of_fullyFaithful η fun U ↦ have := hη U; .ofFullyFaithful _

/-- Being a relative gerbe is invariant under invertible modifications. -/
theorem isRelativeGerbe_of_iso {α α' : F ⟶ G} (e : α ≅ α') [α.IsRelativeGerbe J] :
    α'.IsRelativeGerbe J := by
  -- The component `α x ≅ α' x` of `e` at an object `x` of `F`.
  let i {U : C} (x : F.obj (.mk (op U))) :
      (α.app (.mk (op U))).toFunctor.obj x ≅ (α'.app (.mk (op U))).toFunctor.obj x :=
    (Cat.Hom.toNatIso (isoApp e (.mk (op U)))).app x
  exact
  { exists_covering_lift {U} y := by
      obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := α) (J := J) y
      exact ⟨R, hR, fun V f hf ↦ (h f hf).imp fun x ⟨a⟩ ↦ ⟨(i x).symm ≪≫ a⟩⟩
    exists_covering_liftIso {U} x x' b := by
      obtain ⟨R, hR, h⟩ := exists_covering_liftIso_mapPullHom α (J := J)
        (i x ≪≫ b ≪≫ (i x').symm)
      refine ⟨R, hR, fun V f hf ↦ ?_⟩
      obtain ⟨a, ha⟩ := h f hf
      refine ⟨a, (α'.mapPullHom_eq_map_iff a.hom _).1 ?_⟩
      have hm := map_app_comp_mapPullHom e.hom a.hom
      rw [ha, ← CategoryTheory.Functor.map_comp] at hm
      have hi {x : F.obj (.mk (op U))} : (e.hom.as.app _).toNatTrans.app x = (i x).hom := by
        simp [i]
      simp only [hi] at hm
      refine (cancel_epi ((G.map f.op.toLoc).toFunctor.mapIso (i x)).hom).1 ?_
      simp [hm] }

/-- The identity transformation of any pseudofunctor is a relative gerbe. -/
instance isRelativeGerbe_id (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    (StrongTrans.id F).IsRelativeGerbe J :=
  isRelativeGerbe_of_isEquivalence _ fun _ ↦ Functor.isEquivalence_refl

/-- If a presheaf `P` with exactly one section over every object maps to `F` by a locally
essentially surjective strong transformation, then `F` is a relative gerbe over the terminal
pseudofunctor: locally, any two objects of `F` come from the unique section of `P`. -/
theorem isRelativeGerbe_terminal_lift_of_isLocallyEssSurj {P : Cᵒᵖ ⥤ Type w}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}} (η : ofPresheaf.{w'} P ⟶ F)
    [η.IsLocallyEssSurj J] [∀ U, Nonempty (P.obj U)] [∀ U, Subsingleton (P.obj U)] :
    (TauCeti.Stack.terminal.lift F).IsRelativeGerbe J where
  exists_covering_lift {U} _ := ⟨⊤, J.top_mem U, fun V _ _ ↦
    ⟨(η.app _).toFunctor.obj ((ofPresheaf.objEquiv (op V)).symm (Classical.arbitrary _)),
      ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
  exists_covering_liftIso {U} x x' _ := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := η) (J := J) x
    obtain ⟨S, hS, h'⟩ := IsLocallyEssSurj.exists_covering_lift (η := η) (J := J) x'
    refine ⟨R ⊓ S, J.intersection_covering hR hS, fun V f hf ↦ ?_⟩
    obtain ⟨y, ⟨e⟩⟩ := h f hf.1
    obtain ⟨y', ⟨e'⟩⟩ := h' f hf.2
    -- The local lifts agree because `P` has only one section over `V`.
    have hy : y = y' := (ofPresheaf.objEquiv (op V)).injective (Subsingleton.elim _ _)
    exact ⟨e.symm ≪≫ eqToIso (congrArg (η.app (.mk (op V))).toFunctor.obj hy) ≪≫ e',
      Subsingleton.elim _ _⟩

/-- **Gerbes are the relative gerbes over the terminal pseudofunctor.** A stack in groupoids `F` is
a gerbe exactly when the strong transformation from `F` to the terminal pseudofunctor is a relative
gerbe. -/
theorem _root_.CategoryTheory.Pseudofunctor.isRelativeGerbe_terminal_lift_iff
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (J : GrothendieckTopology C) [F.IsStack J]
    [∀ U : C, IsGroupoid (F.obj (.mk (op U)))] :
    (TauCeti.Stack.terminal.lift F).IsRelativeGerbe J ↔ F.IsGerbe J := by
  refine ⟨fun h ↦
    { isGroupoid := inferInstance
      exists_covering_nonempty U := ?_
      exists_covering_iso x y := ?_ }, fun h ↦
    { exists_covering_lift {U} y := ?_
      exists_covering_liftIso {U x x'} b := ?_ }⟩
  · obtain ⟨R, hR, hR'⟩ := IsLocallyEssSurj.exists_covering_lift
      (η := TauCeti.Stack.terminal.lift F) (J := J) (U := U) default
    exact ⟨R, hR, fun V f hf ↦ ⟨(hR' f hf).choose⟩⟩
  · obtain ⟨R, hR, hR'⟩ := IsRelativeGerbe.exists_covering_liftIso
      (η := TauCeti.Stack.terminal.lift F) (J := J) (x := x) (x' := y)
      (eqToIso (Subsingleton.elim _ _))
    exact ⟨R, hR, fun V f hf ↦ ⟨(hR' f hf).choose⟩⟩
  · obtain ⟨R, hR, hR'⟩ := IsGerbe.exists_covering_nonempty (F := F) (J := J) U
    exact ⟨R, hR, fun V f hf ↦ ⟨(hR' f hf).some, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
  · obtain ⟨R, hR, hR'⟩ := IsGerbe.exists_covering_iso (F := F) (J := J) x x'
    exact ⟨R, hR, fun V f hf ↦ ⟨(hR' f hf).some, Subsingleton.elim _ _⟩⟩

section BaseChange

variable {F₁ G₁ H₁ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max u' v'}}
  (α : StrongTrans F₁ H₁) (β : StrongTrans G₁ H₁)

open TauCeti.Stack

/-- The second projection of the 2-fibre product of a relative gerbe with an arbitrary strong
transformation is a relative gerbe. -/
theorem isRelativeGerbe_twoFiberProduct_snd [α.IsRelativeGerbe J] :
    (twoFiberProduct.snd α β).IsRelativeGerbe J where
  exists_covering_lift {U} y := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := α) (J := J)
      ((β.app (.mk (op U))).toFunctor.obj y)
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨x, ⟨e⟩⟩ := h f hf
    exact ⟨⟨x, _, e ≪≫ (β.naturalityObjIso f.op.toLoc y).symm⟩, ⟨Iso.refl _⟩⟩
  exists_covering_liftIso {U} P Q b := by
    -- Objects in this fibre are pairs with an isomorphism over the common target.
    change twoFiberProduct.Fiber α β (op U) at P Q
    -- The second projection sends each pair to its second object.
    change P.snd ≅ Q.snd at b
    let e := P.iso ≪≫ (β.app (.mk (op U))).toFunctor.mapIso b ≪≫ Q.iso.symm
    obtain ⟨R, hR, h⟩ := IsRelativeGerbe.exists_covering_liftIso (η := α) (J := J) e
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨a, ha⟩ := h f hf
    let b' := (G₁.map f.op.toLoc).toFunctor.mapIso b
    refine ⟨Limits.CategoricalPullback.mkIso a b' ?_, ?_⟩
    · -- A pullback isomorphism consists of lifts whose images respect the two gluing isos.
      change (α.app (.mk (op V))).toFunctor.map a.hom ≫
          (twoFiberProduct.mapIso α β f.op Q).hom =
        (twoFiberProduct.mapIso α β f.op P).hom ≫ (β.app (.mk (op V))).toFunctor.map b'.hom
      have hb := (β.naturality f.op.toLoc).inv.toNatTrans.naturality b.hom
      -- The inverse naturality component identifies the two orders of pullback and β.
      change (H₁.map f.op.toLoc).toFunctor.map ((β.app (.mk (op U))).toFunctor.map b.hom) ≫
          (β.naturality f.op.toLoc).inv.toNatTrans.app Q.snd =
        (β.naturality f.op.toLoc).inv.toNatTrans.app P.snd ≫
          (β.app (.mk (op V))).toFunctor.map b'.hom at hb
      have he : e.hom =
          P.iso.hom ≫ (β.app (.mk (op U))).toFunctor.map b.hom ≫ Q.iso.inv := rfl
      rw [ha, he, twoFiberProduct.mapIso_hom α β f.op P, twoFiberProduct.mapIso_hom α β f.op Q]
      simp only [Functor.map_comp, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
      rw [Iso.inv_hom_id_map_assoc, hb]
    · -- The projection naturality components are identities.
      change b'.hom = 𝟙 _ ≫ b'.hom ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]

end BaseChange

/-- For the trivial topology, in which only maximal sieves cover, a strong transformation is
locally essentially surjective if and only if its components are essentially surjective. -/
theorem isLocallyEssSurj_bot_iff :
    η.IsLocallyEssSurj ⊥ ↔ ∀ U : C, (η.app (.mk (op U))).toFunctor.EssSurj := by
  refine ⟨fun _ U ↦ ⟨fun y ↦ ?_⟩, isLocallyEssSurj_of_essSurj η⟩
  obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := η) (J := ⊥) y
  rw [GrothendieckTopology.bot_covering] at hR
  subst hR
  obtain ⟨x, ⟨e⟩⟩ := h (𝟙 U) trivial
  exact ⟨x, ⟨e ≪≫ (Cat.Hom.toNatIso (G.mapId' (𝟙 U).op.toLoc)).app y⟩⟩

/-- For the trivial topology, in which only maximal sieves cover, a strong transformation is a
relative gerbe if and only if its components are essentially surjective and every isomorphism
`η x ≅ η x'` is the image of an isomorphism `x ≅ x'`. -/
theorem isRelativeGerbe_bot_iff :
    η.IsRelativeGerbe ⊥ ↔ (∀ U : C, (η.app (.mk (op U))).toFunctor.EssSurj) ∧
      ∀ (U : C) (x x' : F.obj (.mk (op U)))
        (b : (η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj x'),
        ∃ a : x ≅ x', (η.app (.mk (op U))).toFunctor.map a.hom = b.hom := by
  refine ⟨fun _ ↦ ⟨(isLocallyEssSurj_bot_iff η).1 inferInstance, fun U x x' b ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · obtain ⟨R, hR, h⟩ := IsRelativeGerbe.exists_covering_liftIso (J := ⊥) b
    rw [GrothendieckTopology.bot_covering] at hR
    subst hR
    obtain ⟨a, ha⟩ := h (𝟙 U) trivial
    let m := Cat.Hom.toNatIso (F.mapId' (𝟙 U).op.toLoc)
    refine ⟨(m.app x).symm ≪≫ a ≪≫ m.app x', ?_⟩
    refine (map_mapId'_inv_comp_comp_mapId'_hom η (𝟙 U).op.toLoc rfl a.hom).trans ?_
    rw [ha]
    simp
  · exact { toIsLocallyEssSurj := (isLocallyEssSurj_bot_iff η).2 h₁
            exists_covering_liftIso {U} x x' b := ⟨⊤, (⊥ : GrothendieckTopology C).top_mem U,
              fun V f _ ↦ h₂ V _ _ ((Cat.Hom.toNatIso (η.naturality f.op.toLoc)).app x ≪≫
                (G.map f.op.toLoc).toFunctor.mapIso b ≪≫
                  ((Cat.Hom.toNatIso (η.naturality f.op.toLoc)).app x').symm)⟩ }

/-! ### Fully faithful transformations of stacks -/

section FullyFaithful

variable [F.IsStack J] [G.IsPrestack J]
  (hη : ∀ U : C, (η.app (.mk (op U))).toFunctor.FullyFaithful)
include hη

/-- **Local essential surjectivity descends.** If `F` is a stack, `G` a prestack and the
components of `η : F ⟶ G` are fully faithful, then a locally essentially surjective `η` has
essentially surjective components: an object of `G` over `U` whose pullbacks along a covering
sieve are images under `η` is an image under `η` up to isomorphism. -/
theorem essSurj_of_isLocallyEssSurj [η.IsLocallyEssSurj J] (U : C) :
    (η.app (.mk (op U))).toFunctor.EssSurj where
  mem_essImage z := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := η) (J := J) z
    have := (F.isStackFor' R hR).essSurj
    exact η.mem_essImage_of_toDescentData _ hη (G.isPrestackFor' R hR).fullyFaithful z
      fun i ↦ h _ i.property

/-- If `F` is a stack, `G` a prestack and the components of `η : F ⟶ G` are fully faithful, then
`η` is locally essentially surjective if and only if its components are essentially surjective. -/
theorem isLocallyEssSurj_iff_essSurj :
    η.IsLocallyEssSurj J ↔ ∀ U : C, (η.app (.mk (op U))).toFunctor.EssSurj :=
  ⟨fun _ ↦ essSurj_of_isLocallyEssSurj (J := J) η hη, isLocallyEssSurj_of_essSurj η⟩

/-- If `F` is a stack, `G` a prestack and the components of `η : F ⟶ G` are fully faithful, then
the components of a locally essentially surjective `η` are equivalences of categories. -/
theorem isEquivalence_of_isLocallyEssSurj [η.IsLocallyEssSurj J] (U : C) :
    (η.app (.mk (op U))).toFunctor.IsEquivalence :=
  have := (hη U).full
  have := (hη U).faithful
  have := essSurj_of_isLocallyEssSurj (J := J) η hη U
  { }

end FullyFaithful

/-- **A locally fully faithful, locally essentially surjective transformation is an equivalence.**
A locally essentially surjective, locally full and locally faithful strong transformation from a
stack to a prestack is an equivalence on fibres. In particular, a locally faithful relative gerbe
from a stack to a prestack in groupoids is an equivalence on fibres
(through `StrongTrans.isLocallyFull_of_isRelativeGerbe`). -/
theorem isEquivalence_of_isLocallyFullyFaithful [F.IsStack J] [G.IsPrestack J]
    [η.IsLocallyEssSurj J] [η.IsLocallyFull J] [η.IsLocallyFaithful J] (U : C) :
    (η.app (.mk (op U))).toFunctor.IsEquivalence :=
  isEquivalence_of_isLocallyEssSurj (J := J) η (fun V ↦
    have := faithful_of_isLocallyFaithful η J V
    have := full_of_isLocallyFull η J V
    .ofFullyFaithful _) U

/-! ### The relative fibre -/

section RelativeFiber

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max w' v}}
  (η : StrongTrans F G)

attribute [local instance] uliftCategory

/-- The *relative fibre* of `η : F ⟶ G` over an object `y` of `G` over `U`: the 2-fibre product,
on the slice `Over U`, of the restriction of `η` with the strong transformation
`ofPresheaf (yoneda.obj (Over.mk (𝟙 U))) ⟶ G.over U` attached to `y` by the 2-Yoneda lemma. Its
objects over `V : Over U` are triples of an object `x` of `F` over `V.left`, the unique morphism
`g : V ⟶ Over.mk (𝟙 U)` and an isomorphism `η x ≅ G(g) y`: in the language of fibred categories,
the 2-fibre product of `η` with the morphism `y : U ⟶ G`. -/
def relativeFiber {U : C} (y : G.obj (.mk (op U))) :
    LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{v, max w' v} :=
  TauCeti.Stack.twoFiberProduct.{w'} ((Over.forget U).op.toPseudofunctor.whiskerLeft η)
    ((G.over U).yonedaPullbackObj (Over.mk (𝟙 U)) y)

/-- The relative fibre of `η` over `y` is the 2-fibre product of the restriction of `η` to the
slice `Over U` with the strong transformation attached to `y` by the 2-Yoneda lemma; this
equation gives access to the API of `TauCeti.Stack.twoFiberProduct`. -/
lemma relativeFiber_def {U : C} (y : G.obj (.mk (op U))) :
    η.relativeFiber y =
      TauCeti.Stack.twoFiberProduct.{w'} ((Over.forget U).op.toPseudofunctor.whiskerLeft η)
        ((G.over U).yonedaPullbackObj (Over.mk (𝟙 U)) y) :=
  (rfl)

variable {η} {J : GrothendieckTopology C}

/-- The fibre over `V : Over U` of a relative fibre of a transformation out of `F` is a groupoid
when the fibre of `F` over `V.left` is. -/
instance isGroupoid_relativeFiber_obj {U : C} (y : G.obj (.mk (op U)))
    (V : LocallyDiscrete (Over U)ᵒᵖ) [IsGroupoid (F.obj (.mk (op V.as.unop.left)))] :
    IsGroupoid ((η.relativeFiber y).obj V) :=
  have : IsGroupoid ((F.over U).obj V) :=
    inferInstanceAs (IsGroupoid (F.obj (.mk (op V.as.unop.left))))
  TauCeti.Stack.twoFiberProduct.isGroupoid_obj _ _ V

/-- The relative fibres of a transformation from a stack to a prestack are stacks for the
restricted topology. -/
instance isStack_relativeFiber [F.IsStack J] [G.IsPrestack J] {U : C} (y : G.obj (.mk (op U))) :
    (η.relativeFiber y).IsStack (J.over U) := by
  -- The representable presheaf of the terminal object `Over.mk (𝟙 U)` is a sheaf, as all of its
  -- values are singletons.
  have : (ofPresheaf.{w'} (yoneda.obj (Over.mk (𝟙 U)))).IsStack (J.over U) :=
    (isStack_ofPresheaf_iff _ _).2 fun _ _ _ _ _ ↦ ⟨Over.mkIdTerminal.from _,
      fun _ _ _ ↦ Over.mkIdTerminal.hom_ext _ _, fun _ _ ↦ Over.mkIdTerminal.hom_ext _ _⟩
  exact TauCeti.Stack.twoFiberProduct.isStack _ _

/-- A strong transformation whose relative fibres are gerbes is locally essentially surjective:
the lifts of an object `y` are the local objects of its relative fibre. -/
theorem isLocallyEssSurj_of_isGerbe_relativeFiber
    (h : ∀ (U : C) (y : G.obj (.mk (op U))), (η.relativeFiber y).IsGerbe (J.over U)) :
    η.IsLocallyEssSurj J where
  exists_covering_lift {U} y := by
    have := h U y
    obtain ⟨R, hR, hR'⟩ := IsGerbe.exists_covering_nonempty (F := η.relativeFiber y)
      (J := J.over U) (Over.mk (𝟙 U))
    refine ⟨Sieve.overEquiv _ R, (J.mem_over_iff R).1 hR, fun V f hf ↦ ?_⟩
    obtain ⟨⟨x, g, e⟩⟩ := hR' _ ((Sieve.overEquiv_iff R f).1 hf)
    have hg : g.down.as.left = f := by simpa using Over.w g.down.as
    exact ⟨x, ⟨e ≪≫ eqToIso (congrArg (fun k : V ⟶ U ↦ (G.map k.op.toLoc).toFunctor.obj y) hg)⟩⟩

/-- If the relative fibre of `η` over `η x'` is a gerbe, an isomorphism `b : η x ≅ η x'` lifts
locally, along the local isomorphisms between the objects `(x, b)` and `(x', 𝟙)` of that fibre. -/
private lemma exists_covering_liftIso_of_isGerbe_relativeFiber {U : C}
    {x x' : F.obj (.mk (op U))}
    [(η.relativeFiber ((η.app (.mk (op U))).toFunctor.obj x')).IsGerbe (J.over U)]
    (b : (η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj x') :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      ∃ a : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj x',
        (η.app (.mk (op V))).toFunctor.map a.hom =
          (η.naturality f.op.toLoc).hom.toNatTrans.app x ≫
            (G.map f.op.toLoc).toFunctor.map b.hom ≫
              (η.naturality f.op.toLoc).inv.toNatTrans.app x' := by
  let α' := (Over.forget U).op.toPseudofunctor.whiskerLeft η
  let β' := (G.over U).yonedaPullbackObj (Over.mk (𝟙 U)) ((η.app (.mk (op U))).toFunctor.obj x')
  let ε : (η.app (.mk (op U))).toFunctor.obj x' ≅
      (G.map (𝟙 U).op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj x') :=
    ((Cat.Hom.toNatIso (G.mapId' (𝟙 U).op.toLoc)).app _).symm
  let s₀ : (ofPresheaf.{w'} (yoneda.obj (Over.mk (𝟙 U)))).obj (.mk (op (Over.mk (𝟙 U)))) :=
    ⟨⟨𝟙 _⟩⟩
  let P : (η.relativeFiber ((η.app (.mk (op U))).toFunctor.obj x')).obj
    (.mk (op (Over.mk (𝟙 U)))) := ⟨x, s₀, b ≪≫ ε⟩
  let Q : (η.relativeFiber ((η.app (.mk (op U))).toFunctor.obj x')).obj
    (.mk (op (Over.mk (𝟙 U)))) := ⟨x', s₀, ε⟩
  obtain ⟨R, hR, hR'⟩ := IsGerbe.exists_covering_iso (J := J.over U) P Q
  refine ⟨Sieve.overEquiv _ R, (J.mem_over_iff R).1 hR, fun V f hf ↦ ?_⟩
  let g : Over.mk (f ≫ (Over.mk (𝟙 U)).hom) ⟶ Over.mk (𝟙 U) := Over.homMk f
  obtain ⟨φ⟩ := hR' g ((Sieve.overEquiv_iff R f).1 hf)
  refine ⟨(Limits.CategoricalPullback.π₁ _ _).mapIso φ, ?_⟩
  -- The second component of `φ` is an endomorphism in a discrete category.
  have hsnd : (β'.app _).toFunctor.map φ.hom.snd = 𝟙 _ := by
    rw [Subsingleton.elim φ.hom.snd (𝟙 _)]
    exact Functor.map_id _ _
  have key : (η.app (.mk (op V))).toFunctor.map φ.hom.fst =
      (TauCeti.Stack.twoFiberProduct.mapIso α' β' g.op P).hom ≫
        (TauCeti.Stack.twoFiberProduct.mapIso α' β' g.op Q).inv :=
    (Iso.eq_comp_inv _).2 (φ.hom.w.trans ((congrArg (_ ≫ ·) hsnd).trans (Category.comp_id _)))
  refine key.trans ((TauCeti.Stack.twoFiberProduct.mapIso_hom_comp_mapIso_inv α' β' g.op
    (s := s₀) (b ≪≫ ε) ε).trans ?_)
  have hb : (b ≪≫ ε).hom ≫ ε.inv = b.hom := by
    rw [Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- The naturality isomorphisms of the restriction `α'` of `η` and the pullbacks of `G.over U`
  -- are those of `η` and `G`, by definition.
  exact congrArg (fun t ↦ (η.naturality f.op.toLoc).hom.toNatTrans.app x ≫
    (G.map f.op.toLoc).toFunctor.map t ≫ (η.naturality f.op.toLoc).inv.toNatTrans.app x') hb

/-- A strong transformation whose relative fibres are gerbes is a relative gerbe. -/
theorem isRelativeGerbe_of_isGerbe_relativeFiber
    (h : ∀ (U : C) (y : G.obj (.mk (op U))), (η.relativeFiber y).IsGerbe (J.over U)) :
    η.IsRelativeGerbe J where
  toIsLocallyEssSurj := isLocallyEssSurj_of_isGerbe_relativeFiber h
  exists_covering_liftIso {U} _ x' b :=
    have := h U ((η.app (.mk (op U))).toFunctor.obj x')
    exists_covering_liftIso_of_isGerbe_relativeFiber b

/-- The relative fibres of a relative gerbe from a stack with groupoid fibres to a prestack are
gerbes for the restricted topology. -/
instance isGerbe_relativeFiber [η.IsRelativeGerbe J] [F.IsStack J] [G.IsPrestack J]
    [∀ U : C, IsGroupoid (F.obj (.mk (op U)))] {U : C} (y : G.obj (.mk (op U))) :
    (η.relativeFiber y).IsGerbe (J.over U) where
  isGroupoid _ := inferInstance
  exists_covering_nonempty V := by
    obtain ⟨R, hR, hR'⟩ := IsLocallyEssSurj.exists_covering_lift (η := η) (J := J)
      ((G.map V.hom.op.toLoc).toFunctor.obj y)
    refine ⟨(Sieve.overEquiv V).symm R, J.overEquiv_symm_mem_over V R hR, fun W g hg ↦ ?_⟩
    obtain ⟨x, ⟨e⟩⟩ := hR' g.left ((Sieve.overEquiv_symm_iff R g).1 hg)
    exact ⟨⟨x, ⟨⟨Over.homMk W.hom⟩⟩, e ≪≫ ((Cat.Hom.toNatIso (G.mapComp' V.hom.op.toLoc
      g.left.op.toLoc W.hom.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Over.w g]))).app
        y).symm⟩⟩
  exists_covering_iso {V} P Q := by
    obtain ⟨x, g, e⟩ := P
    obtain ⟨x', g', e'⟩ := Q
    obtain rfl : g = g' := ULift.ext (Discrete.ext (Over.mkIdTerminal.hom_ext _ _))
    obtain ⟨R, hR, hR'⟩ := IsRelativeGerbe.exists_covering_liftIso (J := J) (U := V.left)
      (e ≪≫ e'.symm)
    refine ⟨(Sieve.overEquiv V).symm R, J.overEquiv_symm_mem_over V R hR, fun W h hh ↦ ?_⟩
    obtain ⟨a, ha⟩ := hR' h.left ((Sieve.overEquiv_symm_iff R h).1 hh)
    exact ⟨TauCeti.Stack.twoFiberProduct.mapObjIsoMk _ _ h.op e e' a ha⟩

/-- A strong transformation `η : F ⟶ G` from a stack with groupoid fibres to a prestack is a
relative gerbe if and only if its relative fibre over every object of `G` is a gerbe (Stacks,
Lemma 8.11.3 (06NY), with the gerbe condition on the iso-comma stack tested over each object). -/
theorem isRelativeGerbe_iff_isGerbe_relativeFiber [F.IsStack J] [G.IsPrestack J]
    [∀ U : C, IsGroupoid (F.obj (.mk (op U)))] :
    η.IsRelativeGerbe J ↔
      ∀ (U : C) (y : G.obj (.mk (op U))), (η.relativeFiber y).IsGerbe (J.over U) :=
  ⟨fun _ _ _ ↦ inferInstance, isRelativeGerbe_of_isGerbe_relativeFiber⟩

end RelativeFiber

end CategoryTheory.Pseudofunctor.StrongTrans

/-! ### Local essential surjectivity does not suffice -/

namespace MonoidHom

open CategoryTheory Pseudofunctor TauCeti

section Monoid

variable {C : Type u} [Category.{v} C] {M N : Type w} [Monoid M] [Monoid N]

/-- The transformation of constant pseudofunctors with one-object fibres induced by any monoid
homomorphism is locally essentially surjective, for every topology: the fibres have one object. -/
theorem isLocallyEssSurj_constSingleObjMap (φ : M →* N) (J : GrothendieckTopology C) :
    StrongTrans.IsLocallyEssSurj (constSingleObjMap C φ) J :=
  StrongTrans.isLocallyEssSurj_of_essSurj _ fun _ ↦ ⟨fun _ ↦ ⟨SingleObj.star M, ⟨Iso.refl _⟩⟩⟩

end Monoid

variable {C : Type u} [Category.{v} C] {M N : Type w} [Group M] [Group N]

/-- On a nonempty category with the trivial topology, the transformation of constant
pseudofunctors with one-object fibres induced by a group homomorphism `φ` is a relative gerbe if
and only if `φ` is surjective. -/
theorem isRelativeGerbe_bot_constSingleObjMap_iff [Nonempty C] (φ : M →* N) :
    StrongTrans.IsRelativeGerbe (constSingleObjMap C φ) ⊥ ↔ Function.Surjective φ := by
  rw [StrongTrans.isRelativeGerbe_bot_iff]
  refine ⟨fun ⟨_, h⟩ n ↦ ?_, fun h ↦ ⟨fun _ ↦ ⟨fun _ ↦ ⟨SingleObj.star M, ⟨Iso.refl _⟩⟩⟩,
    fun U x x' b ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := h (Classical.arbitrary C) (SingleObj.star M) (SingleObj.star M)
      ((Groupoid.isoEquivHom (SingleObj.star N) (SingleObj.star N)).symm n)
    exact ⟨a.hom, (constSingleObjMap_app_map φ _ a.hom).symm.trans ha⟩
  · obtain ⟨m, hm⟩ := h b.hom
    exact ⟨(Groupoid.isoEquivHom (SingleObj.star M) (SingleObj.star M)).symm m,
      (constSingleObjMap_app_map φ _ m).trans hm⟩

end MonoidHom

namespace TauCeti

open CategoryTheory Pseudofunctor

variable {C : Type u} [Category.{v} C]

/-- On a nonempty category with the trivial topology, for instance the category with one object
and only the maximal cover, the transformation of constant pseudofunctors with one-object fibres
induced by the inclusion of a proper subgroup `H` of `G` is no relative gerbe, although it is
locally essentially surjective (`MonoidHom.isLocallyEssSurj_constSingleObjMap`). -/
theorem not_isRelativeGerbe_bot_constSingleObjMap_subtype [Nonempty C] {G : Type w} [Group G]
    {H : Subgroup G} (hH : H ≠ ⊤) :
    ¬ StrongTrans.IsRelativeGerbe (constSingleObjMap C H.subtype) ⊥ := by
  rw [MonoidHom.isRelativeGerbe_bot_constSingleObjMap_iff]
  exact fun h ↦ hH (eq_top_iff.2 fun g _ ↦ by obtain ⟨⟨g', hg'⟩, rfl⟩ := h g; exact hg')

end TauCeti
