/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LocallyBijective

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Sites.Limits

/-!
# Products of locally injective and locally surjective morphisms

For presheaves of types on a site, the cartesian product `f ⊗ₘ g` of two locally injective
(resp. locally surjective) morphisms is locally injective (resp. locally surjective): two
sections of a product presheaf agree on the intersection of the sieves on which their two
components agree, and a section of a product lifts on the intersection of the sieves on which
its two components lift.

Through Mathlib's `CategoryTheory.GrothendieckTopology.W_iff_isLocallyBijective`, such products
are inverted by sheafification; this is how the action of a sheaf of groups on a presheaf is
extended to its sheafification.

The file also records that sections of a sheaf of sets are determined by their restrictions
along the sieve on which a given section lifts through a locally surjective morphism
(`CategoryTheory.Presheaf.ext_of_isLocallySurjective`), and that at an object whose only
covering sieve is the maximal one, such as the terminal object of a local site, a locally
injective (resp. locally surjective) morphism is injective (resp. surjective) on sections.
A locally injective morphism out of a constant presheaf is injective on sections over every
object that the empty sieve does not cover
(`CategoryTheory.Presheaf.injective_app_of_isLocallyInjective_const`).
Lifting the universe of presheaves of types does not change whether a morphism is locally injective
or locally surjective (`CategoryTheory.Presheaf.isLocallyInjective_whiskerRight_uliftFunctor_iff`,
`CategoryTheory.Presheaf.isLocallySurjective_whiskerRight_uliftFunctor_iff`).
For coefficients in any universe at least as large as the site, sheafification inverts precisely
the locally bijective morphisms
(`CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max`); in every universe, it
inverts the locally bijective morphisms
(`CategoryTheory.GrothendieckTopology.W_of_isLocallyBijective_type`). Consequently a locally
bijective morphism from a presheaf `P` to a sheaf `F` exhibits `F` as the sheafification of `P`:
the induced morphism of sheaves is an isomorphism (`CategoryTheory.isIso_homMk_sheafifyLift`). This
is how a constant sheaf, defined as the sheafification of a constant presheaf, is identified with a
concrete sheaf of locally constant functions.

When `A` has terminal objects and pullbacks preserved by `forget A`, the same characterization of
`J.W` implies that any weak sheafification functor `presheafToSheaf J A` preserves finite limits,
so `HasWeakSheafify J A` and `J.WEqualsLocallyBijective A` already yield `HasSheafify J A`
(`CategoryTheory.hasSheafify_of_hasWeakSheafify`).
-/

public section

open CategoryTheory MonoidalCategory Opposite

universe w w' v u

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {F₁ F₂ G₁ G₂ : Cᵒᵖ ⥤ Type w} (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂)

/-- The product of two locally injective morphisms of presheaves of types is locally
injective. -/
instance isLocallyInjective_tensorHom [IsLocallyInjective J f] [IsLocallyInjective J g] :
    IsLocallyInjective J (f ⊗ₘ g) where
  equalizerSieve_mem {X} x y h := by
    have h₁ : f.app X x.1 = f.app X y.1 := congrArg _root_.Prod.fst h
    have h₂ : g.app X x.2 = g.app X y.2 := congrArg _root_.Prod.snd h
    refine J.superset_covering ?_ (J.intersection_covering
      (equalizerSieve_mem J f x.1 y.1 h₁) (equalizerSieve_mem J g x.2 y.2 h₂))
    rintro V a ⟨h₁, h₂⟩
    exact Prod.ext h₁ h₂

/-- The product of two locally surjective morphisms of presheaves of types is locally
surjective. -/
instance isLocallySurjective_tensorHom [IsLocallySurjective J f] [IsLocallySurjective J g] :
    IsLocallySurjective J (f ⊗ₘ g) where
  imageSieve_mem y := by
    refine J.superset_covering ?_ (J.intersection_covering
      (imageSieve_mem J f (U := Opposite.op _) y.1) (imageSieve_mem J g (U := Opposite.op _) y.2))
    rintro V a ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

/-- Two sections `a`, `b` of a sheaf of sets over `U` agree as soon as they agree after
restriction along every `f : V ⟶ U` along which a given section `q` of `Q` over `U` lifts
through a locally surjective morphism `η : F ⟶ Q`. -/
lemma ext_of_isLocallySurjective {F Q : Cᵒᵖ ⥤ Type w} (η : F ⟶ Q)
    [IsLocallySurjective J η] {Z : Sheaf J (Type w)} {U : Cᵒᵖ} (q : Q.obj U)
    {a b : Z.obj.obj U}
    (h : ∀ ⦃V : C⦄ (f : V ⟶ U.unop) (x : F.obj (op V)), η.app _ x = Q.map f.op q →
      Z.obj.map f.op a = Z.obj.map f.op b) :
    a = b :=
  (((isSheaf_iff_isSheaf_of_type J _).1 Z.property).isSeparated _
    (imageSieve_mem J η q)).ext fun _ f ⟨x, hx⟩ ↦ h f x hx

/-- At an object whose only covering sieve is the maximal sieve, a locally surjective morphism
of presheaves of types is surjective on sections. -/
lemma surjective_app_of_isLocallySurjective {F G : Cᵒᵖ ⥤ Type w} (η : F ⟶ G)
    [IsLocallySurjective J η] {X : C} (hX : ∀ S ∈ J X, S = ⊤) :
    Function.Surjective (η.app (op X)) := by
  intro s
  have hs : imageSieve η s (𝟙 X) := by
    rw [hX _ (imageSieve_mem J η s)]
    trivial
  obtain ⟨t, ht⟩ := hs
  exact ⟨t, by simpa using ht⟩

/-- At an object whose only covering sieve is the maximal sieve, a locally injective morphism
of presheaves of types is injective on sections. -/
lemma injective_app_of_isLocallyInjective {F G : Cᵒᵖ ⥤ Type w} (η : F ⟶ G)
    [IsLocallyInjective J η] {X : C} (hX : ∀ S ∈ J X, S = ⊤) :
    Function.Injective (η.app (op X)) := fun x y hxy ↦
  (equalizerSieve_eq_top_iff (F := F) x y).mp (hX _ (equalizerSieve_mem J η x y hxy))

/-- At an object `X` that is not covered by the empty sieve, a locally injective morphism out of
a constant presheaf is injective on sections: two distinct sections of a constant presheaf agree
after restriction along no morphism, so their equalizer sieve is empty. -/
lemma injective_app_of_isLocallyInjective_const {A : Type*} [Category* A] {FA : A → A → Type*}
    {CA : A → Type*} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA] {N : A}
    {G : Cᵒᵖ ⥤ A} (η : (Functor.const Cᵒᵖ).obj N ⟶ G) [IsLocallyInjective J η] {X : C}
    (hX : ⊥ ∉ J X) : Function.Injective (η.app (op X)) := fun x y hxy ↦ by
  by_contra hne
  refine hX (J.superset_covering (fun W k hk ↦ hne ?_) (equalizerSieve_mem J η x y hxy))
  -- The constant presheaf on `N` maps `k.op` to the identity of `N`.
  simpa using hk

/-- Lifting the universe of a presheaf of types does not change whether a morphism is locally
injective. -/
@[simp]
theorem isLocallyInjective_whiskerRight_uliftFunctor_iff {P Q : Cᵒᵖ ⥤ Type w} (f : P ⟶ Q) :
    IsLocallyInjective J (Functor.whiskerRight f uliftFunctor.{w'}) ↔ IsLocallyInjective J f := by
  refine ⟨fun _ ↦ ⟨fun {X} x y h ↦ ?_⟩, fun _ ↦ ⟨fun {X} x y h ↦ ?_⟩⟩
  · refine J.superset_covering ?_ (equalizerSieve_mem J
      (Functor.whiskerRight f uliftFunctor.{w'}) ⟨x⟩ ⟨y⟩ (congrArg ULift.up h))
    exact fun _ _ hg ↦ congrArg ULift.down hg
  · have h' : f.app X (ULift.down x) = f.app X (ULift.down y) := congrArg ULift.down h
    refine J.superset_covering ?_ (equalizerSieve_mem J f _ _ h')
    exact fun _ _ hg ↦ congrArg ULift.up hg

/-- Lifting the universe of a presheaf of types does not change whether a morphism is locally
surjective. -/
@[simp]
theorem isLocallySurjective_whiskerRight_uliftFunctor_iff {P Q : Cᵒᵖ ⥤ Type w} (f : P ⟶ Q) :
    IsLocallySurjective J (Functor.whiskerRight f uliftFunctor.{w'}) ↔ IsLocallySurjective J f := by
  refine ⟨fun _ ↦ ⟨fun s ↦ ?_⟩, fun _ ↦ ⟨fun s ↦ ?_⟩⟩
  · refine J.superset_covering ?_ (imageSieve_mem J
      (Functor.whiskerRight f uliftFunctor.{w'}) ⟨s⟩)
    exact fun _ _ ⟨t, ht⟩ ↦ ⟨t.down, congrArg ULift.down ht⟩
  · refine J.superset_covering ?_ (imageSieve_mem J f s.down)
    exact fun _ _ ⟨t, ht⟩ ↦ ⟨⟨t⟩, congrArg ULift.up ht⟩

end CategoryTheory.Presheaf

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- For presheaves with values in a universe `Type (max w v u)` at least as large as those of the
site, the morphisms that sheafification inverts are the locally bijective ones. -/
instance wEqualsLocallyBijective_type_max : J.WEqualsLocallyBijective (Type (max w v u)) :=
  have : EssentiallySmall.{max w v u} C := essentiallySmallSelf.{w} C
  .ofEssentiallySmall J

/-- A locally bijective morphism of presheaves of types is inverted by sheafification. Unlike
`GrothendieckTopology.W_of_isLocallyBijective`, this needs no comparison between the universe of the
presheaves and that of the site: it is checked after lifting universes. -/
lemma W_of_isLocallyBijective_type {P Q : Cᵒᵖ ⥤ Type w} (f : P ⟶ Q)
    [Presheaf.IsLocallyInjective J f] [Presheaf.IsLocallySurjective J f] : J.W f := by
  intro Z hZ
  let L := (Functor.whiskeringRight Cᵒᵖ _ _).obj uliftFunctor.{max v u, w}
  have hL : L.FullyFaithful := fullyFaithfulULiftFunctor.whiskeringRight Cᵒᵖ
  have : Presheaf.IsLocallyInjective J (L.map f) :=
    (Presheaf.isLocallyInjective_whiskerRight_uliftFunctor_iff J f).2 inferInstance
  have : Presheaf.IsLocallySurjective J (L.map f) :=
    (Presheaf.isLocallySurjective_whiskerRight_uliftFunctor_iff J f).2 inferInstance
  have h := J.W_of_isLocallyBijective (L.map f) (L.obj Z)
    (HasSheafCompose.isSheaf (F := uliftFunctor.{max v u, w}) Z hZ)
  rw [← Function.Bijective.of_comp_iff' (hL.homEquiv (X := P) (Y := Z)).bijective]
  convert h.comp (hL.homEquiv (X := Q) (Y := Z)).bijective using 1
  ext1 g
  exact L.map_comp f g

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {A : Type*} [Category* A]
  {FA : A → A → Type*} {CA : A → Type*} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory A FA] [HasWeakSheafify J A] [J.WEqualsLocallyBijective A]

/-- **A locally bijective morphism to a sheaf is its sheafification.** If sheafification inverts
exactly the locally bijective morphisms, then for a locally injective and locally surjective
morphism `φ : P ⟶ F` from a presheaf to a sheaf, the induced morphism `sheafifyLift J φ` from the
sheafification of `P` to `F` is an isomorphism of sheaves. -/
theorem isIso_homMk_sheafifyLift {P : Cᵒᵖ ⥤ A} {F : Sheaf J A} (φ : P ⟶ F.obj)
    [Presheaf.IsLocallyInjective J φ] [Presheaf.IsLocallySurjective J φ] :
    IsIso (ObjectProperty.homMk (sheafifyLift J φ F.property) :
      (presheafToSheaf J A).obj P ⟶ F) :=
  -- On presheaves, the morphism precomposed with `toSheafify` is the locally bijective `φ`, so it
  -- is a weak equivalence by two-out-of-three.
  (J.W_sheafToPresheaf_map_iff_isIso _).1 <|
    J.W.of_precomp _ _ (J.W_toSheafify _) <| by
      rw [ObjectProperty.ι_map, ObjectProperty.homMk_hom, toSheafify_sheafifyLift]
      exact J.W_of_isLocallyBijective φ

section HasSheafify

open Limits

section LegHelpers

omit [J.WEqualsLocallyBijective A] in
private lemma toSheafify_app_proj_eq_of_comp {P Q : Cᵒᵖ ⥤ A} {F : Sheaf J A}
    {ψ : Q ⟶ F.obj} {π : Q ⟶ P} {l : F ⟶ (presheafToSheaf J A).obj P}
    (hcomp : ψ ≫ l.hom = π ≫ toSheafify J P) {U : Cᵒᵖ} {x y : ToType (Q.obj U)}
    (hxy : ψ.app U x = ψ.app U y) :
    (toSheafify J P).app U (π.app U x) = (toSheafify J P).app U (π.app U y) := by
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp U) x
  have hy := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp U) y
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hx hy
  exact hx.symm.trans ((congrArg (l.hom.app U) hxy).trans hy)

omit [HasWeakSheafify J A] [J.WEqualsLocallyBijective A] in
private lemma app_map_eq_of_map_app_eq {P Q : Cᵒᵖ ⥤ A} (π : Q ⟶ P) {U : Cᵒᵖ} {V : C}
    (h : V ⟶ U.unop) {x y : ToType (Q.obj U)}
    (hV : P.map h.op (π.app U x) = P.map h.op (π.app U y)) :
    π.app (op V) (Q.map h.op x) = π.app (op V) (Q.map h.op y) := by
  have hx := ConcreteCategory.congr_hom (π.naturality h.op) x
  have hy := ConcreteCategory.congr_hom (π.naturality h.op) y
  simp only [ConcreteCategory.comp_apply] at hx hy
  exact hx.trans (hV.trans hy.symm)

omit [J.WEqualsLocallyBijective A] in
private lemma sheafPullback_leg_app_eq {P Q : Cᵒᵖ ⥤ A} {F : Sheaf J A}
    {ψ : Q ⟶ F.obj} {π : Q ⟶ P} {l : F ⟶ (presheafToSheaf J A).obj P}
    (hcomp : ψ ≫ l.hom = π ≫ toSheafify J P) {U V W : C} (h : V ⟶ U) (k : W ⟶ V)
    {s : ToType (F.obj.obj (op U))} {p₀ : ToType (P.obj (op V))} {p : ToType (Q.obj (op W))}
    (hp₀ : (toSheafify J P).app (op V) p₀ = (sheafify J P).map h.op (l.hom.app (op U) s))
    (hp : π.app (op W) p = P.map k.op p₀) :
    l.hom.app (op W) (ψ.app (op W) p) = l.hom.app (op W) (F.obj.map (k ≫ h).op s) := by
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op W)) p
  have h2 := ConcreteCategory.congr_hom ((toSheafify J P).naturality k.op) p₀
  have h3 := ConcreteCategory.congr_hom (l.hom.naturality (k ≫ h).op) s
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, op_comp, Functor.map_comp]
    at h1 h2 h3 ⊢
  exact h1.trans ((congrArg ((toSheafify J P).app (op W)) hp).trans
    (h2.trans ((congrArg ((sheafify J P).map k.op) hp₀).trans h3.symm)))

omit [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]
  [J.WEqualsLocallyBijective A] in
private lemma homMk_sheafifyLift_comp_eq {P Q : Cᵒᵖ ⥤ A} {F : Sheaf J A}
    {ψ : Q ⟶ F.obj} {π : Q ⟶ P} {l : F ⟶ (presheafToSheaf J A).obj P}
    (hcomp : ψ ≫ l.hom = π ≫ toSheafify J P) :
    (ObjectProperty.homMk (sheafifyLift J ψ F.property) : (presheafToSheaf J A).obj Q ⟶ F) ≫ l =
      (presheafToSheaf J A).map π := by
  apply ((sheafificationAdjunction J A).homEquiv Q ((presheafToSheaf J A).obj P)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
    sheafificationAdjunction_unit_app, ObjectProperty.ι_map, ObjectProperty.homMk_hom,
    toSheafify_sheafifyLift_assoc, ObjectProperty.ι_map, hcomp, toSheafify_naturality,
    ObjectProperty.ι_map]

end LegHelpers

section Pullbacks

variable [HasPullbacks A]

private noncomputable def pullbackSheafCone {P₁ P₂ Q : Cᵒᵖ ⥤ A} (f : P₁ ⟶ Q) (g : P₂ ⟶ Q) :
    PullbackCone ((presheafToSheaf J A).map f).hom ((presheafToSheaf J A).map g).hom :=
  PullbackCone.mk
    (pullback.fst ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g)).hom
    (pullback.snd ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g)).hom
    ((sheafToPresheaf J A).congr_map
      (pullback.condition (f := (presheafToSheaf J A).map f) (g := (presheafToSheaf J A).map g)))

private noncomputable def isLimit_pullbackSheafCone {P₁ P₂ Q : Cᵒᵖ ⥤ A}
    (f : P₁ ⟶ Q) (g : P₂ ⟶ Q) :
    IsLimit (pullbackSheafCone J f g) :=
  isLimitPullbackConeMapOfIsLimit (sheafToPresheaf J A) _
    (pullbackIsPullback ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g))

/-- The canonical presheaf map from `pullback f g` into the underlying presheaf of
`pullback (a f) (a g)`. -/
private noncomputable def pullbackToSheafPullback {P₁ P₂ Q : Cᵒᵖ ⥤ A} (f : P₁ ⟶ Q) (g : P₂ ⟶ Q) :
    pullback f g ⟶ (pullback ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g)).obj :=
  PullbackCone.IsLimit.lift (isLimit_pullbackSheafCone J f g)
    (pullback.fst f g ≫ toSheafify J P₁)
    (pullback.snd f g ≫ toSheafify J P₂)
    (by
      simp only [Category.assoc]
      rw [← toSheafify_naturality, ← toSheafify_naturality, pullback.condition_assoc])

private lemma pullbackToSheafPullback_comp_fst {P₁ P₂ Q : Cᵒᵖ ⥤ A} (f : P₁ ⟶ Q) (g : P₂ ⟶ Q) :
    pullbackToSheafPullback J f g ≫
        (pullback.fst ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g)).hom =
      pullback.fst f g ≫ toSheafify J P₁ :=
  PullbackCone.IsLimit.lift_fst (isLimit_pullbackSheafCone J f g) _ _ _

private lemma pullbackToSheafPullback_comp_snd {P₁ P₂ Q : Cᵒᵖ ⥤ A} (f : P₁ ⟶ Q) (g : P₂ ⟶ Q) :
    pullbackToSheafPullback J f g ≫
        (pullback.snd ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g)).hom =
      pullback.snd f g ≫ toSheafify J P₂ :=
  PullbackCone.IsLimit.lift_snd (isLimit_pullbackSheafCone J f g) _ _ _

omit [J.WEqualsLocallyBijective A] in
private lemma toSheafify_app_eq_of_pullback_lift {P₁ P₂ Q : Cᵒᵖ ⥤ A}
    (f : P₁ ⟶ Q) (g : P₂ ⟶ Q) {U V : C} (h : V ⟶ U)
    (s : ToType
      ((pullback ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g)).obj.obj (op U)))
    {p₁ : ToType (P₁.obj (op V))} {p₂ : ToType (P₂.obj (op V))}
    (hp₁ : (toSheafify J P₁).app (op V) p₁ =
      (sheafify J P₁).map h.op
        ((pullback.fst ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g)).hom.app
          (op U) s))
    (hp₂ : (toSheafify J P₂).app (op V) p₂ =
      (sheafify J P₂).map h.op
        ((pullback.snd ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g)).hom.app
          (op U) s)) :
    (toSheafify J Q).app (op V) (f.app (op V) p₁) =
      (toSheafify J Q).app (op V) (g.app (op V) p₂) := by
  let a := presheafToSheaf J A
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality J f) (op V)) p₁
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality J g) (op V)) p₂
  have hcond := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((sheafToPresheaf J A).congr_map
      (pullback.condition (f := a.map f) (g := a.map g))) (op V))
    ((pullback (a.map f) (a.map g)).obj.map h.op s)
  have hnat₁ := ConcreteCategory.congr_hom
    ((pullback.fst (a.map f) (a.map g)).hom.naturality h.op) s
  have hnat₂ := ConcreteCategory.congr_hom
    ((pullback.snd (a.map f) (a.map g)).hom.naturality h.op) s
  simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2 hcond hnat₁ hnat₂
  rw [h1, h2, hp₁, hp₂, ← hnat₁, ← hnat₂]
  exact hcond

variable [PreservesLimitsOfShape WalkingCospan (forget A)]

private noncomputable def isLimit_forget_eval_pullback {P₁ P₂ Q : Cᵒᵖ ⥤ A}
    (f : P₁ ⟶ Q) (g : P₂ ⟶ Q) (V : C) :
    IsLimit (PullbackCone.mk
      (((evaluation Cᵒᵖ A).obj (op V) ⋙ forget A).map (pullback.fst f g))
      (((evaluation Cᵒᵖ A).obj (op V) ⋙ forget A).map (pullback.snd f g))
      (by rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition])) :=
  isLimitPullbackConeMapOfIsLimit ((evaluation Cᵒᵖ A).obj (op V) ⋙ forget A) _
    (pullbackIsPullback f g)

private lemma isLocallyInjective_pullbackToSheafPullback {P₁ P₂ Q : Cᵒᵖ ⥤ A}
    (f : P₁ ⟶ Q) (g : P₂ ⟶ Q) :
    Presheaf.IsLocallyInjective J (pullbackToSheafPullback J f g) := ⟨fun {U} x y hxy ↦ by
  have h₁ := toSheafify_app_proj_eq_of_comp J (pullbackToSheafPullback_comp_fst J f g) hxy
  have h₂ := toSheafify_app_proj_eq_of_comp J (pullbackToSheafPullback_comp_snd J f g) hxy
  refine J.superset_covering ?_ (J.intersection_covering
    (Presheaf.equalizerSieve_mem J (toSheafify J P₁) _ _ h₁)
    (Presheaf.equalizerSieve_mem J (toSheafify J P₂) _ _ h₂))
  rintro V h ⟨hV₁, hV₂⟩
  exact PullbackCone.IsLimit.type_ext (isLimit_forget_eval_pullback f g V)
    (app_map_eq_of_map_app_eq (pullback.fst f g) h hV₁)
    (app_map_eq_of_map_app_eq (pullback.snd f g) h hV₂)⟩

private noncomputable def isLimit_forget_eval_sheafPullback {P₁ P₂ Q : Cᵒᵖ ⥤ A}
    (f : P₁ ⟶ Q) (g : P₂ ⟶ Q) (W : C) :
    IsLimit (PullbackCone.mk
      ((sheafToPresheaf J A ⋙ (evaluation Cᵒᵖ A).obj (op W) ⋙ forget A).map
        (pullback.fst ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g)))
      ((sheafToPresheaf J A ⋙ (evaluation Cᵒᵖ A).obj (op W) ⋙ forget A).map
        (pullback.snd ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g)))
      (by rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition])) :=
  isLimitPullbackConeMapOfIsLimit
    (sheafToPresheaf J A ⋙ (evaluation Cᵒᵖ A).obj (op W) ⋙ forget A) _
    (pullbackIsPullback ((presheafToSheaf J A).map f) ((presheafToSheaf J A).map g))

private lemma isLocallySurjective_pullbackToSheafPullback {P₁ P₂ Q : Cᵒᵖ ⥤ A}
    (f : P₁ ⟶ Q) (g : P₂ ⟶ Q) :
    Presheaf.IsLocallySurjective J (pullbackToSheafPullback J f g) := ⟨fun {U} s ↦ by
  let a := presheafToSheaf J A
  refine J.transitive (J.intersection_covering
    (Presheaf.imageSieve_mem J (toSheafify J P₁)
      ((pullback.fst (a.map f) (a.map g)).hom.app (op U) s))
    (Presheaf.imageSieve_mem J (toSheafify J P₂)
      ((pullback.snd (a.map f) (a.map g)).hom.app (op U) s))) _ ?_
  rintro V h ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
  refine J.superset_covering ?_ (Presheaf.equalizerSieve_mem J (toSheafify J Q) _ _
    (toSheafify_app_eq_of_pullback_lift J f g h s hp₁ hp₂))
  intro W k hk
  have hfg : f.app (op W) (P₁.map k.op p₁) = g.app (op W) (P₂.map k.op p₂) := by
    have hf := ConcreteCategory.congr_hom (f.naturality k.op) p₁
    have hg := ConcreteCategory.congr_hom (g.naturality k.op) p₂
    simp only [ConcreteCategory.comp_apply] at hf hg
    exact hf.trans (hk.trans hg.symm)
  have hc := isLimit_forget_eval_pullback f g W
  let p := (PullbackCone.IsLimit.equivPullbackObj hc).symm ⟨⟨P₁.map k.op p₁, P₂.map k.op p₂⟩, hfg⟩
  have hp₁' := PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst hc
    ⟨⟨P₁.map k.op p₁, P₂.map k.op p₂⟩, hfg⟩
  have hp₂' := PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd hc
    ⟨⟨P₁.map k.op p₁, P₂.map k.op p₂⟩, hfg⟩
  exact ⟨p, PullbackCone.IsLimit.type_ext (isLimit_forget_eval_sheafPullback J f g W)
    (sheafPullback_leg_app_eq J (pullbackToSheafPullback_comp_fst J f g) h k hp₁ hp₁')
    (sheafPullback_leg_app_eq J (pullbackToSheafPullback_comp_snd J f g) h k hp₂ hp₂')⟩⟩

include FA CA in
private lemma preservesPullback_presheafToSheaf {P₁ P₂ Q : Cᵒᵖ ⥤ A} (f : P₁ ⟶ Q) (g : P₂ ⟶ Q) :
    PreservesLimit (cospan f g) (presheafToSheaf J A) := by
  let a := presheafToSheaf J A
  let F := pullback (a.map f) (a.map g)
  have := isLocallyInjective_pullbackToSheafPullback J f g
  have := isLocallySurjective_pullbackToSheafPullback J f g
  have hiso : IsIso (ObjectProperty.homMk
      (sheafifyLift J (pullbackToSheafPullback J f g) F.property) : a.obj (pullback f g) ⟶ F) :=
    isIso_homMk_sheafifyLift J (pullbackToSheafPullback J f g)
  have heq : (ObjectProperty.homMk
      (sheafifyLift J (pullbackToSheafPullback J f g) F.property) : a.obj (pullback f g) ⟶ F) =
      pullbackComparison a f g := by
    apply pullback.hom_ext
    · rw [pullbackComparison_comp_fst]
      exact homMk_sheafifyLift_comp_eq J (pullbackToSheafPullback_comp_fst J f g)
    · rw [pullbackComparison_comp_snd]
      exact homMk_sheafifyLift_comp_eq J (pullbackToSheafPullback_comp_snd J f g)
  rw [heq] at hiso
  exact PreservesPullback.of_iso_comparison a

end Pullbacks

/-- **Weak sheafification is left exact when `J.W` is the locally bijective morphisms.**
If `A` has terminal objects and pullbacks preserved by `forget A`, then any weak sheafification
functor for `A` whose inverted morphisms are the locally bijective ones preserves finite limits,
yielding `HasSheafify J A`. -/
theorem hasSheafify_of_hasWeakSheafify.{u', v'} (A : Type u') [Category.{v'} A]
    {FA : A → A → Type*} {CA : A → Type*} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
    [ConcreteCategory A FA] [HasTerminal A] [HasPullbacks A]
    [PreservesLimitsOfShape WalkingCospan (forget A)]
    [HasWeakSheafify J A] [J.WEqualsLocallyBijective A] :
    HasSheafify J A where
  isRightAdjoint := inferInstance
  isLeftExact := by
    -- Mathlib's `Reflective (sheafToPresheaf J A)` instance sets `L := presheafToSheaf J A`, so
    -- `monadicLeftAdjoint (sheafToPresheaf J A)` reduces definitionally to `presheafToSheaf J A`.
    have : PreservesLimitsOfShape (Discrete.{max u v'} PEmpty)
        (monadicLeftAdjoint (sheafToPresheaf J A)) :=
      leftAdjoint_preservesTerminal_of_reflective (sheafToPresheaf J A)
    have : PreservesLimitsOfShape (Discrete.{max u v'} PEmpty) (presheafToSheaf J A) :=
      inferInstanceAs (PreservesLimitsOfShape (Discrete.{max u v'} PEmpty)
        (monadicLeftAdjoint (sheafToPresheaf J A)))
    -- Transport from `Discrete.{max u v'} PEmpty` to `Discrete PEmpty.{1}`, the universe expected
    -- by `preservesFiniteLimits_of_preservesTerminal_and_pullbacks`.
    have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (presheafToSheaf J A) :=
      preservesLimitsOfShape_of_equiv
        (Discrete.equivalence (Equiv.equivOfIsEmpty PEmpty.{max u v' + 1} PEmpty.{1}))
        (presheafToSheaf J A)
    have : PreservesLimitsOfShape WalkingCospan (presheafToSheaf J A) :=
      ⟨fun {K} ↦
        have := preservesPullback_presheafToSheaf J (K.map WalkingCospan.Hom.inl)
          (K.map WalkingCospan.Hom.inr)
        preservesLimit_of_iso_diagram (presheafToSheaf J A) (diagramIsoCospan K).symm⟩
    exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks (presheafToSheaf J A)

end HasSheafify

end CategoryTheory
