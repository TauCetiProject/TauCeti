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
public import Mathlib.CategoryTheory.Sites.Spaces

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
On a one-point space, a locally bijective morphism of presheaves with concrete coefficients
induces a bijection on global sections (`CategoryTheory.Presheaf.bijective_app_top_of_unique`).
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

namespace CategoryTheory.Presheaf

open TopologicalSpace

/-- A locally injective and locally surjective morphism of presheaves on a one-point space
is bijective on sections over the top open. -/
theorem bijective_app_top_of_unique {X : Type u} [TopologicalSpace X] [Unique X]
    {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
    [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory A FA]
    {F G : (Opens X)ᵒᵖ ⥤ A} (ψ : F ⟶ G)
    [IsLocallyInjective (Opens.grothendieckTopology X) ψ]
    [IsLocallySurjective (Opens.grothendieckTopology X) ψ] :
    Function.Bijective (ψ.app (op ⊤)) := by
  have htop (S : Sieve (⊤ : Opens X))
      (hS : S ∈ Opens.grothendieckTopology X ⊤) : S = ⊤ := by
    obtain ⟨V, i, hi, hv⟩ := hS default (Opens.mem_top _)
    have hV : V = ⊤ := top_unique fun x _ ↦ (Unique.eq_default x).symm ▸ hv
    subst V
    have : i = 𝟙 _ := Subsingleton.elim _ _
    subst i
    exact Sieve.id_mem_iff_eq_top.mp hi
  exact ⟨injective_app_of_isLocallyInjective (Opens.grothendieckTopology X)
      (Functor.whiskerRight ψ (forget A)) htop,
    surjective_app_of_isLocallySurjective (Opens.grothendieckTopology X)
      (Functor.whiskerRight ψ (forget A)) htop⟩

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

end CategoryTheory
