/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Skeletal
public import TauCeti.CategoryTheory.Limits.Types.Sections
public import TauCeti.CategoryTheory.Sites.CoversTop
import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Torsors under a sheaf of groups and their classes

Let `G` be a sheaf of groups on a site `(C, J)`. A `G`-torsor is a sheaf of sets `P` with a left
action of `G` which is locally nonempty and on which `G` acts simply transitively, that is, the
map `G × P → P × P`, `(g, p) ↦ (g • p, p)`, is an isomorphism. This file defines `G`-torsors, their
morphisms, and the pointed set `NonabelianH1 G` of isomorphism classes of `G`-torsors, whose base
point is the class of the trivial torsor `G`.

This is the intrinsic, cover-free description of the first cohomology of a sheaf of possibly
nonabelian groups. Mathlib's `CategoryTheory.PresheafOfGroups.H1` is the cocycle description
relative to a fixed family of objects; here no covering is chosen.

## Main declarations

* `CategoryTheory.Sheaf.Torsor G`: a `G`-torsor; the action is objectwise and compatible with
  restriction, the local nonemptiness is phrased with Mathlib's `GrothendieckTopology.CoversTop`.
* `CategoryTheory.Sheaf.Torsor.isLocallySurjective_of_exists_eq_smul`: a morphism of sheaves of
  sets between torsors whose image is stable under the action is locally surjective.
* `CategoryTheory.Sheaf.Torsor.isIso_hom`: a morphism of `G`-torsors is an isomorphism of
  sheaves, so the category of `G`-torsors is a groupoid.
* `CategoryTheory.Sheaf.Torsor.trivial G`: the trivial torsor, `G` acting on itself by left
  multiplication.
* `CategoryTheory.Sheaf.Torsor.toSheaf` and `CategoryTheory.Sheaf.Torsor.isoMk`: the faithful
  forgetful functor to sheaves of sets, and isomorphisms of torsors from equivariant isomorphisms
  of sheaves.
* `CategoryTheory.Sheaf.Torsor.toMulActionSheaf`: the functor from torsors to sheaves of sets with
  an action of `G`, which is fully faithful
  (`CategoryTheory.Sheaf.Torsor.fullyFaithfulToMulActionSheaf`). The action is free.
* `CategoryTheory.Sheaf.Torsor.trivialHomEquiv`: morphisms from the trivial torsor to `P` are
  the global sections of `P`, and `CategoryTheory.Sheaf.Torsor.trivialHomEquivOfIsTerminal`: they
  are the sections of `P` over a terminal object, if there is one.
* `CategoryTheory.Sheaf.Torsor.trivialEndEquiv`: the endomorphisms of the trivial torsor are the
  compatible families of sections of `G`, as monoids.
* `CategoryTheory.Sheaf.Torsor.sdiv`: the difference of two sections of a torsor, the unique
  section of `G` taking the second to the first.
* `CategoryTheory.Sheaf.Torsor.nonempty_trivial_iso_of_isTerminal_of_section`: a torsor with a
  section over a terminal object is trivial.
* `CategoryTheory.Sheaf.Torsor.isoOfSection`: a section of `P` along a functor `u` identifies
  the restrictions of `G` and of `P` along `u`.
* `CategoryTheory.Sheaf.Torsor.eq_of_forall_map_eq`: two sections of a sheaf of sets are equal if
  their restrictions to every object over which a torsor has a section are.
* `CategoryTheory.Sheaf.Torsor.exists_sections_eq_of_smul_invariant`: a `G`-invariant morphism
  from a torsor to a sheaf of sets is given by a global section.
* `CategoryTheory.Sheaf.Torsor.descOfSMulInvariant`: a morphism `P × X ⟶ Y` of sheaves of sets
  which is invariant under the action of `G` on `P` descends to a morphism `X ⟶ Y`.
* `CategoryTheory.Sheaf.Torsor.isIso_of_bijective_app`: a morphism of sheaves of sets which is
  bijective over every object over which a torsor has a section is an isomorphism.
* `CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop`: two morphisms of torsors which agree on
  one section over each object of a covering family are equal.
* `CategoryTheory.Sheaf.Torsor.exists_hom_app_eq_of_sdiv_eq`: two torsors with sections over a
  covering family whose differences agree on overlaps are isomorphic, by a morphism matching the
  sections.
* `CategoryTheory.Sheaf.Torsor.prod P Q`: the product of a `G`-torsor and an `H`-torsor, a torsor
  under `G × H`.
* `CategoryTheory.Sheaf.NonabelianH1 G`: the pointed set of isomorphism classes of `G`-torsors,
  with `NonabelianH1.mk`, `NonabelianH1.lift` and `NonabelianH1.mk_eq_mk_iff`.
* `CategoryTheory.Sheaf.NonabelianH1.skeletonEquiv`: torsor classes are the objects of the
  skeleton of the category of `G`-torsors.
* `CategoryTheory.Sheaf.NonabelianH1.mk_eq_one_iff`: a torsor is trivial if and only if it has a
  global section.
* `CategoryTheory.Sheaf.NonabelianH1.subsingleton_of_isTerminal_of_id_mem`: if every covering
  sieve of a terminal object contains its identity, every torsor is trivial.

## References

* [The Stacks project, Section 21.4 (03AG)](https://stacks.math.columbia.edu/tag/03AG),
  Definition 21.4.1 (03AH) and Lemma 21.4.2 (03AI).
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A torsor under a sheaf of groups `G` (Stacks, Definition 21.4.1 (03AH)): a sheaf of sets
with a left action of `G` which is locally nonempty and on which `G` acts simply transitively. -/
structure Torsor (G : Sheaf J GrpCat.{w}) where
  /-- The underlying sheaf of sets. -/
  sheaf : Sheaf J (Type w)
  /-- The action of the sections of `G` on the sections of the torsor. -/
  [mulAction (U : Cᵒᵖ) : MulAction (G.obj.obj U) (sheaf.obj.obj U)]
  /-- The action commutes with restriction. -/
  map_smul ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V) (g : G.obj.obj U) (p : sheaf.obj.obj U) :
    sheaf.obj.map f (g • p) = G.obj.map f g • sheaf.obj.map f p
  /-- The torsor is locally nonempty: the objects over which it has a section cover the site. -/
  coversTop : J.CoversTop fun U : {U : C // Nonempty (sheaf.obj.obj (op U))} ↦ U.val
  /-- The action is simply transitive: `(g, p) ↦ (g • p, p)` is a bijection on sections. -/
  bijective (U : Cᵒᵖ) :
    Function.Bijective fun x : G.obj.obj U × sheaf.obj.obj U ↦ (x.1 • x.2, x.2)

attribute [instance] Torsor.mulAction

namespace Torsor

variable {G : Sheaf J GrpCat.{w}}

section Action

variable (P : Torsor G) (U : Cᵒᵖ)

/-- On each object, the action of `G` on the sections of a torsor is pretransitive. -/
instance isPretransitive : MulAction.IsPretransitive (G.obj.obj U) (P.sheaf.obj.obj U) where
  exists_smul_eq p q := by
    obtain ⟨⟨g, p'⟩, h⟩ := (P.bijective U).2 (q, p)
    obtain ⟨hq, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨g, hq⟩

variable {U} in
/-- The action on the sections of a torsor is free. -/
lemma smul_left_injective (p : P.sheaf.obj.obj U) :
    Function.Injective fun g : G.obj.obj U ↦ g • p := fun g h hgh ↦
  (Prod.ext_iff.1 (@(P.bijective U).1 (g, p) (h, p) (Prod.ext hgh rfl))).1

variable {U} in
/-- The difference of two sections `p` and `q` of a torsor over `U`: the unique section `g` of
`G` over `U` with `g • q = p` (`sdiv_smul`, `eq_sdiv_of_smul_eq`). It is trivial on the
diagonal (`sdiv_self`), multiplicative (`sdiv_mul_sdiv_cancel`) and compatible with restriction
(`map_sdiv`). -/
noncomputable def sdiv (p q : P.sheaf.obj.obj U) : G.obj.obj U :=
  (MulAction.exists_smul_eq (G.obj.obj U) q p).choose

variable {U} in
/-- The difference of `p` and `q` takes `q` to `p`. -/
@[simp]
lemma sdiv_smul (p q : P.sheaf.obj.obj U) : P.sdiv p q • q = p :=
  (MulAction.exists_smul_eq (G.obj.obj U) q p).choose_spec

variable {U} in
/-- A section of `G` taking `q` to `p` is the difference of `p` and `q`. -/
lemma eq_sdiv_of_smul_eq {p q : P.sheaf.obj.obj U} {g : G.obj.obj U} (hg : g • q = p) :
    g = P.sdiv p q :=
  P.smul_left_injective q (hg.trans (P.sdiv_smul p q).symm)

variable {U} in
/-- The difference of `p` and `q` is the only section of `G` taking `q` to `p`. -/
lemma eq_sdiv_iff {p q : P.sheaf.obj.obj U} {g : G.obj.obj U} : g = P.sdiv p q ↔ g • q = p :=
  ⟨fun h ↦ h ▸ P.sdiv_smul p q, P.eq_sdiv_of_smul_eq⟩

variable {U} in
/-- Scalar division cancels the action on the first argument. -/
@[simp]
lemma smul_sdiv (g : G.obj.obj U) (q : P.sheaf.obj.obj U) : P.sdiv (g • q) q = g :=
  (P.eq_sdiv_of_smul_eq rfl).symm

variable {U} in
/-- The difference of a section with itself is trivial. -/
@[simp]
lemma sdiv_self (p : P.sheaf.obj.obj U) : P.sdiv p p = 1 :=
  (P.eq_sdiv_of_smul_eq (one_smul _ p)).symm

variable {U} in
/-- Differences compose: the difference of `p` and `q` times that of `q` and `r` is the
difference of `p` and `r`. -/
@[simp]
lemma sdiv_mul_sdiv_cancel (p q r : P.sheaf.obj.obj U) : P.sdiv p q * P.sdiv q r = P.sdiv p r :=
  P.eq_sdiv_of_smul_eq (by rw [mul_smul, sdiv_smul, sdiv_smul])

variable {U} in
/-- The inverse of the difference of `p` and `q` is the difference of `q` and `p`. -/
@[simp]
lemma inv_sdiv_eq_sdiv_rev (p q : P.sheaf.obj.obj U) : (P.sdiv p q)⁻¹ = P.sdiv q p :=
  inv_eq_of_mul_eq_one_right (by rw [sdiv_mul_sdiv_cancel, sdiv_self])

variable {U} in
/-- Acting on the first argument multiplies the difference on the left. -/
lemma smul_sdiv_assoc (g : G.obj.obj U) (p q : P.sheaf.obj.obj U) :
    P.sdiv (g • p) q = g * P.sdiv p q :=
  (P.eq_sdiv_of_smul_eq (by rw [mul_smul, sdiv_smul])).symm

variable {U} in
/-- Acting on the second argument divides the difference on the right. -/
lemma sdiv_smul_eq_sdiv_div (p q : P.sheaf.obj.obj U) (g : G.obj.obj U) :
    P.sdiv p (g • q) = P.sdiv p q / g :=
  (P.eq_sdiv_of_smul_eq (by rw [← mul_smul, div_mul_cancel, sdiv_smul])).symm

/-- Differences are compatible with restriction. -/
@[simp]
lemma map_sdiv {U V : Cᵒᵖ} (f : U ⟶ V) (p q : P.sheaf.obj.obj U) :
    G.obj.map f (P.sdiv p q) = P.sdiv (P.sheaf.obj.map f p) (P.sheaf.obj.map f q) :=
  P.eq_sdiv_of_smul_eq (by rw [← P.map_smul, sdiv_smul])

end Action

/-- A morphism of `G`-torsors: a `G`-equivariant morphism of the underlying sheaves. -/
@[ext]
structure Hom (P Q : Torsor G) where
  /-- The underlying morphism of sheaves. -/
  hom : P.sheaf ⟶ Q.sheaf
  /-- The morphism is `G`-equivariant. -/
  map_smul (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U) :
    hom.hom.app U (g • p) = g • hom.hom.app U p

instance : Category (Torsor G) where
  Hom := Hom
  id P := ⟨𝟙 _, fun _ _ _ ↦ rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun U a p ↦ by simp [f.map_smul, g.map_smul]⟩

variable {P Q R : Torsor G}

@[ext]
lemma hom_ext {f g : P ⟶ Q} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom (P : Torsor G) : Hom.hom (𝟙 P) = 𝟙 P.sheaf := rfl

@[simp]
lemma comp_hom (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The inverse of an isomorphism of torsors undoes its forward map on sections. -/
@[simp]
lemma _root_.CategoryTheory.Iso.torsor_hom_inv_id_apply (e : P ≅ Q) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) : e.inv.hom.hom.app U (e.hom.hom.hom.app U p) = p :=
  congrArg (fun f ↦ f.hom.hom.app U p) e.hom_inv_id

variable (G) in
/-- The functor from `G`-torsors to sheaves of sets with an action of `G`. It is implicitly
reducible so that `rw` and `simp` can identify the action of `G` on its values with that on the
torsor. -/
@[expose, implicit_reducible, simps]
def toMulActionSheaf : Torsor G ⥤ MulActionSheaf G where
  obj P := { sheaf := P.sheaf, mulAction := P.mulAction, map_smul := P.map_smul }
  map φ := ⟨φ.hom, φ.map_smul⟩

/-- The action on the sheaf of sets underlying a torsor is free. -/
instance (P : Torsor G) (U : Cᵒᵖ) :
    IsCancelSMul (G.obj.obj U) (((toMulActionSheaf G).obj P).sheaf.obj.obj U) where
  right_cancel' _ _ p h := P.smul_left_injective p h

/-- A morphism of sheaves of sets from a `G`-torsor to an `H`-torsor which is equivariant along
`φ : G ⟶ H` is injective on the sections over `U` as soon as `φ` is. -/
lemma injective_app_of_map_smul {H : Sheaf J GrpCat.{w}} {Q : Torsor H} (φ : G ⟶ H)
    (f : P.sheaf ⟶ Q.sheaf) (U : Cᵒᵖ) (hφ : Function.Injective (φ.hom.app U))
    (hf : ∀ (g : G.obj.obj U) (p : P.sheaf.obj.obj U),
      f.hom.app U (g • p) = φ.hom.app U g • f.hom.app U p) :
    Function.Injective (f.hom.app U) := by
  have : IsCancelSMul (H.obj.obj U) (Q.sheaf.obj.obj U) :=
    inferInstanceAs (IsCancelSMul (H.obj.obj U) (((toMulActionSheaf H).obj Q).sheaf.obj.obj U))
  exact MulAction.injective_of_map_smul (φ.hom.app U) (f.hom.app U) hφ hf

/-- A morphism of torsors is injective on sections. -/
lemma injective_app (f : P ⟶ Q) (U : Cᵒᵖ) : Function.Injective (f.hom.hom.app U) :=
  injective_app_of_map_smul (𝟙 G) f.hom U Function.injective_id (f.map_smul U)

/-- A morphism of sheaves of sets from a `G`-torsor to an `H`-torsor is locally surjective as
soon as its image is stable under the action of `H`. -/
lemma isLocallySurjective_of_exists_eq_smul {H : Sheaf J GrpCat.{w}} {Q : Torsor H}
    (f : P.sheaf ⟶ Q.sheaf)
    (hf : ∀ (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) (h : H.obj.obj U),
      ∃ p' : P.sheaf.obj.obj U, f.hom.app U p' = h • f.hom.app U p) :
    Presheaf.IsLocallySurjective J f.hom := by
  refine ⟨fun {U} q ↦ J.superset_covering ?_ (P.coversTop U)⟩
  rintro V a ⟨⟨W, ⟨p⟩⟩, ⟨b⟩⟩
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq (H.obj.obj (op V))
    (f.hom.app _ (P.sheaf.obj.map b.op p)) (Q.sheaf.obj.map a.op q)
  obtain ⟨p', hp'⟩ := hf _ (P.sheaf.obj.map b.op p) h
  exact ⟨p', hp'.trans hh⟩

/-- A morphism of torsors is an isomorphism of the underlying sheaves: it is injective on
sections, and locally surjective because the source is locally nonempty. -/
instance isIso_hom (f : P ⟶ Q) : IsIso f.hom :=
  (Sheaf.isLocallyBijective_iff_isIso (A := Type w) f.hom).1
    ⟨Presheaf.isLocallyInjective_of_injective _ _ (injective_app f),
      isLocallySurjective_of_exists_eq_smul f.hom fun U p g ↦ ⟨g • p, f.map_smul U g p⟩⟩

/-- Equivariant morphisms preserve scalar division. -/
@[simp]
lemma Hom.sdiv_map (f : P ⟶ Q) {U : Cᵒᵖ} (p q : P.sheaf.obj.obj U) :
    Q.sdiv (f.hom.hom.app U p) (f.hom.hom.app U q) = P.sdiv p q :=
  (Q.eq_sdiv_of_smul_eq (by rw [← f.map_smul, sdiv_smul])).symm

variable (G) in
/-- The forgetful functor from `G`-torsors to sheaves of types. -/
@[expose, simps]
def toSheaf : Torsor G ⥤ Sheaf J (Type w) where
  obj P := P.sheaf
  map φ := φ.hom

/-- The forgetful functor from torsors to sheaves is faithful: morphisms of torsors are
determined by their underlying morphisms of sheaves. -/
instance : (toSheaf G).Faithful where
  map_injective h := hom_ext h

variable (G) in
/-- The functor `toMulActionSheaf` is fully faithful: a morphism of torsors is an equivariant
morphism of the underlying sheaves. -/
def fullyFaithfulToMulActionSheaf : (toMulActionSheaf G).FullyFaithful where
  preimage f := ⟨f.hom, f.map_smul⟩

/-- The morphism of torsors given by an equivariant morphism has the same underlying morphism of
sheaves. -/
@[simp]
lemma fullyFaithfulToMulActionSheaf_preimage_hom {P Q : Torsor G}
    (f : (toMulActionSheaf G).obj P ⟶ (toMulActionSheaf G).obj Q) :
    ((fullyFaithfulToMulActionSheaf G).preimage f).hom = f.hom :=
  (rfl)

/-- An isomorphism of `G`-torsors from an isomorphism of the underlying sheaves whose forward
morphism is `G`-equivariant. -/
def isoMk {P Q : Torsor G} (e : P.sheaf ≅ Q.sheaf)
    (he : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U),
      e.hom.hom.app U (g • p) = g • e.hom.hom.app U p) : P ≅ Q where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, fun U g q ↦ by
    have h₁ (p : P.sheaf.obj.obj U) : e.inv.hom.app U (e.hom.hom.app U p) = p :=
      congrArg (fun k : P.sheaf ⟶ P.sheaf ↦ k.hom.app U p) e.hom_inv_id
    have h₂ (q : Q.sheaf.obj.obj U) : e.hom.hom.app U (e.inv.hom.app U q) = q :=
      congrArg (fun k : Q.sheaf ⟶ Q.sheaf ↦ k.hom.app U q) e.inv_hom_id
    rw [← h₂ q, ← he, h₁, h₁]⟩
  hom_inv_id := by ext1; exact e.hom_inv_id
  inv_hom_id := by ext1; exact e.inv_hom_id

/-- The underlying isomorphism of sheaves of `isoMk e he` is `e`. -/
@[simp]
lemma isoMk_hom_hom {P Q : Torsor G} (e : P.sheaf ≅ Q.sheaf)
    (he : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U),
      e.hom.hom.app U (g • p) = g • e.hom.hom.app U p) : (isoMk e he).hom.hom = e.hom :=
  (rfl)

/-- The inverse of `isoMk e he` lies over the inverse of `e`. -/
@[simp]
lemma isoMk_inv_hom {P Q : Torsor G} (e : P.sheaf ≅ Q.sheaf)
    (he : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U),
      e.hom.hom.app U (g • p) = g • e.hom.hom.app U p) : (isoMk e he).inv.hom = e.inv :=
  (rfl)

/-- A square of torsors with horizontal isomorphisms built by `isoMk` commutes if the underlying
square of sheaves does. This is the naturality condition of a family of isomorphisms `isoMk`. -/
lemma isoMk_hom_naturality {P P' Q Q' : Torsor G} {e : P.sheaf ≅ Q.sheaf} {e' : P'.sheaf ≅ Q'.sheaf}
    (he : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U),
      e.hom.hom.app U (g • p) = g • e.hom.hom.app U p)
    (he' : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P'.sheaf.obj.obj U),
      e'.hom.hom.app U (g • p) = g • e'.hom.hom.app U p)
    (φ : P ⟶ P') (ψ : Q ⟶ Q') (h : φ.hom ≫ e'.hom = e.hom ≫ ψ.hom) :
    φ ≫ (isoMk e' he').hom = (isoMk e he).hom ≫ ψ :=
  hom_ext (by simpa only [comp_hom, isoMk_hom_hom] using h)

/-- Every morphism of torsors is an isomorphism. -/
instance : IsGroupoid (Torsor G) where
  all_isIso f := by
    have h : (isoMk (asIso f.hom) f.map_smul).hom = f := hom_ext rfl
    rw [← h]
    infer_instance

variable (G) in
/-- The trivial `G`-torsor: `G` acting on itself by left multiplication.

The body is exposed because the sections of the trivial torsor are, by definition, the sections
of `G`; statements about morphisms out of it apply them to elements of `G`. Use `trivial_sheaf`,
`trivial_smul` and `trivial_sheaf_obj_map_apply` rather than unfolding it. -/
@[expose] def trivial : Torsor G where
  sheaf := (sheafCompose J (forget GrpCat.{w})).obj G
  mulAction U := Monoid.toMulAction (G.obj.obj U)
  map_smul _ _ f g p := map_mul (G.obj.map f).hom g p
  coversTop X := J.superset_covering (fun Y _ _ ↦ ⟨⟨Y, ⟨(1 : G.obj.obj (op Y))⟩⟩, ⟨𝟙 Y⟩⟩)
    (J.top_mem X)
  bijective U := (Equiv.prodCongrLeft fun p : G.obj.obj U ↦ Equiv.mulRight p).bijective

/-- The underlying sheaf of the trivial torsor is `G`, viewed as a sheaf of sets. -/
lemma trivial_sheaf : (trivial G).sheaf = (sheafCompose J (forget GrpCat.{w})).obj G :=
  rfl

/-- `G` acts on the trivial torsor by left multiplication. -/
@[simp]
lemma trivial_smul {U : Cᵒᵖ} (g : G.obj.obj U) (p : (trivial G).sheaf.obj.obj U) :
    g • p = @HMul.hMul (G.obj.obj U) (G.obj.obj U) _ _ g p :=
  rfl

/-- Restriction of sections of the trivial torsor is restriction of sections of `G`. -/
@[simp]
lemma trivial_sheaf_obj_map_apply {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj.obj U) :
    (trivial G).sheaf.obj.map f g = G.obj.map f g :=
  (rfl)

/-- Morphisms from the trivial torsor to `P` correspond to global sections of `P`: a morphism
is determined by the image of the unit section, and a global section `s` gives `g ↦ g • s`. -/
def trivialHomEquiv (P : Torsor G) : (trivial G ⟶ P) ≃ P.sheaf.obj.sections where
  toFun f := ⟨fun U ↦ f.hom.hom.app U (1 : G.obj.obj U), fun {U V} a ↦
    (NatTrans.naturality_apply f.hom.hom a (1 : G.obj.obj U)).symm.trans
      (congrArg (f.hom.hom.app V) (map_one (G.obj.map a).hom))⟩
  invFun s := ⟨ObjectProperty.homMk
    { app U := ↾fun g : G.obj.obj U ↦ g • s.val U
      naturality U V a := by
        ext (g : G.obj.obj U)
        exact ((P.map_smul a g (s.val U)).trans (congrArg _ (s.property a))).symm },
    fun U g (h : G.obj.obj U) ↦ mul_smul g h (s.val U)⟩
  left_inv f := by
    ext U (g : G.obj.obj U)
    exact ((congrArg (f.hom.hom.app U) (mul_one g).symm).trans
      (f.map_smul U g (1 : G.obj.obj U))).symm
  right_inv s := by
    ext U
    exact one_smul _ _

@[simp]
lemma trivialHomEquiv_apply_coe (P : Torsor G) (f : trivial G ⟶ P) (U : Cᵒᵖ) :
    (trivialHomEquiv P f).val U = f.hom.hom.app U (1 : G.obj.obj U) := by
  rfl

@[simp]
lemma trivialHomEquiv_symm_apply_hom_app (P : Torsor G) (s : P.sheaf.obj.sections) (U : Cᵒᵖ)
    (g : G.obj.obj U) :
    ((trivialHomEquiv P).symm s).hom.hom.app U g = g • s.val U := by
  rfl

/-- Morphisms from the trivial torsor to `P` correspond to the sections of `P` over a terminal
object `T`: this is `trivialHomEquiv`, since a section over `T` is a global section. -/
noncomputable def trivialHomEquivOfIsTerminal (P : Torsor G) {T : C} (hT : IsTerminal T) :
    (trivial G ⟶ P) ≃ P.sheaf.obj.obj (op T) :=
  (trivialHomEquiv P).trans (Types.isLimitEquivSections
    (limitOfDiagramInitial (initialOpOfTerminal hT) P.sheaf.obj)).symm

/-- The section over a terminal object `T` given by a morphism `f` out of the trivial torsor is the
image under `f` of the unit section. -/
@[simp]
lemma trivialHomEquivOfIsTerminal_apply (P : Torsor G) {T : C} (hT : IsTerminal T)
    (f : trivial G ⟶ P) :
    trivialHomEquivOfIsTerminal P hT f = f.hom.hom.app (op T) (1 : G.obj.obj (op T)) :=
  (Equiv.symm_apply_eq (Types.isLimitEquivSections
    (limitOfDiagramInitial (initialOpOfTerminal hT) P.sheaf.obj))).2 (Subtype.ext
      (funext fun U : Cᵒᵖ ↦ ((trivialHomEquiv P f).property (hT.from U.unop).op).symm))

/-- The morphism out of the trivial torsor given by a section `s` over a terminal object `T` sends a
section `g` over `U` to `g • s|_U`. -/
@[simp]
lemma trivialHomEquivOfIsTerminal_symm_apply_hom_hom_app (P : Torsor G) {T : C} (hT : IsTerminal T)
    (s : P.sheaf.obj.obj (op T)) (U : Cᵒᵖ) (g : G.obj.obj U) :
    ((trivialHomEquivOfIsTerminal P hT).symm s).hom.hom.app U g =
      g • P.sheaf.obj.map (hT.from U.unop).op s :=
  (rfl)

variable (G) in
/-- The endomorphisms of the trivial torsor, with the multiplication `φ * ψ = ψ ≫ φ`, are the
compatible families `s` of sections of `G`, acting by right multiplication with `s⁻¹`. -/
def trivialEndEquiv : End (trivial G) ≃* (G.obj ⋙ forget GrpCat).sections where
  toEquiv := End.homEquiv.trans ((trivialHomEquiv (trivial G)).trans
    (Equiv.inv (G.obj ⋙ forget GrpCat).sections))
  map_mul' φ ψ := by
    ext U
    -- The value over `U` of the family of `φ` is the inverse of the image of the unit section.
    let a (χ : End (trivial G)) : G.obj.obj U := χ.asHom.hom.hom.app U (1 : G.obj.obj U)
    have h : a (φ * ψ) = a ψ * a φ :=
      (congrArg (φ.asHom.hom.hom.app U) (mul_one (a ψ)).symm).trans
        (φ.asHom.map_smul U (a ψ) (1 : G.obj.obj U))
    exact (congrArg (·⁻¹) h).trans (mul_inv_rev _ _)

/-- The value over `U` of the family of sections given by an endomorphism `φ` of the trivial torsor
is the inverse of the image under `φ` of the unit section. -/
lemma trivialEndEquiv_apply_val (φ : End (trivial G)) (U : Cᵒᵖ) :
    (trivialEndEquiv G φ).val U =
      (show G.obj.obj U from φ.asHom.hom.hom.app U (1 : G.obj.obj U))⁻¹ :=
  (rfl)

/-- The endomorphism of the trivial torsor given by a compatible family `s` of sections of `G` is
the right multiplication by `s⁻¹`. -/
@[simp]
lemma trivialEndEquiv_symm_apply_asHom_hom_hom_app (s : (G.obj ⋙ forget GrpCat).sections)
    (U : Cᵒᵖ) (p : G.obj.obj U) :
    ((trivialEndEquiv G).symm s).asHom.hom.hom.app U p =
      p * (show G.obj.obj U from s.val U)⁻¹ :=
  (rfl)

/-- A torsor is isomorphic to the trivial torsor exactly when it has a global section. -/
lemma nonempty_trivial_iso_iff (P : Torsor G) :
    Nonempty (trivial G ≅ P) ↔ P.sheaf.obj.sections.Nonempty :=
  ⟨fun ⟨e⟩ ↦ ⟨_, (trivialHomEquiv P e.hom).property⟩,
    fun ⟨s, hs⟩ ↦ ⟨asIso ((trivialHomEquiv P).symm ⟨s, hs⟩)⟩⟩

/-- A torsor with a section over a terminal object is isomorphic to the trivial torsor. -/
lemma nonempty_trivial_iso_of_isTerminal_of_section (P : Torsor G) {T : C} (hT : IsTerminal T)
    (p : P.sheaf.obj.obj (op T)) : Nonempty (trivial G ≅ P) :=
  P.nonempty_trivial_iso_iff.mpr
    (P.sheaf.obj.nonempty_sections_of_isInitial (initialOpOfTerminal hT) p)

/-- A section `s` of a `G`-torsor `P` along a functor `u : D ⥤ C`, that is a family of sections
`s d` of `P` over `u d` compatible with restriction, identifies `u.op ⋙ G` with `u.op ⋙ P`: a
section `g` of `G` over `u d` goes to `g • s d`. For `u` the forgetful functor from a slice
category, this says that a torsor with a section over an object is trivial over that object. -/
noncomputable def isoOfSection {D : Type*} [Category D] (P : Torsor G) (u : D ⥤ C)
    (s : ∀ d : D, P.sheaf.obj.obj (op (u.obj d)))
    (hs : ∀ ⦃d d' : D⦄ (f : d ⟶ d'), P.sheaf.obj.map (u.map f).op (s d') = s d) :
    u.op ⋙ G.obj ⋙ forget GrpCat ≅ u.op ⋙ P.sheaf.obj :=
  NatIso.ofComponents
    (fun d ↦ (Equiv.ofBijective (fun g : G.obj.obj (op (u.obj d.unop)) ↦ g • s d.unop)
      ⟨P.smul_left_injective _, fun q ↦ MulAction.exists_smul_eq _ _ q⟩).toIso)
    fun {d d'} f ↦ by
      ext (g : G.obj.obj (op (u.obj d.unop)))
      exact ((P.map_smul _ g (s d.unop)).trans (congrArg _ (hs f.unop))).symm

/-- The isomorphism `isoOfSection` acts on the section `s d`. -/
lemma isoOfSection_hom_app_apply {D : Type*} [Category D] (P : Torsor G) (u : D ⥤ C)
    (s : ∀ d : D, P.sheaf.obj.obj (op (u.obj d)))
    (hs : ∀ ⦃d d' : D⦄ (f : d ⟶ d'), P.sheaf.obj.map (u.map f).op (s d') = s d) (d : Dᵒᵖ)
    (g : G.obj.obj (op (u.obj d.unop))) :
    (P.isoOfSection u s hs).hom.app d g = g • s d.unop :=
  (rfl)

/-- If every group of sections of `G` is trivial, every `G`-torsor has a global section: its
sections are subsingletons, and the local sections glue. -/
lemma nonempty_sections_of_subsingleton (P : Torsor G) [∀ U, Subsingleton (G.obj.obj U)] :
    P.sheaf.obj.sections.Nonempty := by
  have (U : Cᵒᵖ) : Subsingleton (P.sheaf.obj.obj U) := ⟨fun p q ↦ by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (G.obj.obj U) p q
    rw [Subsingleton.elim g 1, one_smul]⟩
  obtain ⟨s, -, -⟩ := Presheaf.FamilyOfElementsOnObjects.IsCompatible.existsUnique_section
    (x := fun i : {U : C // Nonempty (P.sheaf.obj.obj (op U))} ↦ i.property.some)
    (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) P.coversTop P.sheaf.property
  exact ⟨s.val, s.property⟩

/-- If `T` is a terminal object over which every covering sieve contains the identity, as for
the whole space of a local scheme in its small Zariski site, every `G`-torsor has a global
section: some object over which it has a section receives a map from `T`. -/
lemma nonempty_sections_of_isTerminal_of_id_mem (P : Torsor G) {T : C} (hT : IsTerminal T)
    (hJ : ∀ S ∈ J T, S (𝟙 T)) : P.sheaf.obj.sections.Nonempty := by
  obtain ⟨⟨i, ⟨p⟩⟩, ⟨f⟩⟩ := hJ _ (P.coversTop T)
  exact P.sheaf.obj.nonempty_sections_of_isInitial (initialOpOfTerminal hT) (P.sheaf.obj.map f.op p)

/-- **Sections of a sheaf can be compared where a torsor has a section.** Two sections `y` and `z`
of a sheaf of sets over `U` are equal as soon as their restrictions along every `f : U ⟶ V` such
that the torsor `P` has a section over `V` are equal, because these `V` cover `U`. -/
lemma eq_of_forall_map_eq (P : Torsor G) {F : Sheaf J (Type*)} {U : Cᵒᵖ} {y z : F.obj.obj U}
    (h : ∀ (V : Cᵒᵖ) (f : U ⟶ V), P.sheaf.obj.obj V → F.obj.map f y = F.obj.map f z) : y = z :=
  P.coversTop.ext_of_sheaf (U := U.unop) F fun V f i b ↦
    h (op V) f.op (P.sheaf.obj.map b.op i.property.some)

section DescOfSMulInvariant

variable (P : Torsor G) {X Y : Sheaf J (Type w)} (u : P.sheaf ⊗ X ⟶ Y)
  (hu : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U) (x : X.obj.obj U),
    u.hom.app U (g • p, x) = u.hom.app U (p, x))

include hu in
/-- The values `u (p, x)` for local sections `p` of `P` glue to a section over `U`. -/
private lemma exists_forall_map_eq {U : Cᵒᵖ} (x : X.obj.obj U) :
    ∃ y : Y.obj.obj U, ∀ (V : Cᵒᵖ) (f : U ⟶ V) (p : P.sheaf.obj.obj V),
      Y.obj.map f y = u.hom.app V (p, X.obj.map f x) := by
  have key {V : Cᵒᵖ} (p p' : P.sheaf.obj.obj V) (x : X.obj.obj V) :
      u.hom.app V (p, x) = u.hom.app V (p', x) := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (G.obj.obj V) p' p
    exact hu V g p' x
  have map_u {V W : Cᵒᵖ} (f : V ⟶ W) (p : P.sheaf.obj.obj V) (x : X.obj.obj V) :
      Y.obj.map f (u.hom.app V (p, x)) = u.hom.app W (P.sheaf.obj.map f p, X.obj.map f x) := by
    rw [← NatTrans.naturality_apply, tensorObj_map_apply]
  have hS {V : C} {f : V ⟶ U.unop} (hf : (Sieve.ofObjects
      (fun X : {X : C // Nonempty (P.sheaf.obj.obj (op X))} ↦ X.val) U.unop).arrows f) :
      Nonempty (P.sheaf.obj.obj (op V)) :=
    let ⟨i, ⟨b⟩⟩ := hf
    ⟨P.sheaf.obj.map b.op i.property.some⟩
  obtain ⟨y, hy, -⟩ := (isSheaf_iff_isSheaf_of_type J _).1 Y.property _ (P.coversTop U.unop)
    (fun V f hf ↦ u.hom.app (op V) ((hS hf).some, X.obj.map f.op x)) <| by
      intro V V' W a b f f' hf hf' h
      rw [map_u, map_u, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]
      exact key _ _ _
  refine ⟨y, fun V f p ↦ (hy f.unop ⟨⟨V.unop, ⟨p⟩⟩, ⟨𝟙 _⟩⟩).trans (key _ _ _)⟩

/-- A morphism `u : P × X ⟶ Y` of sheaves of sets which is invariant under the action of `G` on the
torsor `P` descends to a morphism `X ⟶ Y`, with value `u (p, x)` at `x` for every section `p` of
`P` (`descOfSMulInvariant_hom_app`). -/
noncomputable def descOfSMulInvariant : X ⟶ Y :=
  ObjectProperty.homMk
    { app U := ↾fun x ↦ (P.exists_forall_map_eq u hu x).choose
      naturality U V f := by
        ext x
        refine P.eq_of_forall_map_eq fun W a p ↦ ?_
        have h := (P.exists_forall_map_eq u hu x).choose_spec _ (f ≫ a) p
        rw [Functor.map_comp_apply, Functor.map_comp_apply] at h
        exact ((P.exists_forall_map_eq u hu (X.obj.map f x)).choose_spec _ a p).trans h.symm }

/-- The morphism induced by a `G`-invariant `u : P × X ⟶ Y` takes the value `u (p, x)` at `x`, for
every section `p` of `P`. -/
lemma descOfSMulInvariant_hom_app {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (x : X.obj.obj U) :
    (P.descOfSMulInvariant u hu).hom.app U x = u.hom.app U (p, x) := by
  have h := (P.exists_forall_map_eq u hu x).choose_spec U (𝟙 U) p
  rwa [Functor.map_id_apply, Functor.map_id_apply] at h

/-- The morphism induced by a `G`-invariant `u : P × X ⟶ Y` is the only one that takes the value
`u (p, x)` at `x` for every section `p` of `P`. -/
lemma eq_descOfSMulInvariant (f : X ⟶ Y)
    (hf : ∀ (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) (x : X.obj.obj U),
      f.hom.app U x = u.hom.app U (p, x)) : f = P.descOfSMulInvariant u hu := by
  ext U x
  refine P.eq_of_forall_map_eq fun V a p ↦ ?_
  rw [TypeCat.Fun.toFun_apply, TypeCat.Fun.toFun_apply, ← NatTrans.naturality_apply,
    ← NatTrans.naturality_apply, hf _ p, descOfSMulInvariant_hom_app _ _ _ p]

end DescOfSMulInvariant

/-- A `G`-invariant morphism from a torsor `P` to a sheaf of sets `F` is constant: its values
are those of a global section of `F`. -/
lemma exists_sections_eq_of_smul_invariant (P : Torsor G) {F : Sheaf J (Type w)}
    (f : P.sheaf ⟶ F) (hf : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U),
      f.hom.app U (g • p) = f.hom.app U p) :
    ∃ s : F.obj.sections, ∀ (U : Cᵒᵖ) (p : P.sheaf.obj.obj U), f.hom.app U p = s.val U := by
  -- `f` descends to a morphism from the terminal sheaf, whose value at the point is `s`. The value
  -- of `u` at a pair `(p, x)` is `f p`, by definition of the first projection.
  let u : P.sheaf ⊗ Sheaf.terminal J Types.isTerminalPUnit ⟶ F :=
    CartesianMonoidalCategory.fst _ _ ≫ f
  have hu (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U) (x : PUnit) :
      u.hom.app U (g • p, x) = u.hom.app U (p, x) := hf U g p
  let k := P.descOfSMulInvariant u hu
  exact ⟨⟨fun U ↦ k.hom.app U PUnit.unit, fun a ↦
      (NatTrans.naturality_apply k.hom a PUnit.unit).symm⟩,
    fun U p ↦ (P.descOfSMulInvariant_hom_app u hu p PUnit.unit).symm⟩

/-- A morphism of sheaves of sets which is bijective on sections over every object over which a
`G`-torsor `P` has a section is an isomorphism, because these objects cover the site. -/
lemma isIso_of_bijective_app (P : Torsor G) {F F' : Sheaf J (Type w)} (f : F ⟶ F')
    (hf : ∀ U : C, Nonempty (P.sheaf.obj.obj (op U)) → Function.Bijective (f.hom.app (op U))) :
    IsIso f :=
  Sheaf.isIso_of_coversTop P.coversTop fun i ↦ by
    rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
    rintro ⟨V⟩
    exact (isIso_iff_bijective _).2 (hf V.left ⟨P.sheaf.obj.map V.hom.op i.property.some⟩)

/-- Two morphisms of `G`-torsors are equal as soon as they agree on one section over each object
of a covering family. -/
lemma hom_ext_of_coversTop {P Q : Torsor G} {f g : P ⟶ Q} {I : Type*} {Y : I → C}
    (hY : J.CoversTop Y) (p : ∀ i, P.sheaf.obj.obj (op (Y i)))
    (h : ∀ i, f.hom.hom.app _ (p i) = g.hom.hom.app _ (p i)) : f = g := by
  have key {V : C} (i : I) (a : V ⟶ Y i) (x : P.sheaf.obj.obj (op V)) :
      f.hom.hom.app _ x = g.hom.hom.app _ x := by
    obtain ⟨b, rfl⟩ :=
      MulAction.exists_smul_eq (G.obj.obj (op V)) (P.sheaf.obj.map a.op (p i)) x
    rw [f.map_smul, g.map_smul, NatTrans.naturality_apply f.hom.hom,
      NatTrans.naturality_apply g.hom.hom, h]
  ext U x
  exact hY.ext_of_sheaf Q.sheaf fun V a i b ↦
    ((NatTrans.naturality_apply f.hom.hom a.op x).symm.trans (key i b _)).trans
      (NatTrans.naturality_apply g.hom.hom a.op x)

section Glue

variable {I : Type*} {Y : I → C}

variable (p : ∀ i, P.sheaf.obj.obj (op (Y i))) (q : ∀ i, Q.sheaf.obj.obj (op (Y i)))

/-- The section `(x / p_i) • q_i` of `Q` over `V`, for a section `x` of `P` over `V` and a map
`b : V ⟶ Y i`, with `p_i` and `q_i` restricted along `b`. -/
private noncomputable def glueValue {V : C} (x : P.sheaf.obj.obj (op V)) {i : I} (b : V ⟶ Y i) :
    Q.sheaf.obj.obj (op V) :=
  P.sdiv x (P.sheaf.obj.map b.op (p i)) • Q.sheaf.obj.map b.op (q i)

/-- The family of the values `glueValue` over the sieve generated by the `Y i`. -/
private noncomputable def glueFamily {U : C} (x : P.sheaf.obj.obj (op U)) :
    Presieve.FamilyOfElements Q.sheaf.obj (Sieve.ofObjects Y U).arrows :=
  fun _ g hg ↦ glueValue p q (P.sheaf.obj.map g.op x) hg.choose_spec.some

variable {p q}
  (h : ∀ ⦃Z : C⦄ ⦃i j : I⦄ (a : Z ⟶ Y i) (b : Z ⟶ Y j),
    P.sdiv (P.sheaf.obj.map a.op (p i)) (P.sheaf.obj.map b.op (p j)) =
      Q.sdiv (Q.sheaf.obj.map a.op (q i)) (Q.sheaf.obj.map b.op (q j)))

include h in
private lemma glueValue_eq {V : C} (x : P.sheaf.obj.obj (op V)) {i j : I} (b : V ⟶ Y i)
    (b' : V ⟶ Y j) : glueValue p q x b = glueValue p q x b' := by
  rw [glueValue, glueValue, ← P.sdiv_mul_sdiv_cancel x (P.sheaf.obj.map b'.op (p j)), h b' b,
    mul_smul, Q.sdiv_smul]

private lemma map_glueValue {V W : C} (g : W ⟶ V) (x : P.sheaf.obj.obj (op V)) {i : I}
    (b : V ⟶ Y i) :
    Q.sheaf.obj.map g.op (glueValue p q x b) =
      glueValue p q (P.sheaf.obj.map g.op x) (g ≫ b) := by
  simp only [glueValue, Q.map_smul, P.map_sdiv, op_comp, Functor.map_comp_apply]

include h in
private lemma glueFamily_apply {U V : C} (x : P.sheaf.obj.obj (op U)) (g : V ⟶ U) {i : I}
    (b : V ⟶ Y i) :
    glueFamily p q x g ⟨i, ⟨b⟩⟩ = glueValue p q (P.sheaf.obj.map g.op x) b :=
  glueValue_eq h _ _ _

include h in
private lemma compatible_glueFamily {U : C} (x : P.sheaf.obj.obj (op U)) :
    (glueFamily p q x).Compatible := by
  intro V₁ V₂ W g₁ g₂ f₁ f₂ ⟨i₁, ⟨b₁⟩⟩ ⟨i₂, ⟨b₂⟩⟩ hfg
  rw [glueFamily_apply h x f₁ b₁, glueFamily_apply h x f₂ b₂, map_glueValue, map_glueValue,
    glueValue_eq h _ (g₁ ≫ b₁) (g₂ ≫ b₂), ← Functor.map_comp_apply, ← Functor.map_comp_apply,
    ← op_comp, ← op_comp, hfg]

variable {K : GrothendieckTopology C} (hQ : Presheaf.IsSheaf K Q.sheaf.obj) (hY : K.CoversTop Y)

/-- The section of `Q` over `U` glued from the values `glueValue` of a section `x` of `P`. -/
private noncomputable def glueApp {U : C} (x : P.sheaf.obj.obj (op U)) : Q.sheaf.obj.obj (op U) :=
  ((isSheaf_iff_isSheaf_of_type K _).1 hQ _ (hY U)).amalgamate _
    (compatible_glueFamily h x)

include h in
private lemma map_glueApp {U V : C} (x : P.sheaf.obj.obj (op U)) (g : V ⟶ U) {i : I}
    (b : V ⟶ Y i) :
    Q.sheaf.obj.map g.op (glueApp h hQ hY x) = glueValue p q (P.sheaf.obj.map g.op x) b :=
  (Presieve.IsSheafFor.valid_glue _ _ g ⟨i, ⟨b⟩⟩).trans (glueFamily_apply h x g b)

private lemma map_glueApp_map {U U' : C} (f : U' ⟶ U) (x : P.sheaf.obj.obj (op U)) :
    Q.sheaf.obj.map f.op (glueApp h hQ hY x) = glueApp h hQ hY (P.sheaf.obj.map f.op x) :=
  hY.ext_of_sheaf ⟨Q.sheaf.obj, hQ⟩ fun _ g _ b ↦ by
    rw [← Functor.map_comp_apply, ← op_comp, map_glueApp h hQ hY x _ b, map_glueApp h hQ hY _ g b,
      ← Functor.map_comp_apply, ← op_comp]

private lemma glueApp_smul {U : C} (g : G.obj.obj (op U)) (x : P.sheaf.obj.obj (op U)) :
    glueApp h hQ hY (g • x) = g • glueApp h hQ hY x :=
  hY.ext_of_sheaf ⟨Q.sheaf.obj, hQ⟩ fun _ k _ b ↦ by
    rw [map_glueApp h hQ hY _ k b, Q.map_smul, map_glueApp h hQ hY x k b, P.map_smul, glueValue,
      glueValue, P.smul_sdiv_assoc, mul_smul]

private lemma glueApp_apply (i : I) : glueApp h hQ hY (p i) = q i :=
  hY.ext_of_sheaf ⟨Q.sheaf.obj, hQ⟩ fun _ g _ b ↦ by
    rw [map_glueApp h hQ hY _ g b, glueValue, h g b, Q.sdiv_smul]

end Glue

/-- **Torsors with matching transition functions are isomorphic.** Let `p i` and `q i` be
sections over a covering family `Y i` of two `G`-torsors `P` and `Q` whose differences agree:
`p i / p j = q i / q j` after restriction to every object `Z` mapping to `Y i` and `Y j`. Then
there is a morphism of torsors `P ⟶ Q`, necessarily an isomorphism (`isIso_hom`), sending each
`p i` to `q i`. The family `Y` may be a covering for any topology `K` for which `Q` is a sheaf;
for `K = J` take `hQ` to be `Q.sheaf.property`. -/
theorem exists_hom_app_eq_of_sdiv_eq {K : GrothendieckTopology C}
    (hQ : Presheaf.IsSheaf K Q.sheaf.obj) {I : Type*} {Y : I → C} (hY : K.CoversTop Y)
    (p : ∀ i, P.sheaf.obj.obj (op (Y i))) (q : ∀ i, Q.sheaf.obj.obj (op (Y i)))
    (h : ∀ ⦃Z : C⦄ ⦃i j : I⦄ (a : Z ⟶ Y i) (b : Z ⟶ Y j),
      P.sdiv (P.sheaf.obj.map a.op (p i)) (P.sheaf.obj.map b.op (p j)) =
        Q.sdiv (Q.sheaf.obj.map a.op (q i)) (Q.sheaf.obj.map b.op (q j))) :
    ∃ f : P ⟶ Q, ∀ i, f.hom.hom.app (op (Y i)) (p i) = q i :=
  ⟨{ hom := ObjectProperty.homMk
      { app U := ↾(glueApp h hQ hY (U := U.unop))
        naturality U U' f := by
          ext x
          exact (map_glueApp_map h hQ hY f.unop x).symm }
     map_smul U g x := glueApp_smul h hQ hY g x },
    glueApp_apply h hQ hY⟩

section prod

variable {G H : Sheaf J GrpCat.{w}}

/-- The product `P × Q` of a `G`-torsor `P` and an `H`-torsor `Q`, a torsor under the product
`G × H` of sheaves of groups acting componentwise.

The body is exposed because the sections of `P × Q` are, by definition, the pairs of sections of
`P` and of `Q`; statements about it apply the action to such pairs. Use `prod_sheaf` and
`prod_smul` rather than unfolding it. -/
@[expose] def prod (P : Torsor G) (Q : Torsor H) : Torsor (G ⊗ H) where
  sheaf := P.sheaf ⊗ Q.sheaf
  mulAction U :=
    { smul g x := (g.1 • x.1, g.2 • x.2)
      one_smul x := Prod.ext (one_smul _ x.1) (one_smul _ x.2)
      mul_smul g g' x := Prod.ext (mul_smul g.1 g'.1 x.1) (mul_smul g.2 g'.2 x.2) }
  map_smul U V f g x := Prod.ext (P.map_smul f g.1 x.1) (Q.map_smul f g.2 x.2)
  coversTop X := J.superset_covering (by
      rintro W a ⟨⟨⟨V, ⟨p⟩⟩, ⟨b⟩⟩, ⟨⟨V', ⟨q⟩⟩, ⟨b'⟩⟩⟩
      exact ⟨⟨W, ⟨(P.sheaf.obj.map b.op p, Q.sheaf.obj.map b'.op q)⟩⟩, ⟨𝟙 W⟩⟩)
    (J.intersection_covering (P.coversTop X) (Q.coversTop X))
  bijective U :=
    ((Equiv.prodProdProdComm _ _ _ _).trans
      (((Equiv.ofBijective _ (P.bijective U)).prodCongr
        (Equiv.ofBijective _ (Q.bijective U))).trans
          (Equiv.prodProdProdComm _ _ _ _))).bijective

variable (P : Torsor G) (Q : Torsor H)

/-- The underlying sheaf of the product torsor is the product of the underlying sheaves. -/
lemma prod_sheaf : (P.prod Q).sheaf = P.sheaf ⊗ Q.sheaf :=
  (rfl)

/-- `G × H` acts componentwise on the product torsor. -/
@[simp]
lemma prod_smul {U : Cᵒᵖ} (g : (G ⊗ H).obj.obj U) (x : (P.prod Q).sheaf.obj.obj U) :
    g • x = (g.1 • x.1, g.2 • x.2) :=
  (rfl)

end prod

end Torsor

variable (G : Sheaf J GrpCat.{w})

/-- The pointed set of isomorphism classes of `G`-torsors, the first cohomology of the sheaf of
groups `G` (Stacks, Section 21.4 (03AG)). -/
def NonabelianH1 : Type (max u v (w + 1)) :=
  _root_.Quotient (isIsomorphicSetoid (Torsor G))

namespace NonabelianH1

variable {G}

/-- The class of a `G`-torsor. -/
def mk (P : Torsor G) : NonabelianH1 G :=
  _root_.Quotient.mk _ P

/-- Torsor classes identify with the objects of the skeleton of the category of torsors.
This equivalence transfers algebraic structures without exposing the quotient representation. -/
def skeletonEquiv : NonabelianH1 G ≃ Skeleton (Torsor G) :=
  Equiv.refl _

/-- The skeleton equivalence sends a torsor class to its skeleton class. -/
@[simp]
lemma skeletonEquiv_mk (P : Torsor G) : skeletonEquiv (mk P) = toSkeleton P :=
  (rfl)

/-- The base point of `NonabelianH1 G` is the class of the trivial torsor. -/
instance : One (NonabelianH1 G) :=
  ⟨mk (Torsor.trivial G)⟩

lemma one_def : (1 : NonabelianH1 G) = mk (Torsor.trivial G) :=
  rfl

@[simp]
lemma mk_trivial : mk (Torsor.trivial G) = 1 :=
  rfl

lemma mk_surjective : Function.Surjective (mk : Torsor G → NonabelianH1 G) :=
  _root_.Quotient.mk_surjective

@[elab_as_elim]
lemma ind {motive : NonabelianH1 G → Prop} (h : ∀ P, motive (mk P)) (x : NonabelianH1 G) :
    motive x :=
  _root_.Quotient.ind h x

/-- Two torsors have the same class if and only if they are isomorphic. -/
lemma mk_eq_mk_iff {P Q : Torsor G} : mk P = mk Q ↔ Nonempty (P ≅ Q) :=
  _root_.Quotient.eq

lemma mk_eq_mk_of_hom {P Q : Torsor G} (f : P ⟶ Q) : mk P = mk Q :=
  mk_eq_mk_iff.2 ⟨asIso f⟩

/-- A function on torsors which is constant along morphisms of torsors descends to their
classes. -/
def lift {α : Sort*} (f : Torsor G → α) (hf : ∀ P Q : Torsor G, (P ⟶ Q) → f P = f Q) :
    NonabelianH1 G → α :=
  _root_.Quotient.lift f fun P Q ⟨e⟩ ↦ hf P Q e.hom

@[simp]
lemma lift_mk {α : Sort*} (f : Torsor G → α) (hf : ∀ P Q : Torsor G, (P ⟶ Q) → f P = f Q)
    (P : Torsor G) : lift f hf (mk P) = f P := by
  rfl

/-- A torsor is trivial if and only if it has a global section
(Stacks, Lemma 21.4.2 (03AI)). -/
lemma mk_eq_one_iff (P : Torsor G) : mk P = 1 ↔ P.sheaf.obj.sections.Nonempty := by
  rw [one_def, eq_comm, mk_eq_mk_iff]
  exact P.nonempty_trivial_iso_iff

/-- If every `G`-torsor has a global section, every `G`-torsor is trivial. -/
lemma subsingleton_of_forall_nonempty_sections
    (h : ∀ P : Torsor G, P.sheaf.obj.sections.Nonempty) : Subsingleton (NonabelianH1 G) where
  allEq x y := by
    induction x using ind with | h P => ?_
    induction y using ind with | h Q => ?_
    rw [(mk_eq_one_iff P).2 (h P), (mk_eq_one_iff Q).2 (h Q)]

/-- For a sheaf of trivial groups, every torsor is trivial. -/
instance [∀ U, Subsingleton (G.obj.obj U)] : Subsingleton (NonabelianH1 G) :=
  subsingleton_of_forall_nonempty_sections fun P ↦ P.nonempty_sections_of_subsingleton

/-- If `T` is a terminal object over which every covering sieve contains the identity, every
`G`-torsor is trivial. -/
lemma subsingleton_of_isTerminal_of_id_mem {T : C} (hT : IsTerminal T)
    (hJ : ∀ S ∈ J T, S (𝟙 T)) : Subsingleton (NonabelianH1 G) :=
  subsingleton_of_forall_nonempty_sections fun P ↦
    P.nonempty_sections_of_isTerminal_of_id_mem hT hJ

end NonabelianH1

end CategoryTheory.Sheaf
