/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.SingleObj

/-!
# Categorical quotients by group actions

Let a group `G` act on an object `X` of a category `C` by automorphisms, `ρ : G →* Aut X`. The
action is a functor `SingleObj G ⥤ C`, and a `G`-invariant morphism `q : X ⟶ Y` is the same as a
cocone over this functor (`TauCeti.CategoryTheory.invariantCocone`). The morphism `q` is a
*categorical quotient* of `X` by `G` when this cocone is a colimit
(`TauCeti.CategoryTheory.IsCategoricalQuotient`), that is, when every `G`-invariant morphism out of
`X` factors uniquely through `q`
(`TauCeti.CategoryTheory.IsCategoricalQuotient.of_existsUnique_comp_eq`). It is unique up to a
unique isomorphism compatible with the quotient morphisms
(`TauCeti.CategoryTheory.IsCategoricalQuotient.iso`).

## Main definitions

* `TauCeti.CategoryTheory.invariantCocone ρ q hq`: the cocone over the action `ρ` given by an
  invariant morphism.
* `TauCeti.CategoryTheory.IsCategoricalQuotient ρ q`: `q` is a categorical quotient of the action
  `ρ`.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.desc`: the factorisation of an invariant morphism.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.iso`: the isomorphism between two categorical
  quotients of the same action.

## Main results

* `TauCeti.CategoryTheory.IsCategoricalQuotient.of_existsUnique_comp_eq`: an invariant morphism
  through which every invariant morphism factors uniquely is a categorical quotient.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.hom_ext`,
  `TauCeti.CategoryTheory.IsCategoricalQuotient.eq_desc`: a morphism out of the quotient is
  determined by its composite with the quotient morphism.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.of_map`: a functor which reflects colimits, such as
  `Over S ⥤ C`, reflects categorical quotients.
-/

public section

open CategoryTheory Limits

universe v u w

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {G : Type w} [Monoid G] {X Y : C}

/-- The cocone over an action `ρ` of `G` on `X`, regarded as a functor `SingleObj G ⥤ C`, given by a
`G`-invariant morphism `q : X ⟶ Y`. -/
@[expose, simps]
def invariantCocone (ρ : G →* Aut X) (q : X ⟶ Y) (hq : ∀ g, (ρ g).asIso.hom ≫ q = q) :
    Cocone (SingleObj.functor ((Aut.toEnd (X := X)).comp ρ)) where
  pt := Y
  ι := SingleObj.natTrans q fun g ↦ by simpa using hq g

/-- A morphism `q : X ⟶ Y` is a **categorical quotient** of `X` by an action `ρ` of `G` when it is
`G`-invariant and the cocone over the action which it gives is a colimit. Equivalently, every
`G`-invariant morphism out of `X` factors uniquely through it (`of_existsUnique_comp_eq`, `desc`,
`hom_ext`). -/
structure IsCategoricalQuotient (ρ : G →* Aut X) (q : X ⟶ Y) : Prop where
  /-- The quotient morphism is invariant. -/
  asIso_hom_comp (g : G) : (ρ g).asIso.hom ≫ q = q
  /-- The quotient morphism is a colimit of the action. -/
  nonempty_isColimit : Nonempty (IsColimit (invariantCocone ρ q asIso_hom_comp))

namespace IsCategoricalQuotient

attribute [reassoc] asIso_hom_comp

variable {ρ : G →* Aut X} {q : X ⟶ Y}

/-- An invariant morphism through which every invariant morphism factors uniquely is a categorical
quotient. -/
theorem of_existsUnique_comp_eq (hq : ∀ g, (ρ g).asIso.hom ≫ q = q)
    (h : ∀ ⦃Z : C⦄ (f : X ⟶ Z), (∀ g, (ρ g).asIso.hom ≫ f = f) → ∃! f' : Y ⟶ Z, q ≫ f' = f) :
    IsCategoricalQuotient ρ q where
  asIso_hom_comp := hq
  nonempty_isColimit := ⟨.ofExistsUnique fun s ↦ by
    obtain ⟨f', hf', huniq⟩ := h (s.ι.app (SingleObj.star G)) fun g ↦ by
      simpa using s.w (j := SingleObj.star G) (j' := SingleObj.star G) g
    exact ⟨f', fun _ ↦ hf', fun f'' hf'' ↦ huniq f'' (hf'' (SingleObj.star G))⟩⟩

/-- **A functor which reflects colimits reflects categorical quotients.** For the functor
`Over.forget S`, this says that an invariant morphism over `S` is a categorical quotient among
objects over `S` if it is one in `C`. -/
theorem of_map {D : Type*} [Category* D] (F : C ⥤ D) [ReflectsColimitsOfShape (SingleObj G) F]
    (hq : ∀ g, (ρ g).asIso.hom ≫ q = q)
    (h : IsCategoricalQuotient ((F.mapAut X).comp ρ) (F.map q)) : IsCategoricalQuotient ρ q where
  asIso_hom_comp := hq
  nonempty_isColimit := by
    let e : SingleObj.functor ((Aut.toEnd (X := X)).comp ρ) ⋙ F ≅
        SingleObj.functor ((Aut.toEnd (X := F.obj X)).comp ((F.mapAut X).comp ρ)) :=
      NatIso.ofComponents fun _ ↦ Iso.refl _
    -- the legs of the two cocones are both `F.map q`, by definition
    exact ⟨isColimitOfReflects F <| ((IsColimit.precomposeHomEquiv e _).symm
      h.nonempty_isColimit.some).ofIsoColimit <|
      Cocone.ext (Iso.refl _) fun _ ↦ (Category.comp_id _).trans (Category.id_comp _)⟩

variable (h : IsCategoricalQuotient ρ q)

section

include h

/-- Morphisms out of a categorical quotient are equal when their composites with the quotient
morphism are. -/
theorem hom_ext {Z : C} {a b : Y ⟶ Z} (hab : q ≫ a = q ≫ b) : a = b :=
  h.nonempty_isColimit.some.hom_ext fun _ ↦ hab

/-- The factorisation of an invariant morphism through a categorical quotient. -/
noncomputable def desc {Z : C} (f : X ⟶ Z) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) : Y ⟶ Z :=
  h.nonempty_isColimit.some.desc (invariantCocone ρ f hf)

/-- The factorisation of an invariant morphism composes with the quotient to that morphism. -/
@[reassoc (attr := simp)]
theorem comp_desc {Z : C} (f : X ⟶ Z) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) :
    q ≫ h.desc f hf = f :=
  h.nonempty_isColimit.some.fac (invariantCocone ρ f hf) (SingleObj.star G)

/-- A morphism through which an invariant morphism factors is its factorisation `desc`. -/
theorem eq_desc {Z : C} {f : X ⟶ Z} (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) {f' : Y ⟶ Z}
    (hf' : q ≫ f' = f) : f' = h.desc f hf :=
  h.hom_ext (hf'.trans (h.comp_desc f hf).symm)

/-- A categorical quotient followed by an isomorphism is a categorical quotient. -/
theorem comp_isIso {Z : C} (e : Y ⟶ Z) [IsIso e] : IsCategoricalQuotient ρ (q ≫ e) where
  asIso_hom_comp g := h.asIso_hom_comp_assoc g e
  nonempty_isColimit :=
    let i : Y ≅ Z := asIso e
    ⟨h.nonempty_isColimit.some.ofIsoColimit (Cocone.ext i)⟩

end

section Uniqueness

variable {Y' : C} {q' : X ⟶ Y'} (h' : IsCategoricalQuotient ρ q')

/-- **Uniqueness of categorical quotients**: the targets of two categorical quotients of the same
action are isomorphic, by the unique isomorphism compatible with the quotient morphisms
(`comp_iso_hom`). -/
noncomputable def iso : Y ≅ Y' :=
  h.nonempty_isColimit.some.coconePointUniqueUpToIso h'.nonempty_isColimit.some

/-- The first quotient morphism followed by the comparison isomorphism is the second. -/
@[reassoc (attr := simp)]
theorem comp_iso_hom : q ≫ (h.iso h').hom = q' :=
  h.nonempty_isColimit.some.comp_coconePointUniqueUpToIso_hom h'.nonempty_isColimit.some
    (SingleObj.star G)

/-- The second quotient morphism followed by the inverse of the comparison isomorphism is the
first. -/
@[reassoc (attr := simp)]
theorem comp_iso_inv : q' ≫ (h.iso h').inv = q :=
  h.nonempty_isColimit.some.comp_coconePointUniqueUpToIso_inv h'.nonempty_isColimit.some
    (SingleObj.star G)

end Uniqueness

end IsCategoricalQuotient

end TauCeti.CategoryTheory
