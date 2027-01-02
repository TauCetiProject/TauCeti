/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasLimits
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
(`TauCeti.CategoryTheory.IsCategoricalQuotient.of_existsUnique_comp_eq`). Further properties of
categorical quotients, such as their uniqueness up to isomorphism, are those of colimit cocones.

## Main definitions

* `TauCeti.CategoryTheory.invariantCocone ρ q hq`: the cocone over the action `ρ` given by an
  invariant morphism.
* `TauCeti.CategoryTheory.IsCategoricalQuotient ρ q`: `q` is a categorical quotient of the action
  `ρ`.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.desc`: the factorisation of an invariant morphism.

## Main results

* `TauCeti.CategoryTheory.IsCategoricalQuotient.of_existsUnique_comp_eq`: an invariant morphism
  through which every invariant morphism factors uniquely is a categorical quotient.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.hom_ext`,
  `TauCeti.CategoryTheory.IsCategoricalQuotient.eq_desc`: a morphism out of the quotient is
  determined by its composite with the quotient morphism.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.comp_isIso`: a categorical quotient followed by an
  isomorphism is a categorical quotient.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.comp_iff_of_surjective`: restricting an action along
  a surjective homomorphism does not change its categorical quotients.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.isIso_of_forall_eq_one`: the categorical quotient by
  a trivial action is an isomorphism.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.of_isIso`: an isomorphism is a categorical quotient
  by a trivial action.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.of_map`: an invariant morphism is a categorical
  quotient if its image under a functor which reflects colimits, such as `Over S ⥤ C`, is one.
* `TauCeti.CategoryTheory.exists_isCategoricalQuotient`: categorical quotients exist in categories
  with colimits of shape `SingleObj G`.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.map`: a functor which preserves colimits preserves
  categorical quotients.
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
`G`-invariant and the cocone over the action which it gives is a colimit. Equivalently, `q` is
`G`-invariant and every `G`-invariant morphism out of `X` factors uniquely through it
(`of_existsUnique_comp_eq`, `desc`, `hom_ext`). -/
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

/-- An isomorphism is a categorical quotient by an action which is trivial. -/
theorem of_isIso [IsIso q] (hρ : ∀ g, ρ g = 1) : IsCategoricalQuotient ρ q :=
  .of_existsUnique_comp_eq (fun g ↦ by simp [hρ]) fun _ f _ ↦
    ⟨inv q ≫ f, by simp, fun _ hf' ↦ by simp [← hf']⟩

/-- The image under `F` of the cocone given by an invariant morphism `q` is a colimit exactly when
the cocone given by `F.map q`, for the induced action on `F.obj X`, is one. -/
private theorem nonempty_isColimit_mapCocone_iff {D : Type*} [Category* D] (F : C ⥤ D)
    (hq : ∀ g, (ρ g).asIso.hom ≫ q = q)
    (hq' : ∀ g, ((F.mapAut X).comp ρ g).asIso.hom ≫ F.map q = F.map q) :
    Nonempty (IsColimit (F.mapCocone (invariantCocone ρ q hq))) ↔
      Nonempty (IsColimit (invariantCocone ((F.mapAut X).comp ρ) (F.map q) hq')) :=
  let e : SingleObj.functor ((Aut.toEnd (X := X)).comp ρ) ⋙ F ≅
      SingleObj.functor ((Aut.toEnd (X := F.obj X)).comp ((F.mapAut X).comp ρ)) :=
    NatIso.ofComponents fun _ ↦ Iso.refl _
  -- the legs of the two cocones are both `F.map q`, by definition
  (IsColimit.equivOfNatIsoOfIso e (F.mapCocone (invariantCocone ρ q hq))
    (invariantCocone ((F.mapAut X).comp ρ) (F.map q) hq')
    (Cocone.ext (Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _))).nonempty_congr

/-- **A functor which reflects colimits reflects categorical quotients among invariant morphisms**:
if `q` is invariant and `F.map q` is a categorical quotient by the induced action on `F.obj X`, then
`q` is a categorical quotient. The invariance of `q` is a hypothesis; for faithful `F` it follows
from that of `F.map q`. For the functor `Over.forget S`, this says that an invariant morphism over
`S` is a categorical quotient among objects over `S` if it is one in `C`. -/
theorem of_map {D : Type*} [Category* D] (F : C ⥤ D) [ReflectsColimitsOfShape (SingleObj G) F]
    (hq : ∀ g, (ρ g).asIso.hom ≫ q = q)
    (h : IsCategoricalQuotient ((F.mapAut X).comp ρ) (F.map q)) : IsCategoricalQuotient ρ q where
  asIso_hom_comp := hq
  nonempty_isColimit := ((nonempty_isColimit_mapCocone_iff F hq h.asIso_hom_comp).2
    h.nonempty_isColimit).map fun hc ↦ isColimitOfReflects F hc

/-- **A functor which preserves colimits preserves categorical quotients**: if `q` is a categorical
quotient by `ρ`, then `F.map q` is one by the induced action on `F.obj X`. -/
theorem map {D : Type*} [Category* D] (F : C ⥤ D) [PreservesColimitsOfShape (SingleObj G) F]
    (h : IsCategoricalQuotient ρ q) : IsCategoricalQuotient ((F.mapAut X).comp ρ) (F.map q) where
  asIso_hom_comp g := by simp [← F.map_comp, h.asIso_hom_comp]
  nonempty_isColimit := (nonempty_isColimit_mapCocone_iff F h.asIso_hom_comp _).1
    (h.nonempty_isColimit.map fun hc ↦ isColimitOfPreserves F hc)

/-- Every action of `G` on an object of a category with colimits of shape `SingleObj G` has a
categorical quotient. -/
theorem _root_.TauCeti.CategoryTheory.exists_isCategoricalQuotient
    [HasColimitsOfShape (SingleObj G) C] (ρ : G →* Aut X) :
    ∃ (Y : C) (q : X ⟶ Y), IsCategoricalQuotient ρ q :=
  let F := SingleObj.functor ((Aut.toEnd (X := X)).comp ρ)
  ⟨colimit F, colimit.ι F (SingleObj.star G), fun g ↦ by
    simpa [F] using colimit.w F (j := SingleObj.star G) (j' := SingleObj.star G) g,
    ⟨(colimit.isColimit F).ofIsoColimit <|
      Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _⟩⟩

section

variable (h : IsCategoricalQuotient ρ q)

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

/-- If `q` and `q ≫ e` are both categorical quotients by the same action, then `e` is an
isomorphism. -/
theorem isIso_of_comp {Z : C} {e : Y ⟶ Z} (h' : IsCategoricalQuotient ρ (q ≫ e)) : IsIso e :=
  ⟨h'.desc q h.asIso_hom_comp, h.hom_ext (by rw [← Category.assoc, comp_desc, Category.comp_id]),
    h'.hom_ext (by simp)⟩

/-- The categorical quotient by an action which is trivial is an isomorphism. -/
theorem isIso_of_forall_eq_one (hρ : ∀ g, ρ g = 1) : IsIso q := by
  have h₁ (g : G) : (ρ g).asIso.hom ≫ 𝟙 X = 𝟙 X := by simp [hρ]
  exact ⟨h.desc (𝟙 X) h₁, h.comp_desc _ _, h.hom_ext (by simp)⟩

end

/-- **Categorical quotients only depend on the image of the action.** If the action of `K` is the
restriction of the action `ρ` of `G` along a surjective homomorphism `K →* G`, then the categorical
quotients by `K` are those by `G`. -/
theorem comp_iff_of_surjective {K : Type*} [Monoid K] {f : K →* G} (hf : Function.Surjective f) :
    IsCategoricalQuotient (ρ.comp f) q ↔ IsCategoricalQuotient ρ q := by
  have key {Z : C} (k : X ⟶ Z) : (∀ a, (ρ.comp f a).asIso.hom ≫ k = k) ↔
      ∀ g, (ρ g).asIso.hom ≫ k = k :=
    (hf.forall (p := fun g ↦ (ρ g).asIso.hom ≫ k = k)).symm
  constructor <;> intro h
  · exact of_existsUnique_comp_eq ((key q).mp h.asIso_hom_comp) fun Z k hk ↦
      ⟨h.desc k ((key k).mpr hk), h.comp_desc _ _, fun _ ↦ h.eq_desc _⟩
  · exact of_existsUnique_comp_eq ((key q).mpr h.asIso_hom_comp) fun Z k hk ↦
      ⟨h.desc k ((key k).mp hk), h.comp_desc _ _, fun _ ↦ h.eq_desc _⟩

end IsCategoricalQuotient

end TauCeti.CategoryTheory
