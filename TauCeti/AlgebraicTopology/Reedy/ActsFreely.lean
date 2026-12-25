/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Reedy.Basic
public import TauCeti.CategoryTheory.MorphismProperty.Composition

/-!
# Free actions of automorphisms on the two classes of a Reedy category

A Reedy category whose objects may have automorphisms comes with a class `W₁` of degree-decreasing
maps and a class `W₂` of degree-increasing maps. It is *dualizable* when the automorphisms of the
target act freely on the maps of `W₁` and the automorphisms of the source act freely on the maps of
`W₂`. This file defines the two conditions, for an arbitrary class of morphisms, and shows that
they are exchanged by passing to the opposite category, that they hold in a strict Reedy category,
and that each makes the isomorphism comparing two factorizations of a morphism unique.

Epimorphisms satisfy the first condition and monomorphisms the second. This covers the simplex
category and the category of finite sets, where the degree-decreasing maps are the surjections and
the degree-increasing maps the injections.

## Main definitions

* `CategoryTheory.MorphismProperty.ActsFreelyOnDecreasing`: the condition `(D←)`, that `f ≫ θ = f`
  implies `θ = 𝟙` for `f` in the class and `θ` an automorphism of its target.
* `CategoryTheory.MorphismProperty.ActsFreelyOnIncreasing`: the condition `(D→)`, that `θ ≫ f = f`
  implies `θ = 𝟙` for `f` in the class and `θ` an automorphism of its source.

## Main results

* `CategoryTheory.MorphismProperty.actsFreelyOnIncreasing_op_iff` and
  `CategoryTheory.MorphismProperty.actsFreelyOnDecreasing_op_iff`: a class satisfies one condition
  exactly when its opposite satisfies the other.
* `HomotopicalAlgebra.ReedyStructure.actsFreelyOnDecreasing` and
  `HomotopicalAlgebra.ReedyStructure.actsFreelyOnIncreasing`: a strict Reedy category satisfies
  both conditions.
* `CategoryTheory.MorphismProperty.ActsFreelyOnDecreasing.mapFactorizationData_iso_unique` and
  `CategoryTheory.MorphismProperty.ActsFreelyOnIncreasing.mapFactorizationData_iso_unique`: the
  isomorphism comparing two factorizations is unique.

## Implementation notes

The conditions concern a single class of morphisms and no degree function, so they are predicates
on `MorphismProperty C`, in its namespace. The results about Mathlib's strict Reedy structures are
in the namespace `HomotopicalAlgebra.ReedyStructure`.

## References

* E. Riehl, *Inductive presentations of generalized Reedy categories*, Definition 8.2.
* C. Berger and I. Moerdijk, *On an extension of the notion of Reedy category*, Remark 1.2.
-/

public section

open CategoryTheory

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category* C] {W W' W₁ W₂ : MorphismProperty C}

/-- Automorphisms of the target act freely on the maps of `W`: if `f` is in `W` and `f ≫ θ = f`,
then `θ` is the identity. For the class of degree-decreasing maps of a Reedy category this is the
first half `(D←)` of dualizability. -/
def ActsFreelyOnDecreasing (W : MorphismProperty C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (θ : Y ≅ Y), W f → f ≫ θ.hom = f → θ = Iso.refl Y

lemma actsFreelyOnDecreasing_iff :
    W.ActsFreelyOnDecreasing ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (θ : Y ≅ Y), W f → f ≫ θ.hom = f → θ = Iso.refl Y :=
  (Iff.rfl)

/-- Automorphisms of the source act freely on the maps of `W`: if `f` is in `W` and `θ ≫ f = f`,
then `θ` is the identity. For the class of degree-increasing maps of a Reedy category this is the
second half `(D→)` of dualizability. -/
def ActsFreelyOnIncreasing (W : MorphismProperty C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (θ : X ≅ X), W f → θ.hom ≫ f = f → θ = Iso.refl X

lemma actsFreelyOnIncreasing_iff :
    W.ActsFreelyOnIncreasing ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (θ : X ≅ X), W f → θ.hom ≫ f = f → θ = Iso.refl X :=
  (Iff.rfl)

/-! ### Opposite classes -/

/-- The opposite of `W` satisfies `(D→)` exactly when `W` satisfies `(D←)`. -/
@[simp]
lemma actsFreelyOnIncreasing_op_iff :
    W.op.ActsFreelyOnIncreasing ↔ W.ActsFreelyOnDecreasing :=
  ⟨fun h _ _ f θ hf hθ ↦ congrArg Iso.unop (h f.op θ.op hf (Quiver.Hom.unop_inj hθ)),
    fun h _ _ f θ hf hθ ↦ congrArg Iso.op (h f.unop θ.unop hf (Quiver.Hom.op_inj hθ))⟩

/-- The opposite of `W` satisfies `(D←)` exactly when `W` satisfies `(D→)`. -/
@[simp]
lemma actsFreelyOnDecreasing_op_iff :
    W.op.ActsFreelyOnDecreasing ↔ W.ActsFreelyOnIncreasing :=
  ⟨fun h _ _ f θ hf hθ ↦ congrArg Iso.unop (h f.op θ.op hf (Quiver.Hom.unop_inj hθ)),
    fun h _ _ f θ hf hθ ↦ congrArg Iso.op (h f.unop θ.unop hf (Quiver.Hom.op_inj hθ))⟩

/-- For a class `W` in an opposite category, `W.unop` satisfies `(D→)` exactly when `W` satisfies
`(D←)`. -/
@[simp]
lemma actsFreelyOnIncreasing_unop_iff {W : MorphismProperty Cᵒᵖ} :
    W.unop.ActsFreelyOnIncreasing ↔ W.ActsFreelyOnDecreasing :=
  (actsFreelyOnDecreasing_op_iff (W := W.unop)).symm

/-- For a class `W` in an opposite category, `W.unop` satisfies `(D←)` exactly when `W` satisfies
`(D→)`. -/
@[simp]
lemma actsFreelyOnDecreasing_unop_iff {W : MorphismProperty Cᵒᵖ} :
    W.unop.ActsFreelyOnDecreasing ↔ W.ActsFreelyOnIncreasing :=
  (actsFreelyOnIncreasing_op_iff (W := W.unop)).symm

/-! ### Subclasses, epimorphisms and monomorphisms -/

/-- The condition `(D←)` passes to smaller classes. -/
lemma ActsFreelyOnDecreasing.of_le (hW : W'.ActsFreelyOnDecreasing) (h : W ≤ W') :
    W.ActsFreelyOnDecreasing :=
  fun _ _ f θ hf ↦ hW f θ (h f hf)

/-- The condition `(D→)` passes to smaller classes. -/
lemma ActsFreelyOnIncreasing.of_le (hW : W'.ActsFreelyOnIncreasing) (h : W ≤ W') :
    W.ActsFreelyOnIncreasing :=
  fun _ _ f θ hf ↦ hW f θ (h f hf)

variable (C) in
/-- The class of epimorphisms satisfies `(D←)`. -/
lemma actsFreelyOnDecreasing_epimorphisms : (epimorphisms C).ActsFreelyOnDecreasing :=
  fun _ _ f _ (_ : Epi f) h ↦ Iso.ext ((cancel_epi f).1 (h.trans (Category.comp_id f).symm))

variable (C) in
/-- The class of monomorphisms satisfies `(D→)`. -/
lemma actsFreelyOnIncreasing_monomorphisms : (monomorphisms C).ActsFreelyOnIncreasing :=
  fun _ _ f _ (_ : Mono f) h ↦ Iso.ext ((cancel_mono f).1 (h.trans (Category.id_comp f).symm))

/-! ### Categories with trivial automorphism groups -/

/-- If all target automorphisms are trivial, they act freely on every class. -/
lemma actsFreelyOnDecreasing_of_subsingleton_aut [∀ X : C, Subsingleton (X ≅ X)]
    (W : MorphismProperty C) : W.ActsFreelyOnDecreasing :=
  fun _ Y _ _ _ _ ↦ Subsingleton.elim (α := (Y ≅ Y)) _ _

/-- If all source automorphisms are trivial, they act freely on every class. -/
lemma actsFreelyOnIncreasing_of_subsingleton_aut [∀ X : C, Subsingleton (X ≅ X)]
    (W : MorphismProperty C) : W.ActsFreelyOnIncreasing :=
  fun X _ _ _ _ _ ↦ Subsingleton.elim (α := (X ≅ X)) _ _

/-! ### Uniqueness of comparison isomorphisms -/

/-- Under `(D←)`, an isomorphism out of the target of a map `f` of `W` is determined by its
composite with `f`. -/
lemma ActsFreelyOnDecreasing.iso_ext (hW : W.ActsFreelyOnDecreasing) {X Y Z : C} {f : X ⟶ Y}
    (hf : W f) {e e' : Y ≅ Z} (h : f ≫ e.hom = f ≫ e'.hom) : e = e' := by
  have := congrArg Iso.hom (hW f (e ≪≫ e'.symm) hf (by simp [reassoc_of% h]))
  ext
  simpa [Iso.comp_inv_eq] using this

/-- Under `(D→)`, an isomorphism into the source of a map `f` of `W` is determined by its
composite with `f`. -/
lemma ActsFreelyOnIncreasing.iso_ext (hW : W.ActsFreelyOnIncreasing) {X Y Z : C} {f : Y ⟶ Z}
    (hf : W f) {e e' : X ≅ Y} (h : e.hom ≫ f = e'.hom ≫ f) : e = e' := by
  have := congrArg Iso.hom (hW f (e.symm ≪≫ e') hf (by simp [← h]))
  ext
  simpa [Iso.inv_comp_eq, eq_comm] using this

/-- Under `(D←)` for `W₁`, the isomorphism comparing two factorizations of a morphism as a map of
`W₁` followed by a map of `W₂` is unique: it is determined by its compatibility with the first
maps. -/
lemma ActsFreelyOnDecreasing.mapFactorizationData_iso_unique (hW : W₁.ActsFreelyOnDecreasing)
    {X Y : C} {f : X ⟶ Y} {h h' : W₁.MapFactorizationData W₂ f} {e e' : h.Z ≅ h'.Z}
    (he : h.i ≫ e.hom = h'.i) (he' : h.i ≫ e'.hom = h'.i) : e = e' :=
  hW.iso_ext h.hi (he.trans he'.symm)

/-- Under `(D→)` for `W₂`, the isomorphism comparing two factorizations of a morphism as a map of
`W₁` followed by a map of `W₂` is unique: it is determined by its compatibility with the second
maps. -/
lemma ActsFreelyOnIncreasing.mapFactorizationData_iso_unique (hW : W₂.ActsFreelyOnIncreasing)
    {X Y : C} {f : X ⟶ Y} {h h' : W₁.MapFactorizationData W₂ f} {e e' : h.Z ≅ h'.Z}
    (he : e.hom ≫ h'.p = h.p) (he' : e'.hom ≫ h'.p = h.p) : e = e' :=
  hW.iso_ext h'.hp (he.trans he'.symm)

end CategoryTheory.MorphismProperty

/-! ### Strict Reedy categories -/

namespace HomotopicalAlgebra.ReedyStructure

variable {C : Type*} [Category* C] {W₁ W₂ : MorphismProperty C}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  (r : ReedyStructure W₁ W₂ α)

include r

/-- In a category with a strict Reedy structure, every isomorphism is an identity. -/
lemma identities_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : MorphismProperty.identities C f :=
  r.identities_of_prop₁_of_eq (r.prop₁_of_iso (asIso f)) (r.deg_eq_of_iso (asIso f))

/-- The automorphism group of each object of a strict Reedy category is trivial. -/
lemma subsingleton_aut (X : C) : Subsingleton (X ≅ X) := by
  have h (e : X ≅ X) : e = Iso.refl X :=
    Iso.ext (MorphismProperty.identities_iff_eq_id.mp (r.identities_of_isIso e.hom))
  exact ⟨fun e e' ↦ (h e).trans (h e').symm⟩

/-- The degree-decreasing maps of a strict Reedy category satisfy `(D←)`. -/
lemma actsFreelyOnDecreasing : W₁.ActsFreelyOnDecreasing := by
  have := r.subsingleton_aut
  exact W₁.actsFreelyOnDecreasing_of_subsingleton_aut

/-- The degree-increasing maps of a strict Reedy category satisfy `(D→)`. -/
lemma actsFreelyOnIncreasing : W₂.ActsFreelyOnIncreasing := by
  have := r.subsingleton_aut
  exact W₂.actsFreelyOnIncreasing_of_subsingleton_aut

end HomotopicalAlgebra.ReedyStructure
