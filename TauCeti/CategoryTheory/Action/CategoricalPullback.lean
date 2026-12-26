/-
Copyright (c) 2026 The Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti Authors
-/
module

public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.Endomorphism

/-!
# The double action groupoid as a categorical pullback

Let `F : C ⥤ D` be a functor and `X` an object of `C`. The group `Aut X × Aut X` acts on
`Aut (F.obj X)` by `(h₁, h₂) • g = F h₁ * g * (F h₂)⁻¹`. When `C` is a groupoid, the action
groupoid of this action is equivalent to the full subcategory of the categorical pullback of `F`
with itself on the triples `(M, N, φ : F.obj M ≅ F.obj N)` with `M` and `N` isomorphic to `X`.

This describes modifications of objects of the form `X` without choosing trivializations, for
example pairs of lattices with an isomorphism after extension of scalars.

## Main definitions

* `CategoryTheory.Functor.autDoubleAction`: the action of `Aut X × Aut X` on `Aut (F.obj X)`.
* `CategoryTheory.Functor.framedPullback`: the triples whose two objects are isomorphic to `X`.
* `CategoryTheory.Functor.actionCategoryEquivalenceFramedPullback`: for a groupoid `C`, the
  equivalence of the action groupoid with these triples.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VI.1,
  for the local Hecke stack as a double quotient.
-/

public section

namespace CategoryTheory.Functor

open CategoryTheory.Limits

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (X : C)

/-- The action of `Aut X × Aut X` on `Aut (F.obj X)` by `(h₁, h₂) • g = F h₁ * g * (F h₂)⁻¹`.
It is not an instance, since `F` cannot be recovered from the types. -/
@[implicit_reducible]
def autDoubleAction : MulAction (Aut X × Aut X) (Aut (F.obj X)) where
  smul h g := F.mapAut X h.1 * g * (F.mapAut X h.2)⁻¹
  one_smul g := show F.mapAut X 1 * g * (F.mapAut X 1)⁻¹ = g by simp
  mul_smul a b g :=
    show F.mapAut X (a.1 * b.1) * g * (F.mapAut X (a.2 * b.2))⁻¹ =
        F.mapAut X a.1 * (F.mapAut X b.1 * g * (F.mapAut X b.2)⁻¹) * (F.mapAut X a.2)⁻¹ by
      simp [mul_assoc]

lemma autDoubleAction_smul (h : Aut X × Aut X) (g : Aut (F.obj X)) :
    letI := F.autDoubleAction X
    h • g = F.mapAut X h.1 * g * (F.mapAut X h.2)⁻¹ :=
  (rfl)

/-- For a faithful functor, the stabilizer of `1` under the double action is the diagonal. -/
lemma mem_stabilizer_autDoubleAction_one [F.Faithful] (h : Aut X × Aut X) :
    letI := F.autDoubleAction X
    h ∈ MulAction.stabilizer (Aut X × Aut X) (1 : Aut (F.obj X)) ↔ h.1 = h.2 := by
  let := F.autDoubleAction X
  rw [MulAction.mem_stabilizer_iff, autDoubleAction_smul, mul_one, mul_inv_eq_one,
    (F.mapAut_injective X).eq_iff]

/-- The objects `(M, N, φ)` of the categorical pullback of `F` with itself for which `M` and `N`
are both isomorphic to `X`. -/
def framedPullback : ObjectProperty (CategoricalPullback F F) :=
  fun p ↦ Nonempty (p.fst ≅ X) ∧ Nonempty (p.snd ≅ X)

lemma framedPullback_iff (p : CategoricalPullback F F) :
    F.framedPullback X p ↔ Nonempty (p.fst ≅ X) ∧ Nonempty (p.snd ≅ X) :=
  Iff.rfl

/-- The functor from the action groupoid of the double action to the framed triples. It sends
`g` to `(X, X, g)` and `(h₁, h₂)` to the pair with components `h₂` and `h₁`. -/
def actionCategoryToFramedPullback :
    letI := F.autDoubleAction X
    ActionCategory (Aut X × Aut X) (Aut (F.obj X)) ⥤ (F.framedPullback X).FullSubcategory :=
  letI := F.autDoubleAction X
  { obj := fun g ↦ ⟨⟨X, X, g.back.asIso⟩, ⟨Iso.refl X⟩, ⟨Iso.refl X⟩⟩
    map := fun {a b} f ↦ ObjectProperty.homMk
      { fst := f.hom.2.asIso.hom
        snd := f.hom.1.asIso.hom
        w := by
          have h : F.mapAut X f.hom.1 * a.back * (F.mapAut X f.hom.2)⁻¹ = b.back := f.map_val
          rw [mul_inv_eq_iff_eq_mul] at h
          exact (congrArg (fun k ↦ k.asIso.hom) h).symm }
    map_id := fun _ ↦ rfl
    map_comp := fun _ _ ↦ rfl }

@[simp]
lemma actionCategoryToFramedPullback_obj_obj
    (g : letI := F.autDoubleAction X; ActionCategory (Aut X × Aut X) (Aut (F.obj X))) :
    letI := F.autDoubleAction X
    ((F.actionCategoryToFramedPullback X).obj g).obj = ⟨X, X, g.back.asIso⟩ :=
  (rfl)

instance : (F.actionCategoryToFramedPullback X).Faithful where
  map_injective {a b} f g h := by
    let := F.autDoubleAction X
    refine Functor.Elements.hom_ext (Prod.ext (Aut.ext (Iso.ext ?_)) (Aut.ext (Iso.ext ?_)))
    · exact congrArg (fun k ↦ k.hom.snd) h
    · exact congrArg (fun k ↦ k.hom.fst) h

instance [IsGroupoid C] : (F.actionCategoryToFramedPullback X).Full where
  map_surjective {a b} k := by
    let := F.autDoubleAction X
    let h₁ : Aut X := .of (asIso (show X ⟶ X from k.hom.snd))
    let h₂ : Aut X := .of (asIso (show X ⟶ X from k.hom.fst))
    have hk : F.mapAut X h₁ * a.back * (F.mapAut X h₂)⁻¹ = b.back := by
      rw [mul_inv_eq_iff_eq_mul]
      exact Aut.ext (Iso.ext k.hom.w.symm)
    exact ⟨Functor.Elements.homMk (h₁, h₂) hk, rfl⟩

instance : (F.actionCategoryToFramedPullback X).EssSurj where
  mem_essImage := by
    rintro ⟨p, ⟨e⟩, ⟨e'⟩⟩
    let := F.autDoubleAction X
    let g : Aut (F.obj X) := .of (F.mapIso e.symm ≪≫ p.iso ≪≫ F.mapIso e')
    refine ⟨(g : ActionCategory (Aut X × Aut X) (Aut (F.obj X))),
      ⟨ObjectProperty.isoMk _ (CategoricalPullback.mkIso e.symm e'.symm ?_)⟩⟩
    change F.map e.inv ≫ p.iso.hom = (F.map e.inv ≫ p.iso.hom ≫ F.map e'.hom) ≫ F.map e'.inv
    simp [← F.map_comp]

instance [IsGroupoid C] : (F.actionCategoryToFramedPullback X).IsEquivalence where

/-- For a groupoid `C`, the action groupoid of the double action of `Aut X × Aut X` on
`Aut (F.obj X)` is equivalent to the triples `(M, N, φ : F.obj M ≅ F.obj N)` with `M` and `N`
isomorphic to `X`. -/
noncomputable def actionCategoryEquivalenceFramedPullback [IsGroupoid C] :
    letI := F.autDoubleAction X
    ActionCategory (Aut X × Aut X) (Aut (F.obj X)) ≌ (F.framedPullback X).FullSubcategory :=
  letI := F.autDoubleAction X
  (F.actionCategoryToFramedPullback X).asEquivalence

lemma actionCategoryEquivalenceFramedPullback_functor [IsGroupoid C] :
    (F.actionCategoryEquivalenceFramedPullback X).functor =
      F.actionCategoryToFramedPullback X :=
  (rfl)

end CategoryTheory.Functor
