/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Pi.Basic
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent along disjoint families of monomorphisms

Let `F` be a pseudofunctor from `(LocallyDiscrete Cᵒᵖ)` to `Cat` and `fᵢ : Xᵢ ⟶ S` a family of
monomorphisms which is disjoint for `F`: whenever `Y` maps to both `Xᵢ` and `Xⱼ` over `S` for
`i ≠ j`, the category `F(Y)` has at most one morphism between any two objects. The model case
is the decomposition of an affine scheme `Spec (∏ Bᵢ)` into the open and closed pieces
`Spec Bᵢ`, whose pairwise overlaps are empty.

For such a family the gluing data of a descent datum carry no information: by the
normalization law they are identities on the diagonal overlaps `Xᵢ ×_S Xᵢ = Xᵢ`, and the other
overlaps are empty for `F`. So every family of morphisms between the local objects is a morphism
of descent data (`CategoryTheory.Pseudofunctor.DescentData.homOfDisjoint`), and effective
descent along `f` reduces to the statement that `F(S)` is the product of the categories `F(Xᵢ)`
(`CategoryTheory.Pseudofunctor.isEquivalence_toDescentData_of_isEquivalence_pi'`).

## Main declarations

* `CategoryTheory.Pseudofunctor.DescentData.homOfDisjoint`: a family of morphisms between the
  local objects of two descent data along a disjoint family of monomorphisms is a morphism of
  descent data.
* `CategoryTheory.Pseudofunctor.isEquivalence_toDescentData_of_isEquivalence_pi'`: if pulling
  back along the `fᵢ` is an equivalence `F(S) ≌ ∀ i, F(Xᵢ)`, then `F` has effective descent along
  the family.
-/

public section

universe t v' v u' u

open Opposite

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- A family of morphisms between the local objects of two descent data along a family of
monomorphisms `fᵢ : Xᵢ ⟶ S` which is disjoint for `F` is a morphism of descent data: on the
diagonal overlaps both gluing maps are identities, and the other overlaps are empty for `F`. -/
def DescentData.homOfDisjoint [∀ i, Mono (f i)]
    (hf : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j), a ≫ f i = b ≫ f j →
      ∀ M N : F.obj (.mk (op Y)), Subsingleton (M ⟶ N))
    {D₁ D₂ : F.DescentData f} (φ : ∀ i, D₁.obj i ⟶ D₂.obj i) : D₁ ⟶ D₂ where
  hom := φ
  comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
    by_cases h : i₁ = i₂
    · subst h
      obtain rfl : f₁ = f₂ := (cancel_mono (f i₁)).1 (hf₁.trans hf₂.symm)
      rw [D₁.hom_self q f₁ hf₁, D₂.hom_self q f₁ hf₁, Category.comp_id, Category.id_comp]
    · exact (hf h f₁ f₂ (hf₁.trans hf₂.symm) _ _).elim _ _

@[simp]
lemma DescentData.homOfDisjoint_hom [∀ i, Mono (f i)]
    (hf : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j), a ≫ f i = b ≫ f j →
      ∀ M N : F.obj (.mk (op Y)), Subsingleton (M ⟶ N))
    {D₁ D₂ : F.DescentData f} (φ : ∀ i, D₁.obj i ⟶ D₂.obj i) (i : ι) :
    (DescentData.homOfDisjoint hf φ).hom i = φ i :=
  (rfl)

/-- **Descent along a disjoint family of monomorphisms.** Let `fᵢ : Xᵢ ⟶ S` be monomorphisms
such that `F(Y)` has at most one morphism between any two objects whenever `Y` maps to `Xᵢ` and
`Xⱼ` over `S` with `i ≠ j`. If pulling back along the `fᵢ` is an equivalence
`F(S) ≌ ∀ i, F(Xᵢ)`, then the functor from `F(S)` to descent data along the family is an
equivalence. -/
theorem isEquivalence_toDescentData_of_isEquivalence_pi' [∀ i, Mono (f i)]
    (hf : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j), a ≫ f i = b ≫ f j →
      ∀ M N : F.obj (.mk (op Y)), Subsingleton (M ⟶ N))
    [hΦ : (Functor.pi' fun i ↦ (F.map (f i).op.toLoc).toFunctor).IsEquivalence] :
    (F.toDescentData f).IsEquivalence := by
  let Φ := Functor.pi' fun i ↦ (F.map (f i).op.toLoc).toFunctor
  have : (F.toDescentData f).Faithful :=
    (F.faithful_toDescentData_iff f).2 ((Functor.faithful_pi'_iff _).1 hΦ.faithful)
  have : (F.toDescentData f).Full := ⟨fun {_ _} g ↦
    ⟨Φ.preimage g.hom, by ext i; exact congrFun (Φ.map_preimage g.hom) i⟩⟩
  have : (F.toDescentData f).EssSurj := ⟨fun D ↦ ⟨Φ.objPreimage D.obj, ⟨
    { hom := DescentData.homOfDisjoint hf fun i ↦ (Φ.objObjPreimageIso D.obj).hom i
      inv := DescentData.homOfDisjoint hf fun i ↦ (Φ.objObjPreimageIso D.obj).inv i
      hom_inv_id := by ext i; exact congrFun (Φ.objObjPreimageIso D.obj).hom_inv_id i
      inv_hom_id := by ext i; exact congrFun (Φ.objObjPreimageIso D.obj).inv_hom_id i }⟩⟩⟩
  exact { }

end CategoryTheory.Pseudofunctor
