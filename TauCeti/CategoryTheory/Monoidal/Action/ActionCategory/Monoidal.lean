/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.TensorMu
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.Basic

/-!
# The symmetric monoidal structure on Quillen's category `S⁻¹S`

Let `S` be a braided monoidal category. Quillen's category `S⁻¹S`
(`TauCeti.MonoidalActionCategory.Loc S S`) has the pairs `(a, b)` of objects of `S` as objects, and
a morphism `(a, b) ⟶ (a', b')` is represented by an object `t` of `S` with morphisms
`t ⊗ a ⟶ a'` and `t ⊗ b ⟶ b'`, up to isomorphism of `t`. This file makes `S⁻¹S` a monoidal
category under the componentwise tensor product `(a, b) ⊗ (a', b') = (a ⊗ a', b ⊗ b')`, and a
symmetric monoidal category when `S` is symmetric. This tensor product is the one with respect to
which Quillen's group completion compares `S` with `S⁻¹S`.

* The tensor product of the morphisms represented by `(t, φ)` and `(t', ψ)` is represented by
  `(t ⊗ t', locTensorμ t t' x y ≫ (φ ⊗ ψ))`, where `locTensorμ` moves `t'` past `x.1` and past
  `x.2` by the braiding (`CategoryTheory.MonoidalCategory.tensorμ` in each factor). The
  braiding makes this independent of the representatives and functorial; it is needed already
  to define the tensor product.
* The associator and unitors are the images of those of `S × S` under the inclusion
  `S × S ⥤ S⁻¹S`, which is therefore a strict monoidal functor.
* If `S` is symmetric, so is `S⁻¹S`, with the image of the componentwise symmetry of `S × S`.
  Its naturality uses that `tensorμ` commutes with the braiding, which needs the symmetry
  (`TauCeti.tensorμ_comp_braiding`).

## Main definitions

* `TauCeti.MonoidalActionCategory.locTensorμ`: the interchange
  `(t ⊗ t') ⊙ₗ (x ⊗ y) ⟶ (t ⊙ₗ x) ⊗ (t' ⊙ₗ y)` in `S × S`.
* `TauCeti.MonoidalActionCategory.locTensorHom`: the tensor product of morphisms of `S⁻¹S`,
  defined on representatives; it is the `⊗ₘ` of the monoidal structure.
* The instances `MonoidalCategory (Loc S S)` for braided `S` and `SymmetricCategory (Loc S S)`
  for symmetric `S`, and the instance making `inclusion S (S × S) : S × S ⥤ S⁻¹S` monoidal.

## Main results

* `TauCeti.MonoidalActionCategory.loc_homMk_tensorHom_homMk`: the tensor product of represented
  morphisms.
* `TauCeti.MonoidalActionCategory.inclusion_map_tensorHom_inclusion_map`: the inclusion
  `S × S ⥤ S⁻¹S` preserves the tensor product of morphisms.

## Implementation notes

The structure morphisms of `S⁻¹S` are stated through the inclusion `S × S ⥤ S⁻¹S`, whose object
map is `x ↦ ⟨x⟩`, so that the objects `⟨x.of⟩` and `x` of `S⁻¹S` agree by structure eta. The
coherence of the tensor product reduces in each factor to the identities of
`TauCeti.CategoryTheory.Monoidal.Braided.TensorMu`.

## References

* D. Grayson, *Higher algebraic K-theory II (after Daniel Quillen)*, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Math. 551, Springer, 1976, pp. 217–240.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definition 4.2, p. IV.37.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TauCeti.MonoidalActionCategory

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [BraidedCategory S]

private lemma whiskerRight_tensorμ_comp_tensorHom {t₁ t₂ s₁ s₂ p q r r' : S} (f₁ : t₁ ⟶ s₁)
    (f₂ : t₂ ⟶ s₂) (φ : s₁ ⊗ p ⟶ r) (ψ : s₂ ⊗ q ⟶ r') :
    (f₁ ⊗ₘ f₂) ▷ (p ⊗ q) ≫ tensorμ s₁ s₂ p q ≫ (φ ⊗ₘ ψ) =
      tensorμ t₁ t₂ p q ≫ ((f₁ ▷ p ≫ φ) ⊗ₘ (f₂ ▷ q ≫ ψ)) := by
  rw [tensorμ_natural_left_assoc, tensorHom_comp_tensorHom]

private lemma leftUnitor_whiskerRight_comp_leftUnitor_comp_tensorHom {p q p' q' : S} (f : p ⟶ p')
    (g : q ⟶ q') :
    (λ_ (𝟙_ S)).hom ▷ (p ⊗ q) ≫ (λ_ (p ⊗ q)).hom ≫ (f ⊗ₘ g) =
      tensorμ (𝟙_ S) (𝟙_ S) p q ≫ (((λ_ p).hom ≫ f) ⊗ₘ ((λ_ q).hom ≫ g)) := by
  rw [tensor_left_unitality]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, tensorHom_comp_tensorHom]

/-- The interchange morphism `(t ⊗ t') ⊙ₗ (x ⊗ y) ⟶ (t ⊙ₗ x) ⊗ (t' ⊙ₗ y)` for the diagonal
action of `S` on `S × S`, given by `tensorμ` in each factor. -/
def locTensorμ (t t' : S) (x y : S × S) : (t ⊗ t') ⊙ₗ (x ⊗ y) ⟶ (t ⊙ₗ x) ⊗ (t' ⊙ₗ y) :=
  Prod.mkHom (tensorμ t t' x.1 y.1) (tensorμ t t' x.2 y.2)

/-- The first factor of `locTensorμ t t' x y` is `tensorμ t t' x.1 y.1`. -/
@[simp]
lemma locTensorμ_fst (t t' : S) (x y : S × S) : (locTensorμ t t' x y).1 = tensorμ t t' x.1 y.1 :=
  (rfl)

/-- The second factor of `locTensorμ t t' x y` is `tensorμ t t' x.2 y.2`. -/
@[simp]
lemma locTensorμ_snd (t t' : S) (x y : S × S) : (locTensorμ t t' x y).2 = tensorμ t t' x.2 y.2 :=
  (rfl)

/-- The tensor product of morphisms of `S⁻¹S`: the morphisms represented by `(t, φ)` and
`(t', ψ)` give the morphism represented by `(t ⊗ t', locTensorμ ≫ (φ ⊗ ψ))`. This is the tensor
product `f ⊗ₘ g` of the monoidal structure on `S⁻¹S`, through which it should be used
(`TauCeti.MonoidalActionCategory.loc_homMk_tensorHom_homMk`). -/
def locTensorHom {x x' y y' : Loc S S} :
    (x ⟶ x') → (y ⟶ y') → ((⟨x.of ⊗ y.of⟩ : Loc S S) ⟶ ⟨x'.of ⊗ y'.of⟩) :=
  homLift (fun t φ ↦ homLift (fun t' ψ ↦ homMk (x := ⟨x.of ⊗ y.of⟩) (y := ⟨x'.of ⊗ y'.of⟩)
      (t ⊗ t') (locTensorμ t t' x.of y.of ≫ (φ ⊗ₘ ψ)))
    fun _ _ e _ ↦ (loc_homMk_eq_homMk_iff _ _).2 ⟨whiskerLeftIso t e,
      by simpa using whiskerRight_tensorμ_comp_tensorHom (𝟙 t) e.hom φ.1 _,
      by simpa using whiskerRight_tensorμ_comp_tensorHom (𝟙 t) e.hom φ.2 _⟩)
    fun _ _ e _ ↦ funext <| hom_induction fun t' ψ ↦ by
      simp only [homLift_homMk]
      exact (loc_homMk_eq_homMk_iff _ _).2 ⟨whiskerRightIso e t',
        by simpa using whiskerRight_tensorμ_comp_tensorHom e.hom (𝟙 t') _ ψ.1,
        by simpa using whiskerRight_tensorμ_comp_tensorHom e.hom (𝟙 t') _ ψ.2⟩

/-- The componentwise tensor product on `S⁻¹S`: `(a, b) ⊗ (a', b') = (a ⊗ a', b ⊗ b')`. The
structure isomorphisms are the images of those of `S × S`. -/
instance : MonoidalCategoryStruct (Loc S S) where
  tensorObj x y := ⟨x.of ⊗ y.of⟩
  tensorUnit := ⟨𝟙_ (S × S)⟩
  tensorHom := locTensorHom
  whiskerLeft x _ _ g := locTensorHom (𝟙 x) g
  whiskerRight f y := locTensorHom f (𝟙 y)
  associator x y z := (inclusion S (S × S)).mapIso (α_ x.of y.of z.of)
  leftUnitor x := (inclusion S (S × S)).mapIso (λ_ x.of)
  rightUnitor x := (inclusion S (S × S)).mapIso (ρ_ x.of)

/-- The tensor product of objects of `S⁻¹S` is componentwise. -/
@[simp]
lemma loc_tensorObj_of (x y : Loc S S) : (x ⊗ y).of = x.of ⊗ y.of :=
  (rfl)

/-- The unit of `S⁻¹S` is `(𝟙_ S, 𝟙_ S)`. -/
@[simp]
lemma loc_tensorUnit_of : (𝟙_ (Loc S S)).of = 𝟙_ (S × S) :=
  (rfl)

/-- The tensor product of the morphisms of `S⁻¹S` represented by `(t, φ)` and `(t', ψ)` is
represented by `(t ⊗ t', locTensorμ t t' x y ≫ (φ ⊗ ψ))`. -/
@[simp]
lemma loc_homMk_tensorHom_homMk {x x' y y' : Loc S S} (t : S) (φ : t ⊙ₗ x.of ⟶ x'.of) (t' : S)
    (ψ : t' ⊙ₗ y.of ⟶ y'.of) :
    homMk t φ ⊗ₘ homMk t' ψ =
      homMk (x := x ⊗ y) (y := x' ⊗ y') (t ⊗ t') (locTensorμ t t' x.of y.of ≫ (φ ⊗ₘ ψ)) := by
  simp only [tensorHom, locTensorHom, homLift_homMk]

/-- Whiskering on the left in `S⁻¹S` is the tensor product with an identity. -/
lemma loc_whiskerLeft_def (x : Loc S S) {y y' : Loc S S} (g : y ⟶ y') : x ◁ g = 𝟙 x ⊗ₘ g :=
  (rfl)

/-- Whiskering on the right in `S⁻¹S` is the tensor product with an identity. -/
lemma loc_whiskerRight_def {x x' : Loc S S} (f : x ⟶ x') (y : Loc S S) : f ▷ y = f ⊗ₘ 𝟙 y :=
  (rfl)

/-- The associator of `S⁻¹S` is the image of the associator of `S × S`. -/
@[simp]
lemma loc_associator_hom (x y z : Loc S S) :
    (α_ x y z).hom = (inclusion S (S × S)).map (α_ x.of y.of z.of).hom :=
  (rfl)

/-- The inverse associator of `S⁻¹S` is the image of the inverse associator of `S × S`. -/
@[simp]
lemma loc_associator_inv (x y z : Loc S S) :
    (α_ x y z).inv = (inclusion S (S × S)).map (α_ x.of y.of z.of).inv :=
  (rfl)

/-- The left unitor of `S⁻¹S` is the image of the left unitor of `S × S`. -/
@[simp]
lemma loc_leftUnitor_hom (x : Loc S S) : (λ_ x).hom = (inclusion S (S × S)).map (λ_ x.of).hom :=
  (rfl)

/-- The inverse left unitor of `S⁻¹S` is the image of the inverse left unitor of `S × S`. -/
@[simp]
lemma loc_leftUnitor_inv (x : Loc S S) : (λ_ x).inv = (inclusion S (S × S)).map (λ_ x.of).inv :=
  (rfl)

/-- The right unitor of `S⁻¹S` is the image of the right unitor of `S × S`. -/
@[simp]
lemma loc_rightUnitor_hom (x : Loc S S) : (ρ_ x).hom = (inclusion S (S × S)).map (ρ_ x.of).hom :=
  (rfl)

/-- The inverse right unitor of `S⁻¹S` is the image of the inverse right unitor of `S × S`. -/
@[simp]
lemma loc_rightUnitor_inv (x : Loc S S) : (ρ_ x).inv = (inclusion S (S × S)).map (ρ_ x.of).inv :=
  (rfl)

/-- The inclusion `S × S ⥤ S⁻¹S` is compatible with the tensor product of morphisms. -/
@[simp]
lemma inclusion_map_tensorHom_inclusion_map {x x' y y' : S × S} (f : x ⟶ x') (g : y ⟶ y') :
    (inclusion S (S × S)).map f ⊗ₘ (inclusion S (S × S)).map g =
      (inclusion S (S × S)).map (f ⊗ₘ g) := by
  rw [inclusion_map, inclusion_map, inclusion_map, loc_homMk_tensorHom_homMk]
  refine (loc_homMk_eq_homMk_iff _ _).2 ⟨λ_ (𝟙_ S), ?_, ?_⟩
  · simp only [prod_actionUnitIso_hom, selfLeftAction_actionUnitIso, prodMonoidal_tensorHom,
      prod_comp, locTensorμ_fst]
    exact leftUnitor_whiskerRight_comp_leftUnitor_comp_tensorHom f.1 g.1
  · simp only [prod_actionUnitIso_hom, selfLeftAction_actionUnitIso, prodMonoidal_tensorHom,
      prod_comp, locTensorμ_snd]
    exact leftUnitor_whiskerRight_comp_leftUnitor_comp_tensorHom f.2 g.2

/-- The componentwise tensor product makes `S⁻¹S` a monoidal category. -/
instance : MonoidalCategory (Loc S S) := .ofTensorHom
  (id_tensorHom_id := fun x y ↦ by
    rw [id_eq_inclusion_map x, id_eq_inclusion_map y, inclusion_map_tensorHom_inclusion_map,
      id_tensorHom_id, Functor.map_id]
    -- `(inclusion S (S × S)).obj (x.of ⊗ y.of)` is `x ⊗ y` by structure eta
    rfl)
  (id_tensorHom := fun _ {_ _} _ ↦ rfl)
  (tensorHom_id := fun {_ _} _ _ ↦ rfl)
  (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
    induction f₁ using hom_induction with | homMk t₁ φ₁ => ?_
    induction f₂ using hom_induction with | homMk t₂ φ₂ => ?_
    induction g₁ using hom_induction with | homMk s₁ ψ₁ => ?_
    induction g₂ using hom_induction with | homMk s₂ ψ₂ => ?_
    simp only [loc_homMk_tensorHom_homMk, homMk_comp_homMk]
    refine (loc_homMk_eq_homMk_iff _ _).2
      ⟨Functor.Monoidal.μIso (tensor S) (s₁, s₂) (t₁, t₂), ?_, ?_⟩ <;>
    simp only [Functor.Monoidal.μIso_hom, tensor_μ, prod_comp, locTensorμ_fst, locTensorμ_snd,
      prodMonoidal_tensorHom, prod_actionAssocIso_hom, selfLeftAction_actionAssocIso,
      prod_actionHomRight, selfLeftAction_actionHomRight] <;>
    exact tensorμ_whiskerRight_comp_tensorμ_comp_tensorHom _ _ _ _)
  (associator_naturality := fun f₁ f₂ f₃ ↦ by
    induction f₁ using hom_induction with | homMk t₁ φ₁ => ?_
    induction f₂ using hom_induction with | homMk t₂ φ₂ => ?_
    induction f₃ using hom_induction with | homMk t₃ φ₃ => ?_
    simp only [loc_homMk_tensorHom_homMk, loc_associator_hom, homMk_comp_inclusion_map,
      inclusion_map_comp_homMk]
    refine (loc_homMk_eq_homMk_iff _ _).2 ⟨α_ t₁ t₂ t₃, ?_, ?_⟩ <;>
    simp only [Category.assoc, prod_comp, locTensorμ_fst, locTensorμ_snd, prodMonoidal_tensorHom,
      prod_actionHomRight, selfLeftAction_actionHomRight, prodMonoidal_associator] <;>
    exact associator_whiskerRight_comp_whiskerLeft_associator_comp_tensorμ _ _ _)
  (leftUnitor_naturality := fun f ↦ by
    induction f using hom_induction with | homMk t φ => ?_
    rw [id_eq_homMk]
    simp only [loc_homMk_tensorHom_homMk, loc_leftUnitor_hom, homMk_comp_inclusion_map,
      inclusion_map_comp_homMk]
    refine (loc_homMk_eq_homMk_iff _ _).2 ⟨λ_ t, ?_, ?_⟩ <;>
    simp only [Category.assoc, prod_comp, locTensorμ_fst, locTensorμ_snd, prodMonoidal_tensorHom,
      prod_actionHomRight, selfLeftAction_actionHomRight, prod_actionUnitIso_hom,
      selfLeftAction_actionUnitIso] <;>
    exact leftUnitor_whiskerRight_comp_whiskerLeft_leftUnitor_comp _)
  (rightUnitor_naturality := fun f ↦ by
    induction f using hom_induction with | homMk t φ => ?_
    rw [id_eq_homMk]
    simp only [loc_homMk_tensorHom_homMk, loc_rightUnitor_hom, homMk_comp_inclusion_map,
      inclusion_map_comp_homMk]
    refine (loc_homMk_eq_homMk_iff _ _).2 ⟨ρ_ t, ?_, ?_⟩ <;>
    simp only [Category.assoc, prod_comp, locTensorμ_fst, locTensorμ_snd, prodMonoidal_tensorHom,
      prod_actionHomRight, selfLeftAction_actionHomRight, prod_actionUnitIso_hom,
      selfLeftAction_actionUnitIso] <;>
    exact rightUnitor_whiskerRight_comp_whiskerLeft_rightUnitor_comp _)
  (pentagon := fun w x y z ↦ by
    simp only [loc_associator_hom, id_eq_inclusion_map, inclusion_map_tensorHom_inclusion_map,
      ← Functor.map_comp]
    exact congrArg _ (by rw [tensorHom_id, id_tensorHom]; exact pentagon _ _ _ _))
  (triangle := fun x y ↦ by
    simp only [loc_associator_hom, loc_leftUnitor_hom, loc_rightUnitor_hom, id_eq_inclusion_map,
      inclusion_map_tensorHom_inclusion_map, ← Functor.map_comp]
    exact congrArg _ (by rw [tensorHom_id, id_tensorHom]; exact triangle _ _))

variable (S) in
/-- The inclusion `S × S ⥤ S⁻¹S` is a strict monoidal functor. -/
instance : (inclusion S (S × S)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left f z := by
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        rw [loc_whiskerRight_def, id_eq_inclusion_map, inclusion_map_tensorHom_inclusion_map,
          tensorHom_id]
        -- `((inclusion S (S × S)).obj z).of` is `z` by definition of the inclusion
        rfl
      μIso_hom_natural_right z f := by
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        rw [loc_whiskerLeft_def, id_eq_inclusion_map, inclusion_map_tensorHom_inclusion_map,
          id_tensorHom]
        -- `((inclusion S (S × S)).obj z).of` is `z` by definition of the inclusion
        rfl }

/-- The unit morphism of the inclusion `S × S ⥤ S⁻¹S` is the identity. -/
@[simp]
lemma inclusion_ε : Functor.LaxMonoidal.ε (inclusion S (S × S)) = 𝟙 _ :=
  (rfl)

/-- The tensorator of the inclusion `S × S ⥤ S⁻¹S` is the identity. -/
@[simp]
lemma inclusion_μ (x y : S × S) : Functor.LaxMonoidal.μ (inclusion S (S × S)) x y = 𝟙 _ :=
  (rfl)

/-- The inverse unit morphism of the inclusion `S × S ⥤ S⁻¹S` is the identity. -/
@[simp]
lemma inclusion_η : Functor.OplaxMonoidal.η (inclusion S (S × S)) = 𝟙 _ :=
  (rfl)

/-- The inverse tensorator of the inclusion `S × S ⥤ S⁻¹S` is the identity. -/
@[simp]
lemma inclusion_δ (x y : S × S) : Functor.OplaxMonoidal.δ (inclusion S (S × S)) x y = 𝟙 _ :=
  (rfl)

end TauCeti.MonoidalActionCategory

namespace TauCeti.MonoidalActionCategory

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S]

/-- The symmetry of `S⁻¹S`: the image of the componentwise symmetry
`(a, b) ⊗ (a', b') ≅ (a', b') ⊗ (a, b)` of `S × S`. -/
instance : SymmetricCategory (Loc S S) where
  braiding x y := (inclusion S (S × S)).mapIso ((β_ x.of.1 y.of.1).prod (β_ x.of.2 y.of.2))
  braiding_naturality_right x y z g := by
    induction g using hom_induction with | homMk t ψ => ?_
    rw [loc_whiskerLeft_def, loc_whiskerRight_def, id_eq_homMk]
    simp only [loc_homMk_tensorHom_homMk, Functor.mapIso_hom, homMk_comp_inclusion_map,
      inclusion_map_comp_homMk]
    refine (loc_homMk_eq_homMk_iff _ _).2 ⟨β_ _ _, ?_, ?_⟩ <;>
    simp only [Category.assoc, prod_comp, locTensorμ_fst, locTensorμ_snd, prodMonoidal_tensorHom,
      prod_actionHomRight, selfLeftAction_actionHomRight, prod_actionUnitIso_hom,
      selfLeftAction_actionUnitIso, Iso.prod_hom] <;>
    exact braiding_whiskerRight_comp_whiskerLeft_braiding_comp_tensorμ _ _
  braiding_naturality_left f z := by
    induction f using hom_induction with | homMk t φ => ?_
    rw [loc_whiskerLeft_def, loc_whiskerRight_def, id_eq_homMk]
    simp only [loc_homMk_tensorHom_homMk, Functor.mapIso_hom, homMk_comp_inclusion_map,
      inclusion_map_comp_homMk]
    refine (loc_homMk_eq_homMk_iff _ _).2 ⟨β_ _ _, ?_, ?_⟩ <;>
    simp only [Category.assoc, prod_comp, locTensorμ_fst, locTensorμ_snd, prodMonoidal_tensorHom,
      prod_actionHomRight, selfLeftAction_actionHomRight, prod_actionUnitIso_hom,
      selfLeftAction_actionUnitIso, Iso.prod_hom] <;>
    exact braiding_whiskerRight_comp_whiskerLeft_braiding_comp_tensorμ _ _
  hexagon_forward x y z := by
    simp only [loc_associator_hom, Functor.mapIso_hom, loc_whiskerLeft_def, loc_whiskerRight_def,
      id_eq_inclusion_map, inclusion_map_tensorHom_inclusion_map, ← Functor.map_comp]
    refine congrArg _ (Prod.hom_ext ?_ ?_) <;>
    simp only [prodMonoidal_associator, Iso.prod_hom, prod_comp, tensorHom_id,
      prodMonoidal_whiskerRight, id_tensorHom, prodMonoidal_whiskerLeft] <;>
    exact BraidedCategory.hexagon_forward _ _ _
  hexagon_reverse x y z := by
    simp only [loc_associator_inv, Functor.mapIso_hom, loc_whiskerLeft_def, loc_whiskerRight_def,
      id_eq_inclusion_map, inclusion_map_tensorHom_inclusion_map, ← Functor.map_comp]
    refine congrArg _ (Prod.hom_ext ?_ ?_) <;>
    simp only [prodMonoidal_associator, Iso.prod_inv, Iso.prod_hom, prod_comp, id_tensorHom,
      prodMonoidal_whiskerLeft, tensorHom_id, prodMonoidal_whiskerRight] <;>
    exact BraidedCategory.hexagon_reverse _ _ _
  symmetry x y := by
    simp only [Functor.mapIso_hom, ← Functor.map_comp, id_eq_inclusion_map]
    -- the remaining identities `𝟙 (x.of.i ⊗ y.of.i) = 𝟙 (x ⊗ y).of.i` hold by definition of `⊗`
    refine congrArg _ (Prod.hom_ext ?_ ?_) <;>
    simp only [Iso.prod_hom, prod_comp, SymmetricCategory.symmetry, prod_id_fst, prod_id_snd] <;>
    rfl

/-- The symmetry of `S⁻¹S` is the image of the componentwise symmetry of `S × S`. -/
@[simp]
lemma loc_braiding_hom (x y : Loc S S) :
    (β_ x y).hom =
      (inclusion S (S × S)).map (Prod.mkHom (β_ x.of.1 y.of.1).hom (β_ x.of.2 y.of.2).hom) :=
  (rfl)

/-- The inverse symmetry of `S⁻¹S` is the image of the componentwise inverse symmetry of
`S × S`. -/
@[simp]
lemma loc_braiding_inv (x y : Loc S S) :
    (β_ x y).inv =
      (inclusion S (S × S)).map (Prod.mkHom (β_ x.of.1 y.of.1).inv (β_ x.of.2 y.of.2).inv) :=
  (rfl)

end TauCeti.MonoidalActionCategory
