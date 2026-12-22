/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Center.Pivotal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Encircling an object of the Drinfeld centre by a strand

Let `C` be a pivotal category and `X : Center C`, with half-braiding `β`. A strand `B` of `C` can
be led around `X`: open the pair `Bᘁ ⊗ B` to the right of `X`, move `X` past `Bᘁ` with `β Bᘁ`,
apply a morphism `g : X.1 ⊗ B ⟶ B ⊗ N`, and close `Bᘁ` against `B`. The result
`CategoryTheory.Center.encircle X g : X.1 ⟶ N` is a partial trace of `g` which uses the
half-braiding of `X`. Leading the strand around in the other direction, a morphism
`g : B ⊗ X.1 ⟶ N ⊗ B` has a partial trace `CategoryTheory.Center.coencircle X g : X.1 ⟶ N`, built
from `β B`.

Both operations are natural in `X` and `N` and dinatural in `B`. Encircling by a tensor product is
encircling by one factor and then by the other. Encircling by `B` itself, that is, applying
`encircle` to `f ▷ B` for `f : X.1 ⟶ B`, precomposes `f` with the *inverse* twist of `X`, for the
twist `TauCeti.balancedOfBraidedPivotal (Center C)`.

These operations give the rotation `CategoryTheory.Center.rotate X` from `X.1 ⟶ A ⊗ Y` to
`X.1 ⟶ Y ⊗ A`, with inverse `CategoryTheory.Center.rotateInv X`. Rotating `A` and then `Y`
precomposes with the inverse twist. For the unit object of the centre, `rotate` is
`TauCeti.pivotalRotate`, as shown in
`TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Center`.

## Main declarations

* `CategoryTheory.Center.encircle` and `CategoryTheory.Center.coencircle`: the two partial traces;
* `CategoryTheory.Center.encircle_tensor` and `CategoryTheory.Center.coencircle_tensor`:
  encircling by a tensor product;
* `CategoryTheory.Center.encircle_whiskerRight`: encircling `f : X.1 ⟶ B` by `B` is precomposition
  with the inverse twist;
* `CategoryTheory.Center.rotateEquiv`: the rotation `(X.1 ⟶ A ⊗ Y) ≃ (X.1 ⟶ Y ⊗ A)`;
* `CategoryTheory.Center.rotate_rotate`: rotating both factors is precomposition with the inverse
  twist.

## References

* S.-H. Ng, P. Schauenburg, *Congruence subgroups and generalized Frobenius–Schur indicators*,
  Comm. Math. Phys. **300** (2010), 1–46, [arXiv:0806.2493](https://arxiv.org/abs/0806.2493), §2,
  for the use of these diagrams in the operators `E_{X,V}^{(m,l)}`, and the proofs of Lemmas 2.5
  and 2.7
-/

public section

open CategoryTheory MonoidalCategory ExactPairing TauCeti

universe v u

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  (X : Center C)

/-- The partial trace over `B` of a morphism `g : X.1 ⊗ B ⟶ B ⊗ N`, for `X` in the centre: open
`Bᘁ ⊗ B` with the coevaluation of the pivotal pairing, move `X` past `Bᘁ` with its half-braiding,
apply `g`, and close `Bᘁ ⊗ B` with the evaluation. -/
noncomputable def encircle {B N : C} (g : X.1 ⊗ B ⟶ B ⊗ N) : X.1 ⟶ N :=
  𝟙 _ ⊗≫ X.1 ◁ @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫
    (X.2.β Bᘁ).hom ▷ B ⊗≫ Bᘁ ◁ g ⊗≫ ε_ B Bᘁ ▷ N ⊗≫ 𝟙 _

/-- The defining formula of `encircle`. -/
theorem encircle_def {B N : C} (g : X.1 ⊗ B ⟶ B ⊗ N) :
    encircle X g = 𝟙 _ ⊗≫ X.1 ◁ @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫
      (X.2.β Bᘁ).hom ▷ B ⊗≫ Bᘁ ◁ g ⊗≫ ε_ B Bᘁ ▷ N ⊗≫ 𝟙 _ :=
  (rfl)

/-- The formula of `encircle` with explicit associators and unitors. -/
theorem encircle_eq {B N : C} (g : X.1 ⊗ B ⟶ B ⊗ N) :
    encircle X g = (ρ_ X.1).inv ≫
      X.1 ◁ @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B) ≫
        (α_ X.1 Bᘁ B).inv ≫ (X.2.β Bᘁ).hom ▷ B ≫ (α_ (Bᘁ : C) X.1 B).hom ≫ Bᘁ ◁ g ≫
          (α_ (Bᘁ : C) B N).inv ≫ ε_ B Bᘁ ▷ N ≫ (λ_ N).hom := by
  rw [encircle_def]
  monoidal

/-- The partial trace over `B` of a morphism `g : B ⊗ X.1 ⟶ N ⊗ B`, for `X` in the centre: open
`B ⊗ Bᘁ` with the coevaluation, move `X` past `B` with its half-braiding, apply `g`, and close
`B ⊗ Bᘁ` with the evaluation of the pivotal pairing. -/
noncomputable def coencircle {B N : C} (g : B ⊗ X.1 ⟶ N ⊗ B) : X.1 ⟶ N :=
  𝟙 _ ⊗≫ X.1 ◁ η_ B Bᘁ ⊗≫ (X.2.β B).hom ▷ Bᘁ ⊗≫ g ▷ Bᘁ ⊗≫
    N ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫ 𝟙 _

/-- The defining formula of `coencircle`. -/
theorem coencircle_def {B N : C} (g : B ⊗ X.1 ⟶ N ⊗ B) :
    coencircle X g = 𝟙 _ ⊗≫ X.1 ◁ η_ B Bᘁ ⊗≫ (X.2.β B).hom ▷ Bᘁ ⊗≫ g ▷ Bᘁ ⊗≫
      N ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫ 𝟙 _ :=
  (rfl)

/-- `encircle` is natural in the target. -/
theorem encircle_comp_whiskerLeft {B N N' : C} (g : X.1 ⊗ B ⟶ B ⊗ N) (h : N ⟶ N') :
    encircle X (g ≫ B ◁ h) = encircle X g ≫ h := by
  rw [encircle_def, encircle_def]
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫
        (X.2.β Bᘁ).hom ▷ B ⊗≫ Bᘁ ◁ g ⊗≫ ((Bᘁ ⊗ B) ◁ h ≫ ε_ B Bᘁ ▷ N') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- `coencircle` is natural in the target. -/
theorem coencircle_comp_whiskerRight {B N N' : C} (g : B ⊗ X.1 ⟶ N ⊗ B) (h : N ⟶ N') :
    coencircle X (g ≫ h ▷ B) = coencircle X g ≫ h := by
  rw [coencircle_def, coencircle_def]
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ η_ B Bᘁ ⊗≫ (X.2.β B).hom ▷ Bᘁ ⊗≫ g ▷ Bᘁ ⊗≫
        (h ▷ (B ⊗ Bᘁ) ≫ N' ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B)) ⊗≫
          𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable {X} in
/-- `encircle` is natural in the object of the centre. -/
theorem encircle_f_whiskerRight_comp {Z : Center C} (a : Z ⟶ X) {B N : C}
    (g : X.1 ⊗ B ⟶ B ⊗ N) : encircle Z (a.f ▷ B ≫ g) = a.f ≫ encircle X g := by
  rw [encircle_def, encircle_def]
  calc
    _ = 𝟙 _ ⊗≫ Z.1 ◁ @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫
        ((Z.2.β Bᘁ).hom ≫ Bᘁ ◁ a.f) ▷ B ⊗≫ Bᘁ ◁ g ⊗≫ ε_ B Bᘁ ▷ N ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Z.1 ◁ @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B) ≫
          a.f ▷ (Bᘁ ⊗ B)) ⊗≫
        (X.2.β Bᘁ).hom ▷ B ⊗≫ Bᘁ ◁ g ⊗≫ ε_ B Bᘁ ▷ N ⊗≫ 𝟙 _ := by rw [← a.comm]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable {X} in
/-- `coencircle` is natural in the object of the centre. -/
theorem coencircle_whiskerLeft_f_comp {Z : Center C} (a : Z ⟶ X) {B N : C}
    (g : B ⊗ X.1 ⟶ N ⊗ B) : coencircle Z (B ◁ a.f ≫ g) = a.f ≫ coencircle X g := by
  rw [coencircle_def, coencircle_def]
  calc
    _ = 𝟙 _ ⊗≫ Z.1 ◁ η_ B Bᘁ ⊗≫ ((Z.2.β B).hom ≫ B ◁ a.f) ▷ Bᘁ ⊗≫ g ▷ Bᘁ ⊗≫
        N ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Z.1 ◁ η_ B Bᘁ ≫ a.f ▷ (B ⊗ Bᘁ)) ⊗≫ (X.2.β B).hom ▷ Bᘁ ⊗≫ g ▷ Bᘁ ⊗≫
        N ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫ 𝟙 _ := by
      rw [← a.comm]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Computing `encircle` with an object `D` in place of `B'ᘁ`: if `δ : B'ᘁ ⟶ D` carries the
evaluation of `B'`, restricted along `a : B ⟶ B'`, to `e`, then `δ` can be moved to the
coevaluation. -/
private theorem encircle_comp_whiskerRight_eq {B B' D N : C} (δ : (B'ᘁ : C) ⟶ D)
    (e : D ⊗ B ⟶ 𝟙_ C) (a : B ⟶ B') (h : B'ᘁ ◁ a ≫ ε_ B' B'ᘁ = δ ▷ B ≫ e)
    (g : X.1 ⊗ B' ⟶ B ⊗ N) :
    encircle X (g ≫ a ▷ N) =
      𝟙 _ ⊗≫ X.1 ◁ (@ExactPairing.coevaluation C _ _ B'ᘁ B' (pivotalExactPairing B') ≫ δ ▷ B') ⊗≫
        (X.2.β D).hom ▷ B' ⊗≫ D ◁ g ⊗≫ e ▷ N ⊗≫ 𝟙 _ := by
  rw [encircle_def]
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ @ExactPairing.coevaluation C _ _ B'ᘁ B' (pivotalExactPairing B') ⊗≫
        (X.2.β B'ᘁ).hom ▷ B' ⊗≫ B'ᘁ ◁ g ⊗≫ (B'ᘁ ◁ a ≫ ε_ B' B'ᘁ) ▷ N ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ @ExactPairing.coevaluation C _ _ B'ᘁ B' (pivotalExactPairing B') ⊗≫
        (X.2.β B'ᘁ).hom ▷ B' ⊗≫ (B'ᘁ ◁ g ≫ δ ▷ (B ⊗ N)) ⊗≫ e ▷ N ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ @ExactPairing.coevaluation C _ _ B'ᘁ B' (pivotalExactPairing B') ⊗≫
        ((X.2.β B'ᘁ).hom ≫ δ ▷ X.1) ▷ B' ⊗≫ D ◁ g ⊗≫ e ▷ N ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← X.2.naturality]; monoidal

/-- Computing `coencircle` with an object `D` in place of `B'ᘁ`. -/
private theorem coencircle_comp_whiskerLeft_eq {B B' D N : C} (δ : (B'ᘁ : C) ⟶ D)
    (e : B ⊗ D ⟶ 𝟙_ C) (a : B ⟶ B')
    (h : a ▷ B'ᘁ ≫ @ExactPairing.evaluation C _ _ B'ᘁ B' (pivotalExactPairing B') = B ◁ δ ≫ e)
    (g : B' ⊗ X.1 ⟶ N ⊗ B) :
    coencircle X (g ≫ N ◁ a) =
      𝟙 _ ⊗≫ X.1 ◁ (η_ B' B'ᘁ ≫ B' ◁ δ) ⊗≫ (X.2.β B').hom ▷ D ⊗≫ g ▷ D ⊗≫ N ◁ e ⊗≫ 𝟙 _ := by
  rw [coencircle_def]
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ η_ B' B'ᘁ ⊗≫ (X.2.β B').hom ▷ B'ᘁ ⊗≫ g ▷ B'ᘁ ⊗≫
        N ◁ (a ▷ B'ᘁ ≫ @ExactPairing.evaluation C _ _ B'ᘁ B' (pivotalExactPairing B')) ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ η_ B' B'ᘁ ⊗≫ (X.2.β B').hom ▷ B'ᘁ ⊗≫
        (g ▷ B'ᘁ ≫ (N ⊗ B) ◁ δ) ⊗≫ N ◁ e ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ η_ B' B'ᘁ ⊗≫ ((X.2.β B').hom ▷ B'ᘁ ≫ (B' ⊗ X.1) ◁ δ) ⊗≫
        g ▷ D ⊗≫ N ◁ e ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- `encircle` is dinatural in the encircling object. -/
theorem encircle_comp_whiskerRight {B B' N : C} (a : B ⟶ B') (g : X.1 ⊗ B' ⟶ B ⊗ N) :
    encircle X (g ≫ a ▷ N) = encircle X (X.1 ◁ a ≫ g) := by
  rw [encircle_comp_whiskerRight_eq X (aᘁ) (ε_ B Bᘁ) a (rightAdjointMate_comp_evaluation a).symm,
    pivotalExactPairing_coevaluation_comp_rightAdjointMate_whiskerRight, encircle_def]
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫
        ((X.1 ⊗ Bᘁ) ◁ a ≫ (X.2.β Bᘁ).hom ▷ B') ⊗≫ Bᘁ ◁ g ⊗≫ ε_ B Bᘁ ▷ N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- `coencircle` is dinatural in the encircling object. -/
theorem coencircle_comp_whiskerLeft {B B' N : C} (a : B ⟶ B') (g : B' ⊗ X.1 ⟶ N ⊗ B) :
    coencircle X (g ≫ N ◁ a) = coencircle X (a ▷ X.1 ≫ g) := by
  have h : a ▷ B'ᘁ ≫ @ExactPairing.evaluation C _ _ B'ᘁ B' (pivotalExactPairing B') =
      B ◁ aᘁ ≫ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) := by
    rw [pivotalExactPairing_evaluation, pivotalExactPairing_evaluation,
      whiskerLeft_rightAdjointMate_comp_pivotalIsoApp_hom_whiskerRight]
  rw [coencircle_comp_whiskerLeft_eq X (aᘁ) _ a h, coevaluation_comp_rightAdjointMate,
    coencircle_def]
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ η_ B Bᘁ ⊗≫ (X.1 ◁ a ≫ (X.2.β B').hom) ▷ Bᘁ ⊗≫ g ▷ Bᘁ ⊗≫
        N ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [X.2.naturality]; monoidal

attribute [-instance] hasRightDualUnit in
/-- Encircling by the unit object changes only unitors. -/
theorem encircle_unit {N : C} (g : X.1 ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ N) :
    encircle X g = (ρ_ X.1).inv ≫ g ≫ (λ_ N).hom := by
  have hη : @ExactPairing.coevaluation C _ _ (𝟙_ C)ᘁ (𝟙_ C) (pivotalExactPairing (𝟙_ C)) ≫
      ((ρ_ _).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ) ▷ 𝟙_ C = (λ_ (𝟙_ C)).inv := by
    have h := leftDim_unit (C := C)
    rw [← leftTrace_id, leftTrace_def] at h
    calc
      _ = (@ExactPairing.coevaluation C _ _ (𝟙_ C)ᘁ (𝟙_ C) (pivotalExactPairing (𝟙_ C)) ≫
          (𝟙_ C)ᘁ ◁ 𝟙 (𝟙_ C) ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ) ≫ (λ_ (𝟙_ C)).inv := by monoidal
      _ = _ := by rw [h, Category.id_comp]
  have h := encircle_comp_whiskerRight_eq X ((ρ_ (𝟙_ C)ᘁ).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ) (λ_ _).hom
    (𝟙 (𝟙_ C)) (by monoidal) g
  rw [id_whiskerRight, Category.comp_id, hη, HalfBraiding.β_tensorUnit_hom] at h
  rw [h]
  monoidal

attribute [-instance] hasRightDualUnit in
/-- Encircling by the unit object in the other direction changes only unitors. -/
theorem coencircle_unit {N : C} (g : 𝟙_ C ⊗ X.1 ⟶ N ⊗ 𝟙_ C) :
    coencircle X g = (λ_ X.1).inv ≫ g ≫ (ρ_ N).hom := by
  let e := @ExactPairing.evaluation C _ _ (𝟙_ C)ᘁ (𝟙_ C) (pivotalExactPairing (𝟙_ C))
  have hη : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ 𝟙_ C ◁ ((λ_ _).inv ≫ e) = (λ_ (𝟙_ C)).inv := by
    have h := rightDim_unit (C := C)
    rw [← rightTrace_id, rightTrace_def] at h
    calc
      _ = (η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ 𝟙 (𝟙_ C) ▷ (𝟙_ C)ᘁ ≫ e) ≫ (λ_ (𝟙_ C)).inv := by monoidal
      _ = _ := by rw [h, Category.id_comp]
  have h := coencircle_comp_whiskerLeft_eq X ((λ_ (𝟙_ C)ᘁ).inv ≫ e) (λ_ _).hom
    (𝟙 (𝟙_ C)) (by simp [e]) g
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, hη, HalfBraiding.β_tensorUnit_hom] at h
  rw [h]
  monoidal

/-- **Encircling by a tensor product** is encircling by the first factor and then by the second. -/
theorem encircle_tensor {A B M N : C} (g : X.1 ⊗ A ⟶ A ⊗ M) (h : M ⊗ B ⟶ B ⊗ N) :
    encircle X ((α_ X.1 A B).inv ≫ g ▷ B ≫ (α_ A M B).hom ≫ A ◁ h ≫ (α_ A B N).inv) =
      encircle X (encircle X g ▷ B ≫ h) := by
  have H := encircle_comp_whiskerRight_eq X (rightDualTensorIso A B).hom (ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ))
    (𝟙 (A ⊗ B)) (by rw [MonoidalCategory.whiskerLeft_id, Category.id_comp,
      rightDualTensorIso_hom_whiskerRight_evaluation])
    ((α_ X.1 A B).inv ≫ g ▷ B ≫ (α_ A M B).hom ≫ A ◁ h ≫ (α_ A B N).inv)
  rw [id_whiskerRight, Category.comp_id, pivotalExactPairing_tensor_coevaluation,
    @ExactPairing.tensor_coevaluation C _ _ _ _ _ _ (pivotalExactPairing B)
      (pivotalExactPairing A), ExactPairing.tensor_evaluation, X.2.monoidal] at H
  rw [H, encircle_def X (encircle X g ▷ B ≫ h), encircle_def X g]
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫
        ((X.1 ⊗ Bᘁ) ◁ @ExactPairing.coevaluation C _ _ Aᘁ A (pivotalExactPairing A) ≫
          (X.2.β Bᘁ).hom ▷ (Aᘁ ⊗ A)) ▷ B ⊗≫ Bᘁ ◁ (X.2.β Aᘁ).hom ▷ A ▷ B ⊗≫
        Bᘁ ◁ Aᘁ ◁ g ▷ B ⊗≫ Bᘁ ◁ ((Aᘁ ⊗ A) ◁ h ≫ ε_ A Aᘁ ▷ (B ⊗ N)) ⊗≫
        ε_ B Bᘁ ▷ N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange, whisker_exchange]; monoidal

/-- Encircling by a tensor product in the other direction is encircling by the second factor and
then by the first. -/
theorem coencircle_tensor {A B M N : C} (g : B ⊗ X.1 ⟶ M ⊗ B) (h : A ⊗ M ⟶ N ⊗ A) :
    coencircle X ((α_ A B X.1).hom ≫ A ◁ g ≫ (α_ A M B).inv ≫ h ▷ B ≫ (α_ N A B).hom) =
      coencircle X (A ◁ coencircle X g ≫ h) := by
  have H := coencircle_comp_whiskerLeft_eq X (rightDualTensorIso A B).hom _
    (𝟙 (A ⊗ B)) (by rw [id_whiskerRight, Category.id_comp, pivotalExactPairing_tensor_evaluation])
    ((α_ A B X.1).hom ≫ A ◁ g ≫ (α_ A M B).inv ≫ h ▷ B ≫ (α_ N A B).hom)
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id,
    coevaluation_comp_whiskerLeft_rightDualTensorIso_hom, ExactPairing.tensor_coevaluation,
    @ExactPairing.tensor_evaluation C _ _ _ _ _ _ (pivotalExactPairing B)
      (pivotalExactPairing A), X.2.monoidal] at H
  rw [H, coencircle_def X (A ◁ coencircle X g ≫ h), coencircle_def X g]
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ η_ A Aᘁ ⊗≫
        ((X.1 ⊗ A) ◁ η_ B Bᘁ ≫ (X.2.β A).hom ▷ (B ⊗ Bᘁ)) ▷ Aᘁ ⊗≫
        A ◁ (X.2.β B).hom ▷ Bᘁ ▷ Aᘁ ⊗≫ A ◁ g ▷ Bᘁ ▷ Aᘁ ⊗≫
        (h ▷ (B ⊗ Bᘁ) ≫
          (N ⊗ A) ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B)) ▷ Aᘁ ⊗≫
        N ◁ @ExactPairing.evaluation C _ _ Aᘁ A (pivotalExactPairing A) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ η_ A Aᘁ ⊗≫
        ((X.2.β A).hom ▷ 𝟙_ C ≫ (A ⊗ X.1) ◁ η_ B Bᘁ) ▷ Aᘁ ⊗≫
        A ◁ (X.2.β B).hom ▷ Bᘁ ▷ Aᘁ ⊗≫ A ◁ g ▷ Bᘁ ▷ Aᘁ ⊗≫
        ((A ⊗ M) ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ≫
          h ▷ 𝟙_ C) ▷ Aᘁ ⊗≫
        N ◁ @ExactPairing.evaluation C _ _ Aᘁ A (pivotalExactPairing A) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (X.2.β A).hom, whisker_exchange h]
    _ = _ := by monoidal

/-- **Encircling `f : X.1 ⟶ B` by `B` itself** precomposes `f` with the inverse twist of `X`, for
the twist of the centre induced by its braiding and its pivotal structure. -/
theorem encircle_whiskerRight {B : C} (f : X.1 ⟶ B) :
    encircle X (f ▷ B) = ((balancedOfBraidedPivotal (Center C)).twist.inv.app X).f ≫ f := by
  have h := encircle_comp_whiskerRight X f (𝟙 (X.1 ⊗ B))
  rw [Category.id_comp, Category.comp_id] at h
  have h' := encircle_comp_whiskerLeft X (𝟙 (X.1 ⊗ X.1)) f
  rw [Category.id_comp] at h'
  rw [h, h', balancedOfBraidedPivotal_twist_inv_app_f, encircle_eq]
  simp

section Rotate

/-- The *rotation* of `f : X.1 ⟶ A ⊗ Y` to a morphism `X.1 ⟶ Y ⊗ A`, for `X` in the centre: the
strand `A` is led around `X` from the left to the right. -/
noncomputable def rotate {A Y : C} (f : X.1 ⟶ A ⊗ Y) : X.1 ⟶ Y ⊗ A :=
  encircle X (f ▷ A ≫ (α_ A Y A).hom)

/-- The defining formula of `rotate`. -/
theorem rotate_def {A Y : C} (f : X.1 ⟶ A ⊗ Y) :
    rotate X f = encircle X (f ▷ A ≫ (α_ A Y A).hom) :=
  (rfl)

/-- The rotation of `f : X.1 ⟶ Y ⊗ A` to a morphism `X.1 ⟶ A ⊗ Y`, leading the strand `A` around
`X` from the right to the left. -/
noncomputable def rotateInv {A Y : C} (f : X.1 ⟶ Y ⊗ A) : X.1 ⟶ A ⊗ Y :=
  coencircle X (A ◁ f ≫ (α_ A Y A).inv)

/-- The defining formula of `rotateInv`. -/
theorem rotateInv_def {A Y : C} (f : X.1 ⟶ Y ⊗ A) :
    rotateInv X f = coencircle X (A ◁ f ≫ (α_ A Y A).inv) :=
  (rfl)

/-- Rotating `A` and then `Y` precomposes with the inverse twist of `X`. -/
theorem rotate_rotate {A Y : C} (f : X.1 ⟶ A ⊗ Y) :
    rotate X (rotate X f) =
      ((balancedOfBraidedPivotal (Center C)).twist.inv.app X).f ≫ f := by
  rw [rotate_def, rotate_def, ← encircle_tensor, ← encircle_whiskerRight]
  congr 1
  monoidal

/-- Leading a strand around `X` from the right to the left and then back changes nothing. -/
@[simp]
theorem rotate_rotateInv {A Y : C} (f : X.1 ⟶ Y ⊗ A) : rotate X (rotateInv X f) = f := by
  have hβ : (X.2.β (Aᘁ ⊗ A)).hom ≫ ε_ A Aᘁ ▷ X.1 =
      X.1 ◁ ε_ A Aᘁ ≫ (ρ_ X.1).hom ≫ (λ_ X.1).inv := by
    rw [← X.2.naturality, HalfBraiding.β_tensorUnit_hom]
  rw [X.2.monoidal] at hβ
  let c := @ExactPairing.coevaluation C _ _ Aᘁ A (pivotalExactPairing A)
  let e := @ExactPairing.evaluation C _ _ Aᘁ A (pivotalExactPairing A)
  have hce : A ◁ c ⊗≫ e ▷ A = ⊗𝟙.hom :=
    @coevaluation_evaluation'' C _ _ Aᘁ A (pivotalExactPairing A)
  rw [rotate_def, rotateInv_def, encircle_def, coencircle_def]
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ c ⊗≫ ((X.2.β Aᘁ).hom ▷ (𝟙_ C) ≫ (Aᘁ ⊗ X.1) ◁ η_ A Aᘁ) ▷ A ⊗≫
        Aᘁ ◁ (X.2.β A).hom ▷ Aᘁ ▷ A ⊗≫
        ((Aᘁ ⊗ A) ◁ (f ▷ Aᘁ ▷ A ⊗≫ Y ◁ e ▷ A) ≫ ε_ A Aᘁ ▷ _) ⊗≫ 𝟙 _ := by
      simp only [c, e]; monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ c ⊗≫ X.1 ◁ Aᘁ ◁ η_ A Aᘁ ▷ A ⊗≫
        (((α_ _ _ _).inv ≫ (X.2.β Aᘁ).hom ▷ A ≫ (α_ _ _ _).hom ≫ Aᘁ ◁ (X.2.β A).hom ≫
          (α_ _ _ _).inv) ≫ ε_ A Aᘁ ▷ X.1) ▷ Aᘁ ▷ A ⊗≫ f ▷ Aᘁ ▷ A ⊗≫ Y ◁ e ▷ A ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (X.2.β Aᘁ).hom, whisker_exchange (ε_ A Aᘁ)]; monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ c ⊗≫ X.1 ◁ (Aᘁ ◁ η_ A Aᘁ ⊗≫ ε_ A Aᘁ ▷ Aᘁ) ▷ A ⊗≫
        f ▷ Aᘁ ▷ A ⊗≫ Y ◁ e ▷ A ⊗≫ 𝟙 _ := by rw [hβ]; monoidal
    _ = 𝟙 _ ⊗≫ (X.1 ◁ c ≫ f ▷ (Aᘁ ⊗ A)) ⊗≫ Y ◁ e ▷ A ⊗≫ 𝟙 _ := by
      rw [coevaluation_evaluation'']; monoidal
    _ = f ⊗≫ Y ◁ (A ◁ c ⊗≫ e ▷ A) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = f := by rw [hce]; monoidal

/-- The twist of the centre is inverse to its inverse on underlying morphisms. -/
private theorem twist_hom_f_comp_twist_inv_f :
    ((balancedOfBraidedPivotal (Center C)).twist.hom.app X).f ≫
      ((balancedOfBraidedPivotal (Center C)).twist.inv.app X).f = 𝟙 X.1 := by
  have h := (balancedOfBraidedPivotal (Center C)).twist.hom_inv_id_app X
  exact congrArg Hom.f h

/-- The rotation is injective, because rotating twice is precomposition with an isomorphism. -/
private theorem rotate_injective (A Y : C) :
    Function.Injective (rotate X : (X.1 ⟶ A ⊗ Y) → (X.1 ⟶ Y ⊗ A)) := by
  intro f f' h
  have h2 := congrArg (fun g ↦ ((balancedOfBraidedPivotal (Center C)).twist.hom.app X).f ≫
    rotate X g) h
  simp only [rotate_rotate] at h2
  rw [← Category.assoc, ← Category.assoc, twist_hom_f_comp_twist_inv_f] at h2
  simpa using h2

/-- Leading a strand around `X` from the left to the right and then back changes nothing. -/
@[simp]
theorem rotateInv_rotate {A Y : C} (f : X.1 ⟶ A ⊗ Y) : rotateInv X (rotate X f) = f :=
  rotate_injective X A Y (rotate_rotateInv X _)

/-- The rotation as a bijection. -/
@[expose, simps]
noncomputable def rotateEquiv (A Y : C) : (X.1 ⟶ A ⊗ Y) ≃ (X.1 ⟶ Y ⊗ A) where
  toFun := rotate X
  invFun := rotateInv X
  left_inv := rotateInv_rotate X
  right_inv := rotate_rotateInv X

/-- The rotation is natural in the factor which stays in place. -/
theorem rotate_comp_whiskerLeft {A Y Y' : C} (f : X.1 ⟶ A ⊗ Y) (g : Y ⟶ Y') :
    rotate X (f ≫ A ◁ g) = rotate X f ≫ g ▷ A := by
  rw [rotate_def, rotate_def, ← encircle_comp_whiskerLeft]
  congr 1
  monoidal

/-- The rotation is natural in the factor which moves. -/
theorem rotate_comp_whiskerRight {A A' Y : C} (f : X.1 ⟶ A ⊗ Y) (a : A ⟶ A') :
    rotate X (f ≫ a ▷ Y) = rotate X f ≫ Y ◁ a := by
  have h : (f ≫ a ▷ Y) ▷ A' ≫ (α_ A' Y A').hom = (f ▷ A' ≫ (α_ A Y A').hom) ≫ a ▷ (Y ⊗ A') := by
    monoidal
  rw [rotate_def, rotate_def, h, encircle_comp_whiskerRight, ← encircle_comp_whiskerLeft,
    whisker_exchange_assoc]
  congr 1
  monoidal

variable {X} in
/-- The rotation is natural in the object of the centre. -/
theorem rotate_f_comp {Z : Center C} (a : Z ⟶ X) {A Y : C} (f : X.1 ⟶ A ⊗ Y) :
    rotate Z (a.f ≫ f) = a.f ≫ rotate X f := by
  rw [rotate_def, rotate_def, ← encircle_f_whiskerRight_comp, comp_whiskerRight, Category.assoc]

end Rotate

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- `encircle` is additive. -/
@[simp]
theorem encircle_add {B N : C} (g h : X.1 ⊗ B ⟶ B ⊗ N) :
    encircle X (g + h) = encircle X g + encircle X h := by
  simp [encircle_def, monoidalComp]

/-- `coencircle` is additive. -/
@[simp]
theorem coencircle_add {B N : C} (g h : B ⊗ X.1 ⟶ N ⊗ B) :
    coencircle X (g + h) = coencircle X g + coencircle X h := by
  simp [coencircle_def, monoidalComp]

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- `encircle` is `k`-linear. -/
@[simp]
theorem encircle_smul {B N : C} (c : k) (g : X.1 ⊗ B ⟶ B ⊗ N) :
    encircle X (c • g) = c • encircle X g := by
  simp [encircle_def, monoidalComp]

/-- `coencircle` is `k`-linear. -/
@[simp]
theorem coencircle_smul {B N : C} (c : k) (g : B ⊗ X.1 ⟶ N ⊗ B) :
    coencircle X (c • g) = c • coencircle X g := by
  simp [coencircle_def, monoidalComp]

end Linear

end CategoryTheory.Center
