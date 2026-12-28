/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Center.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Pivotal.ExactPairing
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Encircling an object of the Drinfeld centre by a strand

Let `C` be a pivotal category and `X : Center C`, with half-braiding `β`. A strand `B` of `C` can
be led around `X`: open the pair `Bᘁ ⊗ B` to the right of `X`, move `X` past `Bᘁ` with `β Bᘁ`,
apply a morphism `g : X.1 ⊗ B ⟶ B ⊗ N`, and close `Bᘁ` against `B`. The result
`CategoryTheory.Center.encircle X g : X.1 ⟶ N` is, by naturality of the half-braiding, the left
partial trace `TauCeti.leftPartialTrace` over `B` of `(β B)⁻¹ ≫ g`. This is taken as the
definition, and `CategoryTheory.Center.encircle_eq_coevaluation_comp` is the diagram just
described. Leading the strand around in the other direction, a morphism `g : B ⊗ X.1 ⟶ N ⊗ B` has a
partial trace `CategoryTheory.Center.coencircle X g : X.1 ⟶ N`, built from `β B`.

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
* `CategoryTheory.Center.encircle_eq_coevaluation_comp` and
  `CategoryTheory.Center.coencircle_eq_coevaluation_comp`: the diagrams of the two operations;
* `CategoryTheory.Center.encircle_tensorUnit` and `CategoryTheory.Center.coencircle_tensorUnit`: the
  two operations for the unit object of the centre;
* `CategoryTheory.Center.encircle_tensor` and `CategoryTheory.Center.coencircle_tensor`:
  encircling by a tensor product;
* `CategoryTheory.Center.encircle_eq_of_exactPairing` and
  `CategoryTheory.Center.coencircle_eq_of_exactPairing`: the diagrams of the two operations with an
  arbitrary right dual of `B` in place of `Bᘁ`;
* `CategoryTheory.Center.encircle_whiskerRight` and `CategoryTheory.Center.coencircle_whiskerLeft`:
  encircling `f : X.1 ⟶ B` by `B` is precomposition with the inverse twist, and in the other
  direction with the twist;
* `CategoryTheory.Center.rotateEquiv`: the rotation `(X.1 ⟶ A ⊗ Y) ≃ (X.1 ⟶ Y ⊗ A)`;
* `CategoryTheory.Center.rotate_rotate` and `CategoryTheory.Center.rotateInv_rotateInv`: rotating
  both factors is precomposition with the inverse twist, and in the other direction with the twist.

## References

* S.-H. Ng, P. Schauenburg, *Congruence subgroups and generalized Frobenius–Schur indicators*,
  Comm. Math. Phys. **300** (2010), 1–46, [arXiv:0806.2493](https://arxiv.org/abs/0806.2493), §2,
  where strands `V^⊗l` are led around `X` in this way to define the operators `E_{X,V}^{(m,l)}`
-/

public section

open CategoryTheory MonoidalCategory ExactPairing TauCeti

universe v u

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  (X : Center C)

/-- The partial trace over `B` of a morphism `g : X.1 ⊗ B ⟶ B ⊗ N`, for `X` in the centre: the
left partial trace over `B` of the composite `B ⊗ X.1 ⟶ X.1 ⊗ B ⟶ B ⊗ N` of the inverse
half-braiding of `X` and `g`. By `encircle_eq_coevaluation_comp` this leads a strand `B` around
`X`. -/
noncomputable def encircle {B N : C} (g : X.1 ⊗ B ⟶ B ⊗ N) : X.1 ⟶ N :=
  leftPartialTrace ((X.2.β B).inv ≫ g)

/-- The defining formula of `encircle`. -/
theorem encircle_def {B N : C} (g : X.1 ⊗ B ⟶ B ⊗ N) :
    encircle X g = leftPartialTrace ((X.2.β B).inv ≫ g) :=
  (rfl)

/-- The diagram of `encircle`: open `Bᘁ ⊗ B` to the right of `X` with the coevaluation of the
pivotal pairing, move `X` past `Bᘁ` with its half-braiding, apply `g`, and close `Bᘁ ⊗ B` with the
evaluation. -/
theorem encircle_eq_coevaluation_comp {B N : C} (g : X.1 ⊗ B ⟶ B ⊗ N) :
    encircle X g = (ρ_ X.1).inv ≫
      X.1 ◁ @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B) ≫
        (α_ X.1 Bᘁ B).inv ≫ (X.2.β Bᘁ).hom ▷ B ≫ (α_ (Bᘁ : C) X.1 B).hom ≫ Bᘁ ◁ g ≫
          (α_ (Bᘁ : C) B N).inv ≫ ε_ B Bᘁ ▷ N ≫ (λ_ N).hom := by
  let c := @ExactPairing.coevaluation C _ _ Bᘁ B (pivotalExactPairing B)
  -- Move `X` across the coevaluation by naturality of the half-braiding.
  have h : c ▷ X.1 ≫ (X.2.β (Bᘁ ⊗ B)).inv = (λ_ X.1).hom ≫ (ρ_ X.1).inv ≫ X.1 ◁ c := by
    rw [X.2.naturality_inv, HalfBraiding.β_tensorUnit_inv, Category.assoc]
  have h' : c ▷ X.1 ≫ (α_ _ _ _).hom ≫ Bᘁ ◁ (X.2.β B).inv =
      (λ_ X.1).hom ≫ (ρ_ X.1).inv ≫ X.1 ◁ c ≫ (α_ _ _ _).inv ≫ (X.2.β Bᘁ).hom ▷ B ≫
        (α_ _ _ _).hom :=
    calc
      _ = (c ▷ X.1 ≫ (X.2.β (Bᘁ ⊗ B)).inv) ≫ (α_ _ _ _).inv ≫ (X.2.β Bᘁ).hom ▷ B ≫
          (α_ _ _ _).hom := by simp [X.2.monoidal_inv]
      _ = _ := by rw [h]; simp only [Category.assoc]
  calc
    _ = (λ_ X.1).inv ≫ (c ▷ X.1 ≫ (α_ _ _ _).hom ≫ Bᘁ ◁ (X.2.β B).inv) ≫ Bᘁ ◁ g ≫
        (α_ (Bᘁ : C) B N).inv ≫ ε_ B Bᘁ ▷ N ≫ (λ_ N).hom := by
      rw [encircle_def, leftPartialTrace_def]
      simp only [c, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [h']; simp only [c, Category.assoc, Iso.inv_hom_id_assoc]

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

/-- The diagram of `coencircle`, with the associators and unitors written out. -/
theorem coencircle_eq_coevaluation_comp {B N : C} (g : B ⊗ X.1 ⟶ N ⊗ B) :
    coencircle X g = (ρ_ X.1).inv ≫ X.1 ◁ η_ B Bᘁ ≫ (α_ X.1 B Bᘁ).inv ≫ (X.2.β B).hom ▷ Bᘁ ≫
      g ▷ Bᘁ ≫ (α_ N B Bᘁ).hom ≫
        N ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ≫ (ρ_ N).hom := by
  rw [coencircle_def]
  monoidal

/-- `encircle` is natural in the target. -/
theorem encircle_comp_whiskerLeft {B N N' : C} (g : X.1 ⊗ B ⟶ B ⊗ N) (h : N ⟶ N') :
    encircle X (g ≫ B ◁ h) = encircle X g ≫ h := by
  rw [encircle_def, encircle_def, ← Category.assoc, leftPartialTrace_comp_whiskerLeft]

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
  have h : (Z.2.β B).inv ≫ a.f ▷ B = B ◁ a.f ≫ (X.2.β B).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← a.comm, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [encircle_def, encircle_def, reassoc_of% h, leftPartialTrace_whiskerLeft_comp]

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

/-- Computing `coencircle` with an object `D` in place of `B'ᘁ`: if `δ : B'ᘁ ⟶ D` carries the
evaluation of the pivotal pairing of `B'`, restricted along `a : B ⟶ B'`, to `e`, then `δ` can be
moved to the coevaluation. -/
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
  rw [encircle_def, encircle_def, ← Category.assoc, ← leftPartialTrace_whiskerRight_comp,
    X.2.naturality_inv_assoc]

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

/-- Encircling by the unit object changes only unitors. -/
@[simp]
theorem encircle_unit {N : C} (g : X.1 ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ N) :
    encircle X g = (ρ_ X.1).inv ≫ g ≫ (λ_ N).hom := by
  rw [encircle_def, leftPartialTrace_unit, HalfBraiding.β_tensorUnit_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The inverse half-braiding undoes the crossing of `coencircle` and leaves a closed loop. -/
private theorem coencircle_β_inv (B : C) :
    coencircle X (X.2.β B).inv = (ρ_ X.1).inv ≫ X.1 ◁ rightDim B ≫ (ρ_ X.1).hom := by
  rw [coencircle_def, ← rightTrace_id, rightTrace_def, id_whiskerRight, Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ X.1 ◁ η_ B Bᘁ ⊗≫ ((X.2.β B).hom ≫ (X.2.β B).inv) ▷ Bᘁ ⊗≫
        X.1 ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- Encircling by the unit object in the other direction changes only unitors. -/
@[simp]
theorem coencircle_unit {N : C} (g : 𝟙_ C ⊗ X.1 ⟶ N ⊗ 𝟙_ C) :
    coencircle X g = (λ_ X.1).inv ≫ g ≫ (ρ_ N).hom := by
  have hg : g = (X.2.β (𝟙_ C)).inv ≫ ((λ_ X.1).inv ≫ g ≫ (ρ_ N).hom) ▷ 𝟙_ C := by
    simp [HalfBraiding.β_tensorUnit_inv]
  conv_lhs => rw [hg]
  rw [coencircle_comp_whiskerRight, coencircle_β_inv, rightDim_unit,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, Category.id_comp]

/-- Encircling the unit object of the centre by `B` is a left partial trace over `B`. -/
theorem encircle_tensorUnit {B N : C} (g : 𝟙_ C ⊗ B ⟶ B ⊗ N) :
    encircle (𝟙_ (Center C)) g = leftPartialTrace ((ρ_ B).hom ≫ (λ_ B).inv ≫ g) := by
  have h : ((𝟙_ (Center C)).2.β B).inv = (ρ_ B).hom ≫ (λ_ B).inv := by
    rw [tensorUnit_β, Iso.trans_inv, Iso.symm_inv]
  exact (encircle_def (𝟙_ (Center C)) g).trans
    (congrArg leftPartialTrace ((congrArg (· ≫ g) h).trans (Category.assoc _ _ _)))

/-- Encircling the unit object of the centre by `B` in the other direction closes the strand `B` on
the right. -/
theorem coencircle_tensorUnit {B N : C} (g : B ⊗ 𝟙_ C ⟶ N ⊗ B) :
    coencircle (𝟙_ (Center C)) g = η_ B Bᘁ ≫ ((ρ_ B).inv ≫ g) ▷ Bᘁ ≫ (α_ N B Bᘁ).hom ≫
      N ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ≫ (ρ_ N).hom := by
  have h := coencircle_eq_coevaluation_comp (𝟙_ (Center C)) g
  rw [tensorUnit_β] at h
  refine h.trans ?_
  -- The underlying object of the unit of the centre is `𝟙_ C`, by definition.
  change (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ B Bᘁ ≫ (α_ (𝟙_ C) B Bᘁ).inv ≫
      (λ_ B ≪≫ (ρ_ B).symm).hom ▷ Bᘁ ≫ g ▷ Bᘁ ≫ (α_ N B Bᘁ).hom ≫
        N ◁ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ≫ (ρ_ N).hom = _
  simp only [Iso.trans_hom, Iso.symm_hom]
  monoidal

/-- **Encircling by a tensor product** is encircling by the first factor and then by the second. -/
theorem encircle_tensor {A B M N : C} (g : X.1 ⊗ A ⟶ A ⊗ M) (h : M ⊗ B ⟶ B ⊗ N) :
    encircle X ((α_ X.1 A B).inv ≫ g ▷ B ≫ (α_ A M B).hom ≫ A ◁ h ≫ (α_ A B N).inv) =
      encircle X (encircle X g ▷ B ≫ h) := by
  have H : (α_ A B X.1).inv ≫ ((X.2.β (A ⊗ B)).inv ≫ (α_ X.1 A B).inv ≫ g ▷ B ≫
      (α_ A M B).hom ≫ A ◁ h ≫ (α_ A B N).inv) ≫ (α_ A B N).hom =
      A ◁ (X.2.β B).inv ≫
        ((α_ A X.1 B).inv ≫ ((X.2.β A).inv ≫ g) ▷ B ≫ (α_ A M B).hom) ≫ A ◁ h := by
    simp [X.2.monoidal_inv]
  rw [encircle_def, leftPartialTrace_tensorObj, H, leftPartialTrace_whiskerLeft_comp,
    leftPartialTrace_comp_whiskerLeft, leftPartialTrace_whiskerRight, ← encircle_def,
    ← encircle_def]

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

/-- The diagram of `encircle` for an arbitrary right dual `D` of the strand `B`, with exact pairing
`p`: open `D ⊗ B` with the coevaluation of the swapped pairing `p.pivotalSwap` and close it with
the evaluation of `p`. -/
theorem encircle_eq_of_exactPairing {B D N : C} (p : ExactPairing B D) (g : X.1 ⊗ B ⟶ B ⊗ N) :
    encircle X g = (ρ_ X.1).inv ≫
      X.1 ◁ @ExactPairing.coevaluation C _ _ D B p.pivotalSwap ≫
        (α_ X.1 D B).inv ≫ (X.2.β D).hom ▷ B ≫ (α_ D X.1 B).hom ≫ D ◁ g ≫
          (α_ D B N).inv ≫ @ExactPairing.evaluation C _ _ B D p ▷ N ≫ (λ_ N).hom := by
  let d := rightDualIso p (HasRightDual.exact : ExactPairing B Bᘁ)
  have hd : d.inv ▷ B ≫ @ExactPairing.evaluation C _ _ B D p = ε_ B Bᘁ :=
    rightDualIso_inv_whiskerRight_evaluation _ _
  rw [encircle_eq_coevaluation_comp, pivotalSwap_coevaluation, ← hd]
  -- Slide the comparison `d.inv : Bᘁ ⟶ D` from the coevaluation to the evaluation.
  have hβ : X.1 ◁ d.inv ▷ B ≫ (α_ X.1 D B).inv ≫ (X.2.β D).hom ▷ B =
      (α_ X.1 (Bᘁ : C) B).inv ≫ (X.2.β Bᘁ).hom ▷ B ≫ d.inv ▷ X.1 ▷ B := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, X.2.naturality,
      comp_whiskerRight]
  simp only [d, MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight] at hβ ⊢
  rw [reassoc_of% hβ, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

/-- The diagram of `coencircle` for an arbitrary right dual `D` of the strand `B`, with exact
pairing `p`: open `B ⊗ D` with the coevaluation of `p` and close it with the evaluation of the
swapped pairing `p.pivotalSwap`. -/
theorem coencircle_eq_of_exactPairing {B D N : C} (p : ExactPairing B D) (g : B ⊗ X.1 ⟶ N ⊗ B) :
    coencircle X g = 𝟙 _ ⊗≫ X.1 ◁ @ExactPairing.coevaluation C _ _ B D p ⊗≫
      (X.2.β B).hom ▷ D ⊗≫ g ▷ D ⊗≫
        N ◁ @ExactPairing.evaluation C _ _ D B p.pivotalSwap ⊗≫ 𝟙 _ := by
  let d := rightDualIso p (HasRightDual.exact : ExactPairing B Bᘁ)
  have h := coencircle_comp_whiskerLeft_eq X d.inv
    (@ExactPairing.evaluation C _ _ D B p.pivotalSwap) (𝟙 B)
    (by rw [pivotalSwap_evaluation, whiskerLeft_inv_hom_assoc, id_whiskerRight, Category.id_comp]) g
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  have hc : η_ B Bᘁ ≫ B ◁ d.inv = @ExactPairing.coevaluation C _ _ B D p := by
    simp only [d, rightDualIso_inv, coevaluation_comp_rightMate, id_whiskerRight, Category.comp_id]
  rw [h, hc]

/-- For a morphism from `X` to the unit object, encircling by `B` is encircling by a right dual `D`
of `B` in the other direction. -/
theorem encircle_whiskerRight_unit_eq_coencircle {B D : C} (p : ExactPairing B D)
    (f : X.1 ⟶ 𝟙_ C) :
    encircle X (f ▷ B ≫ (λ_ B).hom ≫ (ρ_ B).inv) =
      coencircle X (D ◁ f ≫ (ρ_ D).hom ≫ (λ_ D).inv) := by
  rw [encircle_eq_of_exactPairing X p, coencircle_eq_of_exactPairing X p.pivotalSwap,
    pivotalSwap_pivotalSwap]
  monoidal

/-- **Encircling `f : X.1 ⟶ B` by `B` itself** precomposes `f` with the inverse twist of `X`, for
the twist of the centre induced by its braiding and its pivotal structure. -/
theorem encircle_whiskerRight {B : C} (f : X.1 ⟶ B) :
    encircle X (f ▷ B) = ((balancedOfBraidedPivotal (Center C)).twist.inv.app X).f ≫ f := by
  have h := encircle_comp_whiskerRight X f (𝟙 (X.1 ⊗ B))
  rw [Category.id_comp, Category.comp_id] at h
  have h' := encircle_comp_whiskerLeft X (𝟙 (X.1 ⊗ X.1)) f
  rw [Category.id_comp] at h'
  rw [h, h', balancedOfBraidedPivotal_twist_inv_app_f, encircle_eq_coevaluation_comp]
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
  rw [rotate_def, rotateInv_def, encircle_eq_coevaluation_comp, coencircle_def]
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

/-- The rotation is injective, because rotating twice is precomposition with an isomorphism. -/
private theorem rotate_injective (A Y : C) :
    Function.Injective (rotate X : (X.1 ⟶ A ⊗ Y) → (X.1 ⟶ Y ⊗ A)) := by
  intro f f' h
  have h₂ := congrArg (rotate X) h
  rw [rotate_rotate, rotate_rotate] at h₂
  -- The functor `forget C` turns the twist into an isomorphism of `C`; its inverse is, by
  -- definition, the field `f` of the inverse twist.
  exact (cancel_epi
    ((forget C).mapIso ((balancedOfBraidedPivotal (Center C)).twist.app X)).inv).1 h₂

/-- Leading a strand around `X` from the left to the right and then back changes nothing. -/
@[simp]
theorem rotateInv_rotate {A Y : C} (f : X.1 ⟶ A ⊗ Y) : rotateInv X (rotate X f) = f :=
  rotate_injective X A Y (rotate_rotateInv X _)

/-- Rotating `A` and then `Y` in the other direction precomposes with the twist of `X`. -/
theorem rotateInv_rotateInv {A Y : C} (f : X.1 ⟶ A ⊗ Y) :
    rotateInv X (rotateInv X f) =
      ((balancedOfBraidedPivotal (Center C)).twist.hom.app X).f ≫ f := by
  apply rotate_injective
  apply rotate_injective
  rw [rotate_rotateInv, rotate_rotateInv, rotate_rotate, ← Category.assoc, ← comp_f,
    Iso.inv_hom_id_app, id_f, Category.id_comp]

/-- **Encircling `f : X.1 ⟶ B` by `B` itself in the other direction** precomposes `f` with the
twist of `X`. -/
theorem coencircle_whiskerLeft {B : C} (f : X.1 ⟶ B) :
    coencircle X (B ◁ f) = ((balancedOfBraidedPivotal (Center C)).twist.hom.app X).f ≫ f := by
  -- Apply `rotateInv` twice to `f`, with a unit factor inserted; the second time moves the unit.
  have h : rotateInv X (f ≫ (λ_ B).inv) = coencircle X (B ◁ f) ≫ (ρ_ B).inv := by
    rw [rotateInv_def, ← coencircle_comp_whiskerRight]
    congr 1
    monoidal
  have h' := rotateInv_rotateInv X (f ≫ (λ_ B).inv)
  rw [h, rotateInv_def, coencircle_unit, ← Category.assoc _ f, ← cancel_mono (λ_ B).hom] at h'
  simpa using h'

/-- The rotation as a bijection. -/
noncomputable def rotateEquiv (A Y : C) : (X.1 ⟶ A ⊗ Y) ≃ (X.1 ⟶ Y ⊗ A) where
  toFun := rotate X
  invFun := rotateInv X
  left_inv := rotateInv_rotate X
  right_inv := rotate_rotateInv X

/-- The bijection `rotateEquiv` is `rotate`. -/
@[simp]
theorem rotateEquiv_apply {A Y : C} (f : X.1 ⟶ A ⊗ Y) : rotateEquiv X A Y f = rotate X f :=
  (rfl)

/-- The inverse of `rotateEquiv` is `rotateInv`. -/
@[simp]
theorem rotateEquiv_symm_apply {A Y : C} (f : X.1 ⟶ Y ⊗ A) :
    (rotateEquiv X A Y).symm f = rotateInv X f :=
  (rfl)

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

/-- The inverse rotation is natural in the factor which stays in place. -/
theorem rotateInv_comp_whiskerRight {A Y Y' : C} (f : X.1 ⟶ Y ⊗ A) (g : Y ⟶ Y') :
    rotateInv X (f ≫ g ▷ A) = rotateInv X f ≫ A ◁ g := by
  rw [← rotateInv_rotate X (rotateInv X f ≫ A ◁ g), rotate_comp_whiskerLeft, rotate_rotateInv]

/-- The inverse rotation is natural in the factor which moves. -/
theorem rotateInv_comp_whiskerLeft {A A' Y : C} (f : X.1 ⟶ Y ⊗ A) (a : A ⟶ A') :
    rotateInv X (f ≫ Y ◁ a) = rotateInv X f ≫ a ▷ Y := by
  rw [← rotateInv_rotate X (rotateInv X f ≫ a ▷ Y), rotate_comp_whiskerRight, rotate_rotateInv]

variable {X} in
/-- The inverse rotation is natural in the object of the centre. -/
theorem rotateInv_f_comp {Z : Center C} (a : Z ⟶ X) {A Y : C} (f : X.1 ⟶ Y ⊗ A) :
    rotateInv Z (a.f ≫ f) = a.f ≫ rotateInv X f := by
  rw [← rotateInv_rotate Z (a.f ≫ rotateInv X f), rotate_f_comp, rotate_rotateInv]

end Rotate

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- `encircle` is additive. -/
@[simp]
theorem encircle_add {B N : C} (g h : X.1 ⊗ B ⟶ B ⊗ N) :
    encircle X (g + h) = encircle X g + encircle X h := by
  simp [encircle_def]

/-- `coencircle` is additive. -/
@[simp]
theorem coencircle_add {B N : C} (g h : B ⊗ X.1 ⟶ N ⊗ B) :
    coencircle X (g + h) = coencircle X g + coencircle X h := by
  simp [coencircle_def, monoidalComp]

/-- The rotation is additive. -/
@[simp]
theorem rotate_add {A Y : C} (f g : X.1 ⟶ A ⊗ Y) :
    rotate X (f + g) = rotate X f + rotate X g := by
  simp [rotate_def]

/-- The inverse rotation is additive. -/
@[simp]
theorem rotateInv_add {A Y : C} (f g : X.1 ⟶ Y ⊗ A) :
    rotateInv X (f + g) = rotateInv X f + rotateInv X g := by
  simp [rotateInv_def]

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- `encircle` is `k`-linear. -/
@[simp]
theorem encircle_smul {B N : C} (c : k) (g : X.1 ⊗ B ⟶ B ⊗ N) :
    encircle X (c • g) = c • encircle X g := by
  simp [encircle_def]

/-- `coencircle` is `k`-linear. -/
@[simp]
theorem coencircle_smul {B N : C} (c : k) (g : B ⊗ X.1 ⟶ N ⊗ B) :
    coencircle X (c • g) = c • coencircle X g := by
  simp [coencircle_def, monoidalComp]

/-- The rotation is `k`-linear. -/
@[simp]
theorem rotate_smul {A Y : C} (c : k) (f : X.1 ⟶ A ⊗ Y) :
    rotate X (c • f) = c • rotate X f := by
  simp [rotate_def]

/-- The inverse rotation is `k`-linear. -/
@[simp]
theorem rotateInv_smul {A Y : C} (c : k) (f : X.1 ⟶ Y ⊗ A) :
    rotateInv X (c • f) = c • rotateInv X f := by
  simp [rotateInv_def]

end Linear

end CategoryTheory.Center
