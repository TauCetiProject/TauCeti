/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Retract
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Monoidal.Category

/-!
# Exact pairings of retracts

Let `P` be an exact pairing of `X` with `Y`, let `Z` be a retract of `X` and let `W` be a retract
of `Y`. If the idempotent of `Y` cutting out `W` is the mate of the idempotent of `X` cutting out
`Z`, then compressing the coevaluation and evaluation of `P` to `Z` and `W` gives an exact pairing
of `Z` with `W`. In an idempotent complete category such a retract `W` of `Y` always exists, so
retracts of dualizable objects are dualizable.

An exact pairing of `X` with `Y` also exhibits `X` as a retract of `(X ⊗ Y) ⊗ X`, and `Y` as a
retract of `Y ⊗ X ⊗ Y`, by the zigzag identities.

## Main declarations

* `CategoryTheory.ExactPairing.ofRetract`: the compressed pairing;
* `CategoryTheory.ExactPairing.ofRetract_coevaluation`,
  `CategoryTheory.ExactPairing.ofRetract_evaluation`: its coevaluation and evaluation;
* `CategoryTheory.ExactPairing.rightMate_ofRetract_i`,
  `CategoryTheory.ExactPairing.rightMate_ofRetract_r`: the mates of the inclusion of `Z` and of the
  retraction onto `Z` are the retraction onto `W` and the inclusion of `W`;
* `CategoryTheory.ExactPairing.exists_retract_rightMate_eq`: in an idempotent complete category,
  every retract `Z` of `X` has a matching retract `W` of `Y`;
* `CategoryTheory.ExactPairing.nonempty_hasRightDual_of_retract`,
  `CategoryTheory.ExactPairing.nonempty_hasLeftDual_of_retract`: in an idempotent complete category,
  every retract of `X` has a right dual and every retract of `Y` has a left dual;
* `CategoryTheory.ExactPairing.retractLeft`, `CategoryTheory.ExactPairing.retractRight`: `X` as a
  retract of `(X ⊗ Y) ⊗ X`, and `Y` as a retract of `Y ⊗ X ⊗ Y`.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y Z W : C}

/-- Next to the inclusion of `W`, the idempotent of `X` cutting out `Z` is absorbed by the
evaluation, since its mate is the idempotent of `Y` cutting out `W`. -/
private theorem i_tensorHom_idem_comp_evaluation (P : ExactPairing X Y) (h : Retract Z X)
    (k : Retract W Y) (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) :
    (k.i ⊗ₘ (h.r ≫ h.i)) ≫ ε_ X Y = (k.i ⊗ₘ 𝟙 X) ≫ ε_ X Y := by
  rw [tensorHom_def, Category.assoc, ← rightMate_comp_evaluation P P, hk,
    ← comp_whiskerRight_assoc, k.retract_assoc, tensorHom_id]

/-- Next to the inclusion of `Z`, the idempotent of `Y` cutting out `W` is absorbed by the
evaluation, since it is the mate of the idempotent of `X` cutting out `Z`. -/
private theorem idem_tensorHom_i_comp_evaluation (P : ExactPairing X Y) (h : Retract Z X)
    (k : Retract W Y) (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) :
    ((k.r ≫ k.i) ⊗ₘ h.i) ≫ ε_ X Y = (𝟙 Y ⊗ₘ h.i) ≫ ε_ X Y := by
  rw [tensorHom_def', Category.assoc, ← hk, rightMate_comp_evaluation P P,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h.retract_assoc, id_tensorHom]

/-- The compression of an exact pairing of `X` with `Y` to a retract `Z` of `X` and a retract `W`
of `Y`, when the idempotent of `Y` cutting out `W` is the mate of the idempotent of `X` cutting
out `Z`.

Not an instance: it depends on the chosen retractions. -/
@[instance_reducible]
def ofRetract (P : ExactPairing X Y) (h : Retract Z X) (k : Retract W Y)
    (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) : ExactPairing Z W where
  coevaluation' := η_ X Y ≫ (h.r ⊗ₘ k.r)
  evaluation' := (k.i ⊗ₘ h.i) ≫ ε_ X Y
  coevaluation_evaluation' := by
    have habsorb : ((k.i ⊗ₘ (h.r ≫ h.i)) ⊗ₘ k.r) ≫ ε_ X Y ▷ W =
        ((k.i ⊗ₘ 𝟙 X) ⊗ₘ k.r) ≫ ε_ X Y ▷ W := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom,
        i_tensorHom_idem_comp_evaluation P h k hk]
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      Quiver.Hom.whiskerLeft_tensorHom_associator_inv_tensorHom_whiskerRight_assoc, habsorb,
      Quiver.Hom.coevaluation_evaluation_tensorHom, k.retract_assoc]
  evaluation_coevaluation' := by
    have habsorb : (h.r ⊗ₘ ((k.r ≫ k.i) ⊗ₘ h.i)) ≫ Z ◁ ε_ X Y =
        (h.r ⊗ₘ (𝟙 Y ⊗ₘ h.i)) ≫ Z ◁ ε_ X Y := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom]
      simp only [idem_tensorHom_i_comp_evaluation P h k hk]
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      Quiver.Hom.tensorHom_whiskerRight_associator_hom_whiskerLeft_tensorHom_assoc, habsorb,
      Quiver.Hom.evaluation_coevaluation_tensorHom, h.retract_assoc]

/-- The coevaluation of a compressed pairing is the coevaluation followed by the two
retractions. -/
@[simp]
theorem ofRetract_coevaluation (P : ExactPairing X Y) (h : Retract Z X) (k : Retract W Y)
    (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) :
    @coevaluation C _ _ Z W (P.ofRetract h k hk) = η_ X Y ≫ (h.r ⊗ₘ k.r) := (rfl)

/-- The evaluation of a compressed pairing is the two inclusions followed by the evaluation. -/
@[simp]
theorem ofRetract_evaluation (P : ExactPairing X Y) (h : Retract Z X) (k : Retract W Y)
    (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) :
    @evaluation C _ _ Z W (P.ofRetract h k hk) = (k.i ⊗ₘ h.i) ≫ ε_ X Y := (rfl)

/-- The mate of the inclusion of `Z` into `X`, with respect to the compressed pairing and the
original one, is the retraction of `Y` onto `W`. -/
@[simp]
theorem rightMate_ofRetract_i (P : ExactPairing X Y) (h : Retract Z X) (k : Retract W Y)
    (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) :
    rightMate (P.ofRetract h k hk) P h.i = k.r := by
  let := P.ofRetract h k hk
  refine rightHom_ext (X := Z) ?_
  rw [rightMate_comp_evaluation, ofRetract_evaluation, whiskerRight_comp_tensorHom_assoc,
    idem_tensorHom_i_comp_evaluation P h k hk, id_tensorHom]

/-- The mate of the retraction of `X` onto `Z`, with respect to the original pairing and the
compressed one, is the inclusion of `W` into `Y`. -/
@[simp]
theorem rightMate_ofRetract_r (P : ExactPairing X Y) (h : Retract Z X) (k : Retract W Y)
    (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) :
    rightMate P (P.ofRetract h k hk) h.r = k.i := by
  refine rightHom_ext (X := X) ?_
  rw [rightMate_comp_evaluation, ofRetract_evaluation, whiskerLeft_comp_tensorHom_assoc,
    i_tensorHom_idem_comp_evaluation P h k hk, tensorHom_id]

/-- In an idempotent complete category, let `Z` be a retract of an object `X` with right dual `Y`.
The mate of the idempotent of `X` cutting out `Z` splits, so it cuts out a retract `W` of `Y`. By
`CategoryTheory.ExactPairing.ofRetract`, the object `W` is a right dual of `Z`. -/
theorem exists_retract_rightMate_eq [IsIdempotentComplete C] (P : ExactPairing X Y)
    (h : Retract Z X) : ∃ (W : C) (k : Retract W Y), rightMate P P (h.r ≫ h.i) = k.r ≫ k.i := by
  obtain ⟨W, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split Y
    (rightMate P P (h.r ≫ h.i)) (by rw [← comp_rightMate, Category.assoc, h.retract_assoc])
  exact ⟨W, ⟨i, r, hir⟩, hri.symm⟩

/-- In an idempotent complete category, every retract `Z` of an object `X` with right dual `Y` has a
right dual. -/
theorem nonempty_hasRightDual_of_retract [IsIdempotentComplete C] (P : ExactPairing X Y)
    (h : Retract Z X) : Nonempty (HasRightDual Z) := by
  obtain ⟨W, k, hk⟩ := P.exists_retract_rightMate_eq h
  let _ := P.ofRetract h k hk
  exact ⟨⟨W⟩⟩

/-- In an idempotent complete category, every retract `W` of an object `Y` with left dual `X` has a
left dual. -/
theorem nonempty_hasLeftDual_of_retract [IsIdempotentComplete C] (P : ExactPairing X Y)
    (k : Retract W Y) : Nonempty (HasLeftDual W) := by
  obtain ⟨Z, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X
    (leftMate P P (k.r ≫ k.i)) (by rw [← comp_leftMate, Category.assoc, k.retract_assoc])
  let _ := P.ofRetract ⟨i, r, hir⟩ k (by rw [hri, rightMate_leftMate])
  exact ⟨⟨Z⟩⟩

/-- An object `X` with a right dual `Y` is a retract of `(X ⊗ Y) ⊗ X`, through the coevaluation and
the evaluation. -/
def retractLeft (_ : ExactPairing X Y) : Retract X ((X ⊗ Y) ⊗ X) where
  i := (λ_ X).inv ≫ η_ X Y ▷ X
  r := (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom

@[simp]
theorem retractLeft_i (P : ExactPairing X Y) : P.retractLeft.i = (λ_ X).inv ≫ η_ X Y ▷ X := (rfl)

@[simp]
theorem retractLeft_r (P : ExactPairing X Y) :
    P.retractLeft.r = (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom := (rfl)

/-- An object `Y` with a left dual `X` is a retract of `Y ⊗ X ⊗ Y`, through the coevaluation and
the evaluation. -/
def retractRight (_ : ExactPairing X Y) : Retract Y (Y ⊗ X ⊗ Y) where
  i := (ρ_ Y).inv ≫ Y ◁ η_ X Y
  r := (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom

@[simp]
theorem retractRight_i (P : ExactPairing X Y) : P.retractRight.i = (ρ_ Y).inv ≫ Y ◁ η_ X Y := (rfl)

@[simp]
theorem retractRight_r (P : ExactPairing X Y) :
    P.retractRight.r = (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom := (rfl)

end CategoryTheory.ExactPairing
