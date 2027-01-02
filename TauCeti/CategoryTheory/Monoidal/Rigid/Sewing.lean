/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Sewing of functionals along an exact pairing

Let `(Y, X)` be an exact pairing in a monoidal category, with coevaluation `η : 𝟙 ⟶ Y ⊗ X` and
evaluation `ε : X ⊗ Y ⟶ 𝟙`. The **sewing** of functionals `F : A ⊗ Y ⟶ 𝟙` and
`G : X ⊗ Z ⟶ 𝟙` along the pairing (`TauCeti.ExactPairing.sewing`) inserts the coevaluation
between `A` and `Z` and applies `F ⊗ G`:

`A ⊗ Z ⟶ A ⊗ (Y ⊗ X) ⊗ Z ≅ (A ⊗ Y) ⊗ (X ⊗ Z) ⟶ 𝟙`.

A morphism `T : A ⟶ X` gives the functional `T ▷ Y ≫ ε` on `A ⊗ Y`, and sewing it with `G` is
`T ▷ Z ≫ G` (`TauCeti.ExactPairing.sewing_whiskerRight_comp_evaluation`). Dually, sewing `F` with
the functional `X ◁ U ≫ ε` of a morphism `U : Z ⟶ Y` is `A ◁ U ≫ F`
(`TauCeti.ExactPairing.sewing_whiskerLeft_comp_evaluation`). Both are the snake identities of the
pairing; in particular the evaluation is a unit for sewing on either side. Sewing along two
pairings is associative by the interchange law alone (`TauCeti.ExactPairing.sewing_assoc`).
Every functional on `A ⊗ Y` is the functional `T ▷ Y ≫ ε` of a morphism `T : A ⟶ X`, and every
functional on `X ⊗ Z` is `X ◁ U ≫ ε` for a morphism `U : Z ⟶ Y`
(`TauCeti.ExactPairing.exists_eq_whiskerRight_comp_evaluation`,
`TauCeti.ExactPairing.exists_eq_whiskerLeft_comp_evaluation`): these are the transposes of
`CategoryTheory.tensorRightHomEquiv` and `CategoryTheory.tensorLeftHomEquiv`. Dually, every
morphism `𝟙 ⟶ A ⊗ X` is `η ≫ T ▷ X` for a morphism `T : Y ⟶ A`, and every morphism `𝟙 ⟶ Y ⊗ Z` is
`η ≫ Y ◁ h` for a morphism `h : X ⟶ Z`
(`TauCeti.ExactPairing.exists_eq_coevaluation_comp_whiskerRight`,
`TauCeti.ExactPairing.exists_eq_coevaluation_comp_whiskerLeft`). In a category with zero morphisms,
the transposes `T`, `U` and `h` of nonzero morphisms are nonzero.

**Sewing into an input.** A functional `F` on `(X ⊗ W) ⊗ Z` records an operation with the two
inputs `X` and `W` and with `Z` in the place of the dual of its output, as the count of a pair of
pants does. Sewing a functional `G` on `A ⊗ Y` into its first input
(`TauCeti.ExactPairing.sewingFst`) inserts the coevaluation between `A` and `W ⊗ Z`:

`(A ⊗ W) ⊗ Z ≅ A ⊗ (W ⊗ Z) ⟶ A ⊗ (Y ⊗ X) ⊗ (W ⊗ Z) ≅ (A ⊗ Y) ⊗ ((X ⊗ W) ⊗ Z) ⟶ 𝟙`.

Sewing `G` into the second input of a functional `F` on `(W ⊗ X) ⊗ Z`
(`TauCeti.ExactPairing.sewingSnd`) inserts the coevaluation after `A`, in the place of the second
input, and needs no braiding. Sewing the functional of `T : A ⟶ X` into the first or
second input of `F` is `(T ▷ W) ▷ Z ≫ F` or `(W ◁ T) ▷ Z ≫ F`
(`TauCeti.ExactPairing.sewingFst_whiskerRight_comp_evaluation`,
`TauCeti.ExactPairing.sewingSnd_whiskerRight_comp_evaluation`), so the evaluation is a unit for
both. Sewing at different ends commutes: sewing into an input commutes with sewing at the output
(`TauCeti.ExactPairing.sewingFst_sewing`, `TauCeti.ExactPairing.sewingSnd_sewing`), and sewing
into the two inputs commutes (`TauCeti.ExactPairing.sewingFst_sewingSnd`). Sewing a sewn
functional `sewing G' G` into an input is sewing `G` and then `G'` into that input
(`TauCeti.ExactPairing.sewingFst_sewing_left`, `TauCeti.ExactPairing.sewingSnd_sewing_left`).

## Main definitions

* `TauCeti.ExactPairing.sewing`: the sewing of functionals on `A ⊗ Y` and `X ⊗ Z` along an exact
  pairing `(Y, X)` into a functional on `A ⊗ Z`.
* `TauCeti.ExactPairing.sewingFst` and `TauCeti.ExactPairing.sewingSnd`: the sewing of a functional
  on `A ⊗ Y` into the first or second input of a functional on `(X ⊗ W) ⊗ Z` or `(W ⊗ X) ⊗ Z`.

## Main results

* `TauCeti.ExactPairing.sewing_whiskerRight_comp_evaluation` and
  `TauCeti.ExactPairing.sewing_whiskerLeft_comp_evaluation`: sewing with the functional of a
  morphism composes with that morphism.
* `TauCeti.ExactPairing.sewing_evaluation_left` and `TauCeti.ExactPairing.sewing_evaluation_right`:
  the evaluation is a unit for sewing.
* `TauCeti.ExactPairing.sewing_assoc`: sewing is associative.
* `TauCeti.ExactPairing.exists_eq_whiskerRight_comp_evaluation` and
  `TauCeti.ExactPairing.exists_eq_whiskerLeft_comp_evaluation`: every functional is the functional
  of a morphism.
* `TauCeti.ExactPairing.exists_eq_coevaluation_comp_whiskerRight` and
  `TauCeti.ExactPairing.exists_eq_coevaluation_comp_whiskerLeft`: every morphism from the unit to
  `A ⊗ X` or to `Y ⊗ Z` is the coevaluation followed by a morphism on its left or right factor.
* `CategoryTheory.ExactPairing.exists_rightDual_hom_ne_zero` and
  `CategoryTheory.ExactPairing.exists_leftDual_hom_ne_zero`: for a right dual `Y` of `X`, nonzero
  morphisms `𝟙 ⟶ X ⊗ Z` and `𝟙 ⟶ Z ⊗ Y` give nonzero morphisms `Y ⟶ Z` and `X ⟶ Z`.
* `CategoryTheory.ExactPairing.exists_hom_rightDual_ne_zero` and
  `CategoryTheory.ExactPairing.exists_hom_leftDual_ne_zero`: nonzero morphisms `Z ⊗ X ⟶ 𝟙` and
  `Y ⊗ Z ⟶ 𝟙` give nonzero morphisms `Z ⟶ Y` and `Z ⟶ X`.
* `TauCeti.ExactPairing.sewingFst_whiskerRight_comp_evaluation` and
  `TauCeti.ExactPairing.sewingSnd_whiskerRight_comp_evaluation`: sewing the functional of a
  morphism into an input composes with that morphism on that input.
* `TauCeti.ExactPairing.sewingFst_sewing`, `TauCeti.ExactPairing.sewingSnd_sewing` and
  `TauCeti.ExactPairing.sewingFst_sewingSnd`: sewing at different ends commutes.
* `TauCeti.ExactPairing.sewingFst_sewing_left` and `TauCeti.ExactPairing.sewingSnd_sewing_left`:
  sewing a sewn functional into an input is sewing its pieces into that input in turn.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, on exact pairings and the snake identities.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

namespace ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The **sewing** of a functional `F` on `A ⊗ Y` and a functional `G` on `X ⊗ Z` along an exact
pairing `(Y, X)`: the functional on `A ⊗ Z` that inserts the coevaluation `𝟙 ⟶ Y ⊗ X` between `A`
and `Z` and applies `F ⊗ G`: `A ⊗ Z ⟶ A ⊗ (Y ⊗ X) ⊗ Z ≅ (A ⊗ Y) ⊗ (X ⊗ Z) ⟶ 𝟙`. -/
def sewing {A Y X Z : C} [ExactPairing Y X] (F : A ⊗ Y ⟶ 𝟙_ C) (G : X ⊗ Z ⟶ 𝟙_ C) :
    A ⊗ Z ⟶ 𝟙_ C :=
  (ρ_ A).inv ▷ Z ⊗≫ (A ◁ η_ Y X) ▷ Z ⊗≫ (F ⊗ₘ G) ≫ (λ_ _).hom

variable {A Y X Z : C} [ExactPairing Y X]

/-- The sewing inserts the coevaluation of the pairing and applies `F ⊗ G`. -/
lemma sewing_def (F : A ⊗ Y ⟶ 𝟙_ C) (G : X ⊗ Z ⟶ 𝟙_ C) :
    sewing F G = (ρ_ A).inv ▷ Z ⊗≫ (A ◁ η_ Y X) ▷ Z ⊗≫ (F ⊗ₘ G) ≫ (λ_ _).hom :=
  (rfl)

/-- **Sewing with the functional of a morphism on the left.** Sewing the functional
`T ▷ Y ≫ ε` of `T : A ⟶ X` with a functional `G` on `X ⊗ Z` is `T ▷ Z ≫ G`. -/
@[simp]
theorem sewing_whiskerRight_comp_evaluation (T : A ⟶ X) (G : X ⊗ Z ⟶ 𝟙_ C) :
    sewing (T ▷ Y ≫ ε_ Y X) G = T ▷ Z ≫ G := by
  rw [sewing_def]
  -- Pull `T` below the coevaluation; the remaining zigzag of `(Y, X)` is the identity of `X`.
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ η_ Y X ≫ T ▷ (Y ⊗ X)) ▷ Z ⊗≫ ε_ Y X ▷ X ▷ Z ⊗≫ G := by
      rw [tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ (T ▷ 𝟙_ _ ≫ X ◁ η_ Y X) ▷ Z ⊗≫ ε_ Y X ▷ X ▷ Z ⊗≫ G := by
      rw [whisker_exchange]
    _ = T ▷ Z ⊗≫ (X ◁ η_ Y X ⊗≫ ε_ Y X ▷ X) ▷ Z ⊗≫ G := by
      monoidal
    _ = T ▷ Z ≫ G := by
      rw [CategoryTheory.ExactPairing.coevaluation_evaluation'']
      monoidal

/-- **Sewing with the functional of a morphism on the right.** Sewing a functional `F` on `A ⊗ Y`
with the functional `X ◁ U ≫ ε` of `U : Z ⟶ Y` is `A ◁ U ≫ F`. -/
@[simp]
theorem sewing_whiskerLeft_comp_evaluation (F : A ⊗ Y ⟶ 𝟙_ C) (U : Z ⟶ Y) :
    sewing F (X ◁ U ≫ ε_ Y X) = A ◁ U ≫ F := by
  rw [sewing_def]
  -- Pull `U` above the coevaluation; the remaining zigzag of `(Y, X)` is the identity of `Y`.
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (η_ Y X ▷ Z ≫ (Y ⊗ X) ◁ U) ⊗≫ A ◁ Y ◁ ε_ Y X ⊗≫ F := by
      rw [tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (𝟙_ _ ◁ U ≫ η_ Y X ▷ Y) ⊗≫ A ◁ Y ◁ ε_ Y X ⊗≫ F := by
      rw [← whisker_exchange]
    _ = A ◁ U ⊗≫ A ◁ (η_ Y X ▷ Y ⊗≫ Y ◁ ε_ Y X) ⊗≫ F := by
      monoidal
    _ = A ◁ U ≫ F := by
      rw [CategoryTheory.ExactPairing.evaluation_coevaluation'']
      monoidal

/-- **The evaluation is a left unit for sewing.** Sewing the evaluation `X ⊗ Y ⟶ 𝟙` of the pairing
with a functional `G` on `X ⊗ Z` gives `G`. -/
@[simp]
theorem sewing_evaluation_left (G : X ⊗ Z ⟶ 𝟙_ C) : sewing (ε_ Y X) G = G := by
  simpa using sewing_whiskerRight_comp_evaluation (Y := Y) (𝟙 X) G

/-- **The evaluation is a right unit for sewing.** Sewing a functional `F` on `A ⊗ Y` with the
evaluation `X ⊗ Y ⟶ 𝟙` of the pairing gives `F`. -/
@[simp]
theorem sewing_evaluation_right (F : A ⊗ Y ⟶ 𝟙_ C) : sewing F (ε_ Y X) = F := by
  simpa using sewing_whiskerLeft_comp_evaluation (X := X) F (𝟙 Y)

/-- **Sewing is associative.** For exact pairings `(Y, X)` and `(Y', X')` and functionals on
`A ⊗ Y`, `X ⊗ Y'` and `X' ⊗ W`, sewing along `(Y, X)` and then along `(Y', X')` gives the same
functional on `A ⊗ W` as sewing along `(Y', X')` and then along `(Y, X)`. -/
theorem sewing_assoc {Y' X' W : C} [ExactPairing Y' X'] (F : A ⊗ Y ⟶ 𝟙_ C)
    (G : X ⊗ Y' ⟶ 𝟙_ C) (H : X' ⊗ W ⟶ 𝟙_ C) :
    sewing (sewing F G) H = sewing F (sewing G H) := by
  -- Both sides insert the two coevaluations and then apply `F`, `G` and `H`; they differ only in
  -- the order of independent steps, which the interchange law exchanges.
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (𝟙_ _ ◁ η_ Y' X' ≫ η_ Y X ▷ (Y' ⊗ X')) ▷ W ⊗≫
          F ▷ (X ⊗ Y' ⊗ X' ⊗ W) ⊗≫ G ▷ (X' ⊗ W) ⊗≫ H := by
      simp only [sewing_def, tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η_ Y X ▷ 𝟙_ _ ≫ (Y ⊗ X) ◁ η_ Y' X') ▷ W ⊗≫
          F ▷ (X ⊗ Y' ⊗ X' ⊗ W) ⊗≫ G ▷ (X' ⊗ W) ⊗≫ H := by
      rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ A ◁ η_ Y X ▷ W ⊗≫
          ((A ⊗ Y) ◁ (X ◁ η_ Y' X' ▷ W) ≫ F ▷ (X ⊗ (Y' ⊗ X') ⊗ W)) ⊗≫
            G ▷ (X' ⊗ W) ⊗≫ H := by
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ Y X ▷ W ⊗≫ (F ▷ (X ⊗ 𝟙_ _ ⊗ W) ≫ 𝟙_ _ ◁ (X ◁ η_ Y' X' ▷ W)) ⊗≫
          G ▷ (X' ⊗ W) ⊗≫ H := by
      rw [whisker_exchange]
    _ = _ := by
      simp only [sewing_def, tensorHom_def]
      monoidal

/-- **Every functional is the functional of a morphism.** A functional `G` on `A ⊗ Y` is
`T ▷ Y ≫ ε` for a morphism `T : A ⟶ X`, the transpose of `G` along the pairing
(`CategoryTheory.tensorRightHomEquiv`). -/
theorem exists_eq_whiskerRight_comp_evaluation (G : A ⊗ Y ⟶ 𝟙_ C) :
    ∃ T : A ⟶ X, G = T ▷ Y ≫ ε_ Y X := by
  refine ⟨tensorRightHomEquiv A Y X (𝟙_ C) G ≫ (λ_ X).hom, ?_⟩
  conv_lhs => rw [← (tensorRightHomEquiv A Y X (𝟙_ C)).symm_apply_apply G]
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

/-- **Every functional is the functional of a morphism, on the right.** A functional `H` on
`X ⊗ Z` is `X ◁ U ≫ ε` for a morphism `U : Z ⟶ Y`, the transpose of `H` along the pairing
(`CategoryTheory.tensorLeftHomEquiv`). -/
theorem exists_eq_whiskerLeft_comp_evaluation (H : X ⊗ Z ⟶ 𝟙_ C) :
    ∃ U : Z ⟶ Y, H = X ◁ U ≫ ε_ Y X := by
  refine ⟨tensorLeftHomEquiv Z Y X (𝟙_ C) H ≫ (ρ_ Y).hom, ?_⟩
  conv_lhs => rw [← (tensorLeftHomEquiv Z Y X (𝟙_ C)).symm_apply_apply H]
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

/-- **Every morphism from the unit factors through the coevaluation.** A morphism
`f : 𝟙 ⟶ A ⊗ X` is `η ≫ T ▷ X` for a morphism `T : Y ⟶ A`, the transpose of `f` along the
pairing (`CategoryTheory.tensorRightHomEquiv`). -/
theorem exists_eq_coevaluation_comp_whiskerRight (f : 𝟙_ C ⟶ A ⊗ X) :
    ∃ T : Y ⟶ A, f = η_ Y X ≫ T ▷ X := by
  refine ⟨(λ_ Y).inv ≫ (tensorRightHomEquiv (𝟙_ C) Y X A).symm f, ?_⟩
  conv_lhs => rw [← (tensorRightHomEquiv (𝟙_ C) Y X A).apply_symm_apply f]
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- **Every morphism from the unit factors through the coevaluation, on the right.** A morphism
`f : 𝟙 ⟶ Y ⊗ Z` is `η ≫ Y ◁ h` for a morphism `h : X ⟶ Z`, the transpose of `f` along the
pairing (`CategoryTheory.tensorLeftHomEquiv`). -/
theorem exists_eq_coevaluation_comp_whiskerLeft (f : 𝟙_ C ⟶ Y ⊗ Z) :
    ∃ h : X ⟶ Z, f = η_ Y X ≫ Y ◁ h := by
  refine ⟨(ρ_ X).inv ≫ (tensorLeftHomEquiv (𝟙_ C) Y X Z).symm f, ?_⟩
  conv_lhs => rw [← (tensorLeftHomEquiv (𝟙_ C) Y X Z).apply_symm_apply f]
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-! ### Transposes of nonzero morphisms -/

section NonzeroTranspose

open Limits

variable [HasZeroMorphisms C] {X Y Z : C}

/-- Let `Y` be a right dual of `X` in a monoidal category with zero morphisms. If the unit has a
nonzero morphism to `X ⊗ Z`, then `Y` has a nonzero morphism to `Z`. -/
theorem _root_.CategoryTheory.ExactPairing.exists_rightDual_hom_ne_zero (p : ExactPairing X Y)
    {f : 𝟙_ C ⟶ X ⊗ Z} (hf : f ≠ 0) : ∃ g : Y ⟶ Z, g ≠ 0 := by
  obtain ⟨g, rfl⟩ := exists_eq_coevaluation_comp_whiskerLeft (X := Y) f
  let : HasRightDual X := ⟨Y⟩
  exact ⟨g, fun hg ↦ hf (by rw [hg, whiskerLeft_zero_of_hasRightDual, comp_zero])⟩

/-- Let `X` be a left dual of `Y` in a monoidal category with zero morphisms. If the unit has a
nonzero morphism to `Z ⊗ Y`, then `X` has a nonzero morphism to `Z`. -/
theorem _root_.CategoryTheory.ExactPairing.exists_leftDual_hom_ne_zero (p : ExactPairing X Y)
    {f : 𝟙_ C ⟶ Z ⊗ Y} (hf : f ≠ 0) : ∃ g : X ⟶ Z, g ≠ 0 := by
  obtain ⟨g, rfl⟩ := exists_eq_coevaluation_comp_whiskerRight (Y := X) f
  let : HasLeftDual Y := ⟨X⟩
  exact ⟨g, fun hg ↦ hf (by rw [hg, zero_whiskerRight_of_hasLeftDual, comp_zero])⟩

/-- Let `Y` be a right dual of `X` in a monoidal category with zero morphisms. If `Z ⊗ X` has a
nonzero morphism to the unit, then `Z` has a nonzero morphism to `Y`. -/
theorem _root_.CategoryTheory.ExactPairing.exists_hom_rightDual_ne_zero (p : ExactPairing X Y)
    {f : Z ⊗ X ⟶ 𝟙_ C} (hf : f ≠ 0) : ∃ g : Z ⟶ Y, g ≠ 0 := by
  obtain ⟨g, rfl⟩ := exists_eq_whiskerRight_comp_evaluation (X := Y) f
  let : HasRightDual X := ⟨Y⟩
  exact ⟨g, fun hg ↦ hf (by rw [hg, zero_whiskerRight_of_hasRightDual, zero_comp])⟩

/-- Let `X` be a left dual of `Y` in a monoidal category with zero morphisms. If `Y ⊗ Z` has a
nonzero morphism to the unit, then `Z` has a nonzero morphism to `X`. -/
theorem _root_.CategoryTheory.ExactPairing.exists_hom_leftDual_ne_zero (p : ExactPairing X Y)
    {f : Y ⊗ Z ⟶ 𝟙_ C} (hf : f ≠ 0) : ∃ g : Z ⟶ X, g ≠ 0 := by
  obtain ⟨g, rfl⟩ := exists_eq_whiskerLeft_comp_evaluation (Y := X) f
  let : HasLeftDual Y := ⟨X⟩
  exact ⟨g, fun hg ↦ hf (by rw [hg, whiskerLeft_zero_of_hasLeftDual, zero_comp])⟩

end NonzeroTranspose

/-! ### Sewing into an input -/

section Input

variable {W : C}

/-- **Sewing into the first input.** For a functional `F` on `(X ⊗ W) ⊗ Z`, whose inputs are
`X` and `W`, and a functional `G` on `A ⊗ Y`, the functional on `(A ⊗ W) ⊗ Z` that inserts the
coevaluation `𝟙 ⟶ Y ⊗ X` between `A` and `W ⊗ Z` and applies `G ⊗ F`:
`(A ⊗ W) ⊗ Z ≅ A ⊗ (W ⊗ Z) ⟶ A ⊗ (Y ⊗ X) ⊗ (W ⊗ Z) ≅ (A ⊗ Y) ⊗ ((X ⊗ W) ⊗ Z) ⟶ 𝟙`.
It is the sewing `TauCeti.ExactPairing.sewing` of `G` with `F` read on `X ⊗ (W ⊗ Z)`. -/
def sewingFst (G : A ⊗ Y ⟶ 𝟙_ C) (F : (X ⊗ W) ⊗ Z ⟶ 𝟙_ C) : (A ⊗ W) ⊗ Z ⟶ 𝟙_ C :=
  (α_ A W Z).hom ≫ sewing G ((α_ X W Z).inv ≫ F)

/-- Sewing into the first input is the sewing along the pairing, up to the associators. -/
lemma sewingFst_def (G : A ⊗ Y ⟶ 𝟙_ C) (F : (X ⊗ W) ⊗ Z ⟶ 𝟙_ C) :
    sewingFst G F = (α_ A W Z).hom ≫ sewing G ((α_ X W Z).inv ≫ F) :=
  (rfl)

/-- **Sewing the functional of a morphism into the first input.** Sewing the functional
`T ▷ Y ≫ ε` of `T : A ⟶ X` into the first input of a functional `F` on `(X ⊗ W) ⊗ Z` is
`(T ▷ W) ▷ Z ≫ F`. -/
@[simp]
theorem sewingFst_whiskerRight_comp_evaluation (T : A ⟶ X) (F : (X ⊗ W) ⊗ Z ⟶ 𝟙_ C) :
    sewingFst (T ▷ Y ≫ ε_ Y X) F = (T ▷ W) ▷ Z ≫ F := by
  simp [sewingFst_def]

/-- **The evaluation is a unit for sewing into the first input.** -/
@[simp]
theorem sewingFst_evaluation (F : (X ⊗ W) ⊗ Z ⟶ 𝟙_ C) : sewingFst (ε_ Y X) F = F := by
  simpa using sewingFst_whiskerRight_comp_evaluation (Y := Y) (𝟙 X) F

/-- **Sewing into the first input commutes with sewing at the output.** For an exact pairing
`(Y', X')`, a functional `G` on `A ⊗ Y`, a functional `F` on `(X ⊗ W) ⊗ Y'` and a functional `H`
on `X' ⊗ V`, sewing `G` into the first input of `F` and then `H` at its output gives the same
functional on `(A ⊗ W) ⊗ V` as sewing `H` at the output of `F` first. -/
theorem sewingFst_sewing {Y' X' V : C} [ExactPairing Y' X'] (G : A ⊗ Y ⟶ 𝟙_ C)
    (F : (X ⊗ W) ⊗ Y' ⟶ 𝟙_ C) (H : X' ⊗ V ⟶ 𝟙_ C) :
    sewingFst G (sewing F H) = sewing (sewingFst G F) H := by
  obtain ⟨T, rfl⟩ := exists_eq_whiskerRight_comp_evaluation (X := X) G
  obtain ⟨U, rfl⟩ := exists_eq_whiskerLeft_comp_evaluation (Y := Y') H
  simp only [sewingFst_whiskerRight_comp_evaluation, sewing_whiskerLeft_comp_evaluation]
  exact (whisker_exchange_assoc _ _ _).symm

/-- **Sewing a sewn functional into the first input.** For an exact pairing `(Y', X')` and
functionals `G'` on `A ⊗ Y'`, `G` on `X' ⊗ Y` and `F` on `(X ⊗ W) ⊗ Z`, sewing the sewing of `G'`
and `G` into the first input of `F` gives the same functional on `(A ⊗ W) ⊗ Z` as sewing `G` into
the first input of `F` and then `G'` into the first input of the result. -/
theorem sewingFst_sewing_left {Y' X' : C} [ExactPairing Y' X'] (G' : A ⊗ Y' ⟶ 𝟙_ C)
    (G : X' ⊗ Y ⟶ 𝟙_ C) (F : (X ⊗ W) ⊗ Z ⟶ 𝟙_ C) :
    sewingFst (sewing G' G) F = sewingFst G' (sewingFst G F) := by
  obtain ⟨T', rfl⟩ := exists_eq_whiskerRight_comp_evaluation (X := X') G'
  obtain ⟨T, rfl⟩ := exists_eq_whiskerRight_comp_evaluation (X := X) G
  rw [sewing_whiskerRight_comp_evaluation, ← Category.assoc, ← comp_whiskerRight,
    sewingFst_whiskerRight_comp_evaluation, sewingFst_whiskerRight_comp_evaluation,
    sewingFst_whiskerRight_comp_evaluation]
  simp only [comp_whiskerRight, Category.assoc]

/-- **Sewing into the second input.** For a functional `F` on `(W ⊗ X) ⊗ Z`, whose inputs are
`W` and `X`, and a functional `G` on `A ⊗ Y`, the functional on `(W ⊗ A) ⊗ Z` that inserts the
coevaluation `𝟙 ⟶ Y ⊗ X` after `A`, in the place of the second input, applies `G` on `A ⊗ Y` and
then `F`:
`(W ⊗ A) ⊗ Z ≅ (W ⊗ (A ⊗ 𝟙)) ⊗ Z ⟶ (W ⊗ (A ⊗ (Y ⊗ X))) ⊗ Z ≅ (W ⊗ ((A ⊗ Y) ⊗ X)) ⊗ Z ⟶`
`(W ⊗ (𝟙 ⊗ X)) ⊗ Z ≅ (W ⊗ X) ⊗ Z ⟶ 𝟙`.
The morphism `A ⟶ X` in the second input is the transpose of `G` along the pairing
(`CategoryTheory.tensorRightHomEquiv`). -/
def sewingSnd (G : A ⊗ Y ⟶ 𝟙_ C) (F : (W ⊗ X) ⊗ Z ⟶ 𝟙_ C) : (W ⊗ A) ⊗ Z ⟶ 𝟙_ C :=
  (W ◁ ((ρ_ A).inv ≫ A ◁ η_ Y X ≫ (α_ A Y X).inv ≫ G ▷ X ≫ (λ_ X).hom)) ▷ Z ≫ F

/-- Sewing into the second input applies the transpose of `G` in the second input of `F`. -/
lemma sewingSnd_def (G : A ⊗ Y ⟶ 𝟙_ C) (F : (W ⊗ X) ⊗ Z ⟶ 𝟙_ C) :
    sewingSnd G F =
      (W ◁ ((ρ_ A).inv ≫ A ◁ η_ Y X ≫ (α_ A Y X).inv ≫ G ▷ X ≫ (λ_ X).hom)) ▷ Z ≫ F :=
  (rfl)

/-- **Sewing the functional of a morphism into the second input.** Sewing the functional
`T ▷ Y ≫ ε` of `T : A ⟶ X` into the second input of a functional `F` on `(W ⊗ X) ⊗ Z` is
`(W ◁ T) ▷ Z ≫ F`. -/
@[simp]
theorem sewingSnd_whiskerRight_comp_evaluation (T : A ⟶ X) (F : (W ⊗ X) ⊗ Z ⟶ 𝟙_ C) :
    sewingSnd (T ▷ Y ≫ ε_ Y X) F = (W ◁ T) ▷ Z ≫ F := by
  -- Pull `T` below the coevaluation; the remaining zigzag of `(Y, X)` is the identity of `X`.
  have h : (ρ_ A).inv ≫ A ◁ η_ Y X ≫ (α_ A Y X).inv ≫ (T ▷ Y ≫ ε_ Y X) ▷ X ≫ (λ_ X).hom = T :=
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ η_ Y X ≫ T ▷ (Y ⊗ X)) ⊗≫ ε_ Y X ▷ X ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (T ▷ 𝟙_ _ ≫ X ◁ η_ Y X) ⊗≫ ε_ Y X ▷ X ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = T ⊗≫ (X ◁ η_ Y X ⊗≫ ε_ Y X ▷ X) ⊗≫ 𝟙 _ := by
        monoidal
      _ = T := by
        rw [CategoryTheory.ExactPairing.coevaluation_evaluation'']
        monoidal
  rw [sewingSnd_def, h]

/-- **The evaluation is a unit for sewing into the second input.** -/
@[simp]
theorem sewingSnd_evaluation (F : (W ⊗ X) ⊗ Z ⟶ 𝟙_ C) : sewingSnd (ε_ Y X) F = F := by
  simpa using sewingSnd_whiskerRight_comp_evaluation (Y := Y) (𝟙 X) F

/-- **Sewing into the second input commutes with sewing at the output.** For an exact pairing
`(Y', X')`, a functional `G` on `A ⊗ Y`, a functional `F` on `(W ⊗ X) ⊗ Y'` and a functional `H`
on `X' ⊗ V`, sewing `G` into the second input of `F` and then `H` at its output gives the same
functional on `(W ⊗ A) ⊗ V` as sewing `H` at the output of `F` first. -/
theorem sewingSnd_sewing {Y' X' V : C} [ExactPairing Y' X'] (G : A ⊗ Y ⟶ 𝟙_ C)
    (F : (W ⊗ X) ⊗ Y' ⟶ 𝟙_ C) (H : X' ⊗ V ⟶ 𝟙_ C) :
    sewingSnd G (sewing F H) = sewing (sewingSnd G F) H := by
  obtain ⟨T, rfl⟩ := exists_eq_whiskerRight_comp_evaluation (X := X) G
  obtain ⟨U, rfl⟩ := exists_eq_whiskerLeft_comp_evaluation (Y := Y') H
  simp only [sewingSnd_whiskerRight_comp_evaluation, sewing_whiskerLeft_comp_evaluation]
  exact (whisker_exchange_assoc _ _ _).symm

/-- **Sewing a sewn functional into the second input.** For an exact pairing `(Y', X')` and
functionals `G'` on `A ⊗ Y'`, `G` on `X' ⊗ Y` and `F` on `(W ⊗ X) ⊗ Z`, sewing the sewing of `G'`
and `G` into the second input of `F` gives the same functional on `(W ⊗ A) ⊗ Z` as sewing `G` into
the second input of `F` and then `G'` into the second input of the result. -/
theorem sewingSnd_sewing_left {Y' X' : C} [ExactPairing Y' X'] (G' : A ⊗ Y' ⟶ 𝟙_ C)
    (G : X' ⊗ Y ⟶ 𝟙_ C) (F : (W ⊗ X) ⊗ Z ⟶ 𝟙_ C) :
    sewingSnd (sewing G' G) F = sewingSnd G' (sewingSnd G F) := by
  obtain ⟨T', rfl⟩ := exists_eq_whiskerRight_comp_evaluation (X := X') G'
  obtain ⟨T, rfl⟩ := exists_eq_whiskerRight_comp_evaluation (X := X) G
  rw [sewing_whiskerRight_comp_evaluation, ← Category.assoc, ← comp_whiskerRight,
    sewingSnd_whiskerRight_comp_evaluation, sewingSnd_whiskerRight_comp_evaluation,
    sewingSnd_whiskerRight_comp_evaluation]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- **Sewing into the two inputs commutes.** For exact pairings `(Y, X)` and `(Y', X')`, a
functional `F` on `(X ⊗ X') ⊗ Z` and functionals `G` on `A ⊗ Y` and `G'` on `A' ⊗ Y'`, sewing `G`
into the first input and `G'` into the second input of `F`, in either order, gives the same
functional on `(A ⊗ A') ⊗ Z`. -/
theorem sewingFst_sewingSnd {A' Y' X' : C} [ExactPairing Y' X'] (G : A ⊗ Y ⟶ 𝟙_ C)
    (G' : A' ⊗ Y' ⟶ 𝟙_ C) (F : (X ⊗ X') ⊗ Z ⟶ 𝟙_ C) :
    sewingFst G (sewingSnd G' F) = sewingSnd G' (sewingFst G F) := by
  obtain ⟨T, rfl⟩ := exists_eq_whiskerRight_comp_evaluation (X := X) G
  obtain ⟨T', rfl⟩ := exists_eq_whiskerRight_comp_evaluation (X := X') G'
  simp only [sewingFst_whiskerRight_comp_evaluation, sewingSnd_whiskerRight_comp_evaluation,
    ← comp_whiskerRight_assoc]
  rw [whisker_exchange]

end Input

end ExactPairing

end TauCeti
