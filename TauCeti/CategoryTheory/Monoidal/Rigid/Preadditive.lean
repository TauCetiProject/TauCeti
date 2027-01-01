/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals in a monoidal preadditive category

In a monoidal preadditive category both adjoint mates are additive because they are built from
whiskering and composition. The right mate also sends powers of an endomorphism to powers of its
mate, so the mate of a nilpotent endomorphism is nilpotent.

In a monoidal `k`-linear category the Frobenius reciprocity bijections `tensorLeftHomEquiv` and
`tensorRightHomEquiv` are `k`-linear, so they compare dimensions of morphism spaces, for instance
of the multiplicity spaces of a fusion category.

For right duals `Aᘁ` and `Bᘁ`, Frobenius reciprocity on both sides gives a linear isomorphism
`(Y ⊗ B ⟶ A) ≃ (Aᘁ ⊗ Y ⟶ Bᘁ)`, the mate. For `Y = 𝟙_ C` it says that taking right adjoint mates is a
linear isomorphism `(A ⟶ B) ≃ (Bᘁ ⟶ Aᘁ)`, so the two spaces have the same dimension.

## Main declarations

* `TauCeti.leftAdjointMate_add` and `TauCeti.leftAdjointMate_smul` give additivity and scalar
  linearity of the left adjoint mate.
* `TauCeti.rightAdjointMate_add`, `TauCeti.rightAdjointMate_sum`, and
  `TauCeti.rightAdjointMate_smul`: the right adjoint mate is
  additive, and `R`-linear in an `R`-linear monoidal category;
* `CategoryTheory.ExactPairing.rightMate_zero`, `CategoryTheory.ExactPairing.rightMate_add`,
  `CategoryTheory.ExactPairing.rightMate_sub`, and `CategoryTheory.ExactPairing.rightMate_smul`: the
  same for the right adjoint mate with respect to explicitly given exact pairings;
* `TauCeti.rightAdjointMate_pow` and `IsNilpotent.rightAdjointMate`: the mate of a power is the
  power of the mate, so the mate of a nilpotent endomorphism is nilpotent;
* `TauCeti.tensorLeftHomLinearEquiv` and `TauCeti.tensorRightHomLinearEquiv`: Frobenius
  reciprocity as `k`-linear equivalences;
* `TauCeti.tensorHomMateLinearEquiv`: the mate `(Y ⊗ B ⟶ A) ≃ (Aᘁ ⊗ Y ⟶ Bᘁ)` as a `k`-linear
  equivalence. It is natural in `Y` (`TauCeti.whiskerLeft_comp_tensorHomMateLinearEquiv`), in `A`
  (`TauCeti.tensorHomMateLinearEquiv_comp`) and in `B`
  (`TauCeti.tensorHomMateLinearEquiv_comp_rightAdjointMate`), compatible with the evaluations and
  coevaluations
  (`TauCeti.tensorHomMateLinearEquiv_whiskerRight_evaluation` and
  `TauCeti.coevaluation_whiskerRight_comp_whiskerLeft_tensorHomMateLinearEquiv`), and compatible
  with tensor products and the unit in `Y` (`TauCeti.tensorHomMateLinearEquiv_tensor` and
  `TauCeti.tensorHomMateLinearEquiv_leftUnitor`) and with the unit in `B`
  (`TauCeti.tensorHomMateLinearEquiv_rightUnitor`);
* `TauCeti.rightAdjointMateLinearEquiv`: the right adjoint mate as a `k`-linear equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Endomorphism

variable {X : C} [HasRightDual X]

/-- The right adjoint mate of a power of an endomorphism is the same power of its mate in
`End Xᘁ`. -/
theorem rightAdjointMate_pow (f : X ⟶ X) (m : ℕ) :
    End.of (rightAdjointMate (End.of f ^ m).asHom) = End.of (rightAdjointMate f) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ', ← ih]; simp [comp_rightAdjointMate]

variable [Preadditive C]

/-- The right adjoint mate of a nilpotent endomorphism is nilpotent. -/
theorem _root_.IsNilpotent.rightAdjointMate {f : X ⟶ X} (hf : IsNilpotent (End.of f)) :
    IsNilpotent (End.of (CategoryTheory.rightAdjointMate f)) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, ?_⟩
  rw [← rightAdjointMate_pow, hn, End.zero_asHom]
  simp [CategoryTheory.rightAdjointMate]

end Endomorphism

variable [Preadditive C] [MonoidalPreadditive C]

section LeftAdjointMate

variable {X Y : C} [HasLeftDual X] [HasLeftDual Y]

/-- The left adjoint mate is additive. -/
@[simp]
theorem leftAdjointMate_add (f g : X ⟶ Y) : (ᘁ(f + g)) = (ᘁf) + (ᘁg) := by
  simp [leftAdjointMate]

/-- The left adjoint mate commutes with scalar multiplication. -/
@[simp]
theorem leftAdjointMate_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C] (r : R)
    (f : X ⟶ Y) : (ᘁ(r • f)) = r • (ᘁf) := by
  simp [leftAdjointMate]

end LeftAdjointMate

section Mate

variable {X Y : C} [HasRightDual X] [HasRightDual Y]

/-- The right adjoint mate is additive. -/
@[simp]
theorem rightAdjointMate_add (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate]

/-- Taking right adjoint mates commutes with finite sums. -/
@[simp]
theorem rightAdjointMate_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i)ᘁ = ∑ i ∈ s, (f i)ᘁ := by
  simp [rightAdjointMate, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]

/-- The right adjoint mate is `R`-linear in an `R`-linear monoidal category. -/
@[simp]
theorem rightAdjointMate_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C] (r : R)
    (f : X ⟶ Y) : (r • f)ᘁ = r • fᘁ := by
  simp [rightAdjointMate]

end Mate

section RightMate

open ExactPairing

variable {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y')

-- `⟨X'⟩` and `⟨Y'⟩` make the given pairings the ambient ones, for which
-- `rightAdjointMate_eq_rightMate` identifies `rightAdjointMate` with `rightMate`.

omit [MonoidalPreadditive C] in
/-- The right adjoint mate of the zero morphism with respect to given exact pairings is zero. -/
@[simp]
theorem _root_.CategoryTheory.ExactPairing.rightMate_zero : rightMate pX pY 0 = 0 := by
  simpa only [rightAdjointMate_eq_rightMate] using
    @rightAdjointMate_zero C _ _ _ X Y ⟨X'⟩ ⟨Y'⟩

/-- The right adjoint mate with respect to given exact pairings is additive. -/
@[simp]
theorem _root_.CategoryTheory.ExactPairing.rightMate_add (f g : X ⟶ Y) :
    rightMate pX pY (f + g) = rightMate pX pY f + rightMate pX pY g := by
  simpa only [rightAdjointMate_eq_rightMate] using
    @rightAdjointMate_add C _ _ _ _ X Y ⟨X'⟩ ⟨Y'⟩ f g

/-- The right adjoint mate with respect to given exact pairings commutes with subtraction. -/
@[simp]
theorem _root_.CategoryTheory.ExactPairing.rightMate_sub (f g : X ⟶ Y) :
    rightMate pX pY (f - g) = rightMate pX pY f - rightMate pX pY g :=
  eq_sub_of_add_eq (by rw [← rightMate_add, sub_add_cancel])

/-- The right adjoint mate with respect to given exact pairings is `R`-linear in an `R`-linear
monoidal category. -/
@[simp]
theorem _root_.CategoryTheory.ExactPairing.rightMate_smul {R : Type*} [Semiring R] [Linear R C]
    [MonoidalLinear R C] (r : R) (f : X ⟶ Y) :
    rightMate pX pY (r • f) = r • rightMate pX pY f := by
  simpa only [rightAdjointMate_eq_rightMate] using
    @rightAdjointMate_smul C _ _ _ _ X Y ⟨X'⟩ ⟨Y'⟩ R _ _ _ r f

end RightMate

section Linear

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Frobenius reciprocity `(Y' ⊗ X ⟶ Z) ≃ (X ⟶ Y ⊗ Z)` for an exact pairing of `Y` and `Y'`
(`CategoryTheory.tensorLeftHomEquiv`) is `k`-linear. -/
noncomputable def tensorLeftHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (Y' ⊗ X ⟶ Z) ≃ₗ[k] (X ⟶ Y ⊗ Z) :=
  { tensorLeftHomEquiv X Y Y' Z with
    map_add' f g := by simp [tensorLeftHomEquiv]
    map_smul' r f := by simp [tensorLeftHomEquiv] }

/-- `TauCeti.tensorLeftHomLinearEquiv` acts as `CategoryTheory.tensorLeftHomEquiv`. -/
@[simp]
theorem tensorLeftHomLinearEquiv_apply (X Y Y' Z : C) [ExactPairing Y Y'] (f : Y' ⊗ X ⟶ Z) :
    tensorLeftHomLinearEquiv k X Y Y' Z f = tensorLeftHomEquiv X Y Y' Z f :=
  (rfl)

/-- The inverse of `TauCeti.tensorLeftHomLinearEquiv` acts as that of
`CategoryTheory.tensorLeftHomEquiv`. -/
@[simp]
theorem tensorLeftHomLinearEquiv_symm_apply (X Y Y' Z : C) [ExactPairing Y Y']
    (f : X ⟶ Y ⊗ Z) :
    (tensorLeftHomLinearEquiv k X Y Y' Z).symm f = (tensorLeftHomEquiv X Y Y' Z).symm f :=
  (rfl)

/-- Frobenius reciprocity `(X ⊗ Y ⟶ Z) ≃ (X ⟶ Z ⊗ Y')` for an exact pairing of `Y` and `Y'`
(`CategoryTheory.tensorRightHomEquiv`) is `k`-linear. -/
noncomputable def tensorRightHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (X ⊗ Y ⟶ Z) ≃ₗ[k] (X ⟶ Z ⊗ Y') :=
  { tensorRightHomEquiv X Y Y' Z with
    map_add' f g := by simp [tensorRightHomEquiv]
    map_smul' r f := by simp [tensorRightHomEquiv] }

/-- `TauCeti.tensorRightHomLinearEquiv` acts as `CategoryTheory.tensorRightHomEquiv`. -/
@[simp]
theorem tensorRightHomLinearEquiv_apply (X Y Y' Z : C) [ExactPairing Y Y'] (f : X ⊗ Y ⟶ Z) :
    tensorRightHomLinearEquiv k X Y Y' Z f = tensorRightHomEquiv X Y Y' Z f :=
  (rfl)

/-- The inverse of `TauCeti.tensorRightHomLinearEquiv` acts as that of
`CategoryTheory.tensorRightHomEquiv`. -/
@[simp]
theorem tensorRightHomLinearEquiv_symm_apply (X Y Y' Z : C) [ExactPairing Y Y']
    (f : X ⟶ Z ⊗ Y') :
    (tensorRightHomLinearEquiv k X Y Y' Z).symm f = (tensorRightHomEquiv X Y Y' Z).symm f :=
  (rfl)

end Linear

section LinearMate

open ExactPairing

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The mate `Aᘁ ⊗ Y ⟶ Bᘁ` of a morphism `Y ⊗ B ⟶ A`, as a linear isomorphism. It is the composite
of the Frobenius reciprocities `(Y ⊗ B ⟶ A) ≃ (Y ⟶ A ⊗ Bᘁ) ≃ (Aᘁ ⊗ Y ⟶ Bᘁ)`. -/
noncomputable def tensorHomMateLinearEquiv (Y A B : C) [HasRightDual A] [HasRightDual B] :
    (Y ⊗ B ⟶ A) ≃ₗ[k] ((Aᘁ : C) ⊗ Y ⟶ Bᘁ) :=
  (tensorRightHomLinearEquiv k Y B Bᘁ A).trans (tensorLeftHomLinearEquiv k Y A Aᘁ Bᘁ).symm

variable {Y A B : C} [HasRightDual A] [HasRightDual B]

/-- The mate of `g : Y ⊗ B ⟶ A` inserts the coevaluation of `B`, applies `g`, and evaluates against
`Aᘁ`. -/
theorem tensorHomMateLinearEquiv_apply (g : Y ⊗ B ⟶ A) :
    tensorHomMateLinearEquiv k Y A B g =
      𝟙 _ ⊗≫ (Aᘁ : C) ◁ Y ◁ η_ B Bᘁ ⊗≫ Aᘁ ◁ g ▷ Bᘁ ⊗≫ ε_ A Aᘁ ▷ Bᘁ ⊗≫ 𝟙 _ := by
  simp only [tensorHomMateLinearEquiv, LinearEquiv.trans_apply, tensorRightHomLinearEquiv_apply,
    tensorLeftHomLinearEquiv_symm_apply, tensorRightHomEquiv, tensorLeftHomEquiv,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- The morphism `Y ⊗ B ⟶ A` whose mate is `g : Aᘁ ⊗ Y ⟶ Bᘁ` inserts the coevaluation of `A`,
applies `g`, and evaluates against `B`. -/
theorem tensorHomMateLinearEquiv_symm_apply (g : (Aᘁ : C) ⊗ Y ⟶ Bᘁ) :
    (tensorHomMateLinearEquiv k Y A B).symm g =
      𝟙 _ ⊗≫ η_ A Aᘁ ▷ Y ▷ B ⊗≫ A ◁ g ▷ B ⊗≫ A ◁ ε_ B Bᘁ ⊗≫ 𝟙 _ := by
  simp only [tensorHomMateLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, tensorLeftHomLinearEquiv_apply, tensorRightHomLinearEquiv_symm_apply,
    tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- The mate of `g : Y ⊗ B ⟶ A` is the morphism `Aᘁ ⊗ Y ⟶ Bᘁ` which corresponds to the same morphism
`Y ⟶ A ⊗ Bᘁ` as `g`. -/
@[simp]
theorem tensorLeftHomEquiv_tensorHomMateLinearEquiv (g : Y ⊗ B ⟶ A) :
    tensorLeftHomEquiv Y A Aᘁ Bᘁ (tensorHomMateLinearEquiv k Y A B g) =
      tensorRightHomEquiv Y B Bᘁ A g := by
  simp only [tensorHomMateLinearEquiv, LinearEquiv.trans_apply, tensorRightHomLinearEquiv_apply,
    tensorLeftHomLinearEquiv_symm_apply, Equiv.apply_symm_apply]

/-- The mate is natural in `Y`. -/
theorem whiskerLeft_comp_tensorHomMateLinearEquiv {Y' : C} (h : Y ⟶ Y') (g : Y' ⊗ B ⟶ A) :
    (Aᘁ : C) ◁ h ≫ tensorHomMateLinearEquiv k Y' A B g =
      tensorHomMateLinearEquiv k Y A B (h ▷ B ≫ g) := by
  rw [tensorHomMateLinearEquiv_apply, tensorHomMateLinearEquiv_apply]
  calc
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ (h ▷ 𝟙_ C ≫ Y' ◁ η_ B Bᘁ) ⊗≫ Aᘁ ◁ g ▷ Bᘁ ⊗≫
          ε_ A Aᘁ ▷ Bᘁ ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Evaluating the mate of `g` against `B` is evaluating `g` against `Aᘁ`. -/
theorem tensorHomMateLinearEquiv_whiskerRight_evaluation (g : Y ⊗ B ⟶ A) :
    tensorHomMateLinearEquiv k Y A B g ▷ B ≫ ε_ B Bᘁ =
      (α_ _ _ _).hom ≫ (Aᘁ : C) ◁ g ≫ ε_ A Aᘁ := by
  rw [tensorHomMateLinearEquiv_apply]
  calc
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ Y ◁ η_ B Bᘁ ▷ B ⊗≫ (Aᘁ ◁ g) ▷ (Bᘁ ⊗ B) ⊗≫
          (ε_ A Aᘁ ▷ (Bᘁ ⊗ B) ≫ 𝟙_ C ◁ ε_ B Bᘁ) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ Y ◁ η_ B Bᘁ ▷ B ⊗≫ ((Aᘁ ◁ g) ▷ (Bᘁ ⊗ B) ≫ (Aᘁ ⊗ A) ◁ ε_ B Bᘁ) ⊗≫
          ε_ A Aᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ Y ◁ (η_ B Bᘁ ▷ B ⊗≫ B ◁ ε_ B Bᘁ) ⊗≫ Aᘁ ◁ g ⊗≫ ε_ A Aᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The mate is natural in `A`. -/
theorem tensorHomMateLinearEquiv_comp {A' : C} [HasRightDual A'] (g : Y ⊗ B ⟶ A) (f : A ⟶ A') :
    tensorHomMateLinearEquiv k Y A' B (g ≫ f) = fᘁ ▷ Y ≫ tensorHomMateLinearEquiv k Y A B g := by
  refine ExactPairing.rightHom_ext (X := B) ?_
  rw [tensorHomMateLinearEquiv_whiskerRight_evaluation, comp_whiskerRight_assoc,
    tensorHomMateLinearEquiv_whiskerRight_evaluation, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightAdjointMate_comp_evaluation,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The mate is natural in `B`. -/
theorem tensorHomMateLinearEquiv_comp_rightAdjointMate {B' : C} [HasRightDual B'] (g : Y ⊗ B ⟶ A)
    (h : B' ⟶ B) :
    tensorHomMateLinearEquiv k Y A B g ≫ hᘁ =
      tensorHomMateLinearEquiv k Y A B' (Y ◁ h ≫ g) := by
  refine ExactPairing.rightHom_ext (X := B') ?_
  rw [comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    tensorHomMateLinearEquiv_whiskerRight_evaluation,
    tensorHomMateLinearEquiv_whiskerRight_evaluation, associator_naturality_right_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc]

variable (A) in
/-- The mate of the right unitor `A ⊗ 𝟙_ C ⟶ A` is the evaluation of `A`. -/
@[simp]
theorem tensorHomMateLinearEquiv_rightUnitor :
    tensorHomMateLinearEquiv k A A (𝟙_ C) (ρ_ A).hom = ε_ A Aᘁ := by
  have h : (α_ (Aᘁ : C) A (𝟙_ C)).hom ≫ (Aᘁ : C) ◁ (ρ_ A).hom ≫ ε_ A Aᘁ =
      ε_ A Aᘁ ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by
    rw [rightUnitor_naturality, rightUnitor_tensor_hom, Category.assoc]
  -- The right dual of `𝟙_ C` is `𝟙_ C` with evaluation the right unitor, by definition.
  exact ExactPairing.rightHom_ext (X := 𝟙_ C)
    ((tensorHomMateLinearEquiv_whiskerRight_evaluation k _).trans h)

/-- Inserting the coevaluation of `A` and applying the mate of `g : Y ⊗ B ⟶ A` to `Aᘁ ⊗ Y` is
inserting the coevaluation of `B` and applying `g`. -/
theorem coevaluation_whiskerRight_comp_whiskerLeft_tensorHomMateLinearEquiv (g : Y ⊗ B ⟶ A) :
    η_ A Aᘁ ▷ Y ≫ (α_ _ _ _).hom ≫ A ◁ tensorHomMateLinearEquiv k Y A B g =
      (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ η_ B Bᘁ ≫ (α_ _ _ _).inv ≫ g ▷ Bᘁ := by
  have h := tensorLeftHomEquiv_tensorHomMateLinearEquiv k g
  simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk] at h
  rw [← cancel_epi (λ_ Y).inv, Iso.inv_hom_id_assoc, h]

/-- The mate of a composite `(Y ⊗ Z) ⊗ R ⟶ Y ⊗ B ⟶ A` is the composite of the mates. -/
theorem tensorHomMateLinearEquiv_tensor {Z R : C} [HasRightDual R] (g : Y ⊗ B ⟶ A)
    (g' : Z ⊗ R ⟶ B) :
    tensorHomMateLinearEquiv k (Y ⊗ Z) A R ((α_ Y Z R).hom ≫ Y ◁ g' ≫ g) =
      (α_ _ _ _).inv ≫ tensorHomMateLinearEquiv k Y A B g ▷ Z ≫
        tensorHomMateLinearEquiv k Z B R g' := by
  symm
  rw [tensorHomMateLinearEquiv_apply k g']
  calc
    _ = 𝟙 _ ⊗≫ (tensorHomMateLinearEquiv k Y A B g ▷ Z ▷ 𝟙_ C ≫ (Bᘁ ⊗ Z) ◁ η_ R Rᘁ) ⊗≫
          Bᘁ ◁ g' ▷ Rᘁ ⊗≫ ε_ B Bᘁ ▷ Rᘁ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ Y ◁ Z ◁ η_ R Rᘁ ⊗≫
          (tensorHomMateLinearEquiv k Y A B g ▷ ((Z ⊗ R) ⊗ Rᘁ) ≫ Bᘁ ◁ (g' ▷ Rᘁ)) ⊗≫
            ε_ B Bᘁ ▷ Rᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ Y ◁ Z ◁ η_ R Rᘁ ⊗≫ Aᘁ ◁ Y ◁ g' ▷ Rᘁ ⊗≫
          (tensorHomMateLinearEquiv k Y A B g ▷ B ≫ ε_ B Bᘁ) ▷ Rᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [tensorHomMateLinearEquiv_whiskerRight_evaluation, tensorHomMateLinearEquiv_apply]
      monoidal

variable (A) in
/-- The mate of the left unitor `𝟙_ C ⊗ A ⟶ A` is the right unitor of `Aᘁ`. -/
@[simp]
theorem tensorHomMateLinearEquiv_leftUnitor :
    tensorHomMateLinearEquiv k (𝟙_ C) A A (λ_ A).hom = (ρ_ _).hom := by
  rw [tensorHomMateLinearEquiv_apply]
  calc
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ η_ A Aᘁ ⊗≫ ε_ A Aᘁ ▷ Aᘁ) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

variable (A B) in
/-- Taking right adjoint mates, as a linear isomorphism `(A ⟶ B) ≃ (Bᘁ ⟶ Aᘁ)`. It is the case of the
tensor unit of `TauCeti.tensorHomMateLinearEquiv`. -/
noncomputable def rightAdjointMateLinearEquiv : (A ⟶ B) ≃ₗ[k] ((Bᘁ : C) ⟶ Aᘁ) :=
  (Linear.homCongr k (λ_ A).symm (Iso.refl B)).trans <|
    (tensorHomMateLinearEquiv k (𝟙_ C) B A).trans <|
      Linear.homCongr k (ρ_ (Bᘁ : C)) (Iso.refl Aᘁ)

/-- The linear isomorphism `TauCeti.rightAdjointMateLinearEquiv` takes `f` to its right adjoint
mate. -/
@[simp]
theorem rightAdjointMateLinearEquiv_apply (f : A ⟶ B) :
    rightAdjointMateLinearEquiv k A B f = fᘁ := by
  simp only [rightAdjointMateLinearEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    tensorHomMateLinearEquiv_apply, rightAdjointMate, Iso.refl_hom, Iso.symm_inv]
  monoidal

/-- The inverse of `TauCeti.rightAdjointMateLinearEquiv` takes `g` to its left adjoint mate, where
`A` and `B` are the left duals of `Aᘁ` and `Bᘁ`. -/
@[simp]
theorem rightAdjointMateLinearEquiv_symm_apply (g : (Bᘁ : C) ⟶ Aᘁ) :
    (rightAdjointMateLinearEquiv k A B).symm g = leftAdjointMate g := by
  rw [LinearEquiv.symm_apply_eq, rightAdjointMateLinearEquiv_apply]
  -- `A` is by definition the left dual of `Aᘁ` (`CategoryTheory.leftDual_rightDual`).
  exact (rightAdjointMate_leftAdjointMate g).symm

end LinearMate

end TauCeti
