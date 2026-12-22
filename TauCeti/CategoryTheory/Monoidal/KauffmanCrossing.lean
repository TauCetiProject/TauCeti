/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Kauffman crossing of a self-dual object

Let `V` be a self-dual object of an `R`-linear monoidal category, with coevaluation
`η : 𝟙_ ⟶ V ⊗ V` and evaluation `ε : V ⊗ V ⟶ 𝟙_`, and let `A` be a unit of `R`. The **Kauffman
crossing** is the endomorphism `A • 𝟙 + A⁻¹ • (ε ≫ η)` of `V ⊗ V`
(`CategoryTheory.kauffmanCrossing`).

Suppose that the circle `η ≫ ε` is `-(A ^ 2 + A⁻¹ ^ 2)` times the identity. Then the crossing is
invertible, with inverse the crossing of `A⁻¹` (`CategoryTheory.kauffmanCrossingIso`), and the
strand `V` passes over and under the coevaluation and the evaluation: these are the second
Reidemeister moves with a turning point, four identities between morphisms on three strands. They
are the relations needed to extend the crossing to a braiding on the monoidal category generated
by `V`.

## References

* P. Tingley, *A minus sign that used to annoy me but now I know why it is there*, Definition 2.1.
* L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), 395–407.
-/

public section

open CategoryTheory MonoidalCategory

universe v u w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {R : Type w} [CommRing R] [Linear R C] [MonoidalLinear R C]
  (V : C) [ExactPairing V V] (A : Rˣ)

/-- The **Kauffman crossing** `A • 𝟙 + A⁻¹ • (ε ≫ η)` of a self-dual object `V`. -/
def kauffmanCrossing : V ⊗ V ⟶ V ⊗ V :=
  (A : R) • 𝟙 (V ⊗ V) + (↑A⁻¹ : R) • (ε_ V V ≫ η_ V V)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
theorem kauffmanCrossing_def :
    kauffmanCrossing V A = (A : R) • 𝟙 (V ⊗ V) + (↑A⁻¹ : R) • (ε_ V V ≫ η_ V V) := (rfl)

variable {V A} (h : η_ V V ≫ ε_ V V = (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • 𝟙 (𝟙_ C))

include h

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The crossings of `A` and of `A⁻¹` are inverse to each other. -/
theorem kauffmanCrossing_comp_kauffmanCrossing_inv :
    kauffmanCrossing V A ≫ kauffmanCrossing V A⁻¹ = 𝟙 (V ⊗ V) := by
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  have h' : η_ V V ≫ ε_ V V ≫ η_ V V = (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • η_ V V := by
    rw [← Category.assoc, h, Linear.smul_comp, Category.id_comp]
  simp only [kauffmanCrossing_def, inv_inv, Preadditive.add_comp, Preadditive.comp_add,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, Category.assoc, h',
    smul_smul]
  match_scalars
  · linear_combination hA
  · linear_combination (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * hA

/-- The Kauffman crossing as an isomorphism, with inverse the crossing of `A⁻¹`. -/
@[expose, simps]
def kauffmanCrossingIso : V ⊗ V ≅ V ⊗ V where
  hom := kauffmanCrossing V A
  inv := kauffmanCrossing V A⁻¹
  hom_inv_id := kauffmanCrossing_comp_kauffmanCrossing_inv h
  inv_hom_id := by
    simpa only [inv_inv] using kauffmanCrossing_comp_kauffmanCrossing_inv (V := V) (A := A⁻¹)
      (by rw [h, inv_inv, add_comm])

/-- **A strand on the left passes the coevaluation.** -/
theorem whiskerLeft_coevaluation_kauffmanCrossing :
    V ◁ η_ V V ≫ (α_ V V V).inv ≫ kauffmanCrossing V A ▷ V ≫ (α_ V V V).hom ≫
        V ◁ kauffmanCrossing V A =
      (ρ_ V).hom ≫ (λ_ V).inv ≫ η_ V V ▷ V ≫ (α_ V V V).hom := by
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  have h₁ : V ◁ η_ V V ≫ V ◁ ε_ V V ≫ V ◁ η_ V V =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • V ◁ η_ V V := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, whiskerLeft_id, Category.id_comp]
  have h₂ (Z : C) (k : 𝟙_ C ⊗ V ⟶ Z) : V ◁ η_ V V ≫ (α_ V V V).inv ≫ ε_ V V ▷ V ≫ k =
      (ρ_ V).hom ≫ (λ_ V).inv ≫ k := by
    rw [ExactPairing.coevaluation_evaluation_assoc]
  have h₃ (Z : C) (k : V ⊗ 𝟙_ C ⟶ Z) : η_ V V ▷ V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V ≫ k =
      (λ_ V).hom ≫ (ρ_ V).inv ≫ k := by
    rw [ExactPairing.evaluation_coevaluation_assoc]
  simp only [kauffmanCrossing_def, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Preadditive.add_comp, Preadditive.comp_add,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, Category.assoc,
    Iso.inv_hom_id, h₁, h₂, h₃, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, smul_smul]
  match_scalars
  · linear_combination (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * hA
  · linear_combination hA

/-- **A strand on the left passes the evaluation.** -/
theorem kauffmanCrossing_evaluation_whiskerRight :
    (α_ V V V).inv ≫ kauffmanCrossing V A ▷ V ≫ (α_ V V V).hom ≫
        V ◁ kauffmanCrossing V A ≫ (α_ V V V).inv ≫ ε_ V V ▷ V =
      V ◁ ε_ V V ≫ (ρ_ V).hom ≫ (λ_ V).inv := by
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  have h₁ : ε_ V V ▷ V ≫ η_ V V ▷ V ≫ ε_ V V ▷ V =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • ε_ V V ▷ V := by
    rw [← comp_whiskerRight, h, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
      id_whiskerRight, Category.comp_id]
  have h₂ : V ◁ η_ V V ≫ (α_ V V V).inv ≫ ε_ V V ▷ V = (ρ_ V).hom ≫ (λ_ V).inv :=
    ExactPairing.coevaluation_evaluation V V
  have h₃ (Z : C) (k : V ⊗ 𝟙_ C ⟶ Z) : η_ V V ▷ V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V ≫ k =
      (λ_ V).hom ≫ (ρ_ V).inv ≫ k := by
    rw [ExactPairing.evaluation_coevaluation_assoc]
  simp only [kauffmanCrossing_def, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Preadditive.add_comp, Preadditive.comp_add,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, Category.assoc,
    h₁, h₂, h₃, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, smul_smul]
  match_scalars
  · linear_combination (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * hA
  · linear_combination hA

/-- **A strand on the right passes the coevaluation.** -/
theorem coevaluation_whiskerRight_kauffmanCrossing :
    η_ V V ▷ V ≫ (α_ V V V).hom ≫ V ◁ kauffmanCrossing V A ≫ (α_ V V V).inv ≫
        kauffmanCrossing V A ▷ V =
      (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ η_ V V ≫ (α_ V V V).inv := by
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  have h₁ : η_ V V ▷ V ≫ ε_ V V ▷ V ≫ η_ V V ▷ V =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • η_ V V ▷ V := by
    rw [← comp_whiskerRight_assoc, h, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      id_whiskerRight, Category.id_comp]
  have h₂ (Z : C) (k : 𝟙_ C ⊗ V ⟶ Z) : V ◁ η_ V V ≫ (α_ V V V).inv ≫ ε_ V V ▷ V ≫ k =
      (ρ_ V).hom ≫ (λ_ V).inv ≫ k := by
    rw [ExactPairing.coevaluation_evaluation_assoc]
  have h₃ (Z : C) (k : V ⊗ 𝟙_ C ⟶ Z) : η_ V V ▷ V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V ≫ k =
      (λ_ V).hom ≫ (ρ_ V).inv ≫ k := by
    rw [ExactPairing.evaluation_coevaluation_assoc]
  simp only [kauffmanCrossing_def, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Preadditive.add_comp, Preadditive.comp_add,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, Category.assoc,
    Iso.hom_inv_id, h₁, h₂, h₃, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, smul_smul]
  match_scalars
  · linear_combination (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * hA
  · linear_combination hA

/-- **A strand on the right passes the evaluation.** -/
theorem kauffmanCrossing_whiskerLeft_evaluation :
    (α_ V V V).hom ≫ V ◁ kauffmanCrossing V A ≫ (α_ V V V).inv ≫
        kauffmanCrossing V A ▷ V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V =
      ε_ V V ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv := by
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  have h₁ : V ◁ ε_ V V ≫ V ◁ η_ V V ≫ V ◁ ε_ V V =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • V ◁ ε_ V V := by
    rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, whiskerLeft_id, Category.comp_id]
  have h₂ (Z : C) (k : 𝟙_ C ⊗ V ⟶ Z) : V ◁ η_ V V ≫ (α_ V V V).inv ≫ ε_ V V ▷ V ≫ k =
      (ρ_ V).hom ≫ (λ_ V).inv ≫ k := by
    rw [ExactPairing.coevaluation_evaluation_assoc]
  have h₃ : η_ V V ▷ V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V = (λ_ V).hom ≫ (ρ_ V).inv :=
    ExactPairing.evaluation_coevaluation V V
  simp only [kauffmanCrossing_def, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Preadditive.add_comp, Preadditive.comp_add,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, Category.assoc,
    h₁, h₂, h₃, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, smul_smul]
  match_scalars
  · linear_combination (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * hA
  · linear_combination hA

/-- **The kink**: closing one of the two strands of a crossing gives `-A ^ 3` times the identity. -/
theorem kauffmanCrossing_kink :
    (ρ_ V).inv ≫ V ◁ η_ V V ≫ (α_ V V V).inv ≫ kauffmanCrossing V A ▷ V ≫ (α_ V V V).hom ≫
        V ◁ ε_ V V ≫ (ρ_ V).hom = (-(A : R) ^ 3) • 𝟙 V := by
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  have h₁ (Z : C) (k : V ⊗ 𝟙_ C ⟶ Z) : V ◁ η_ V V ≫ V ◁ ε_ V V ≫ k =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • k := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, Linear.smul_comp, Category.id_comp]
  have h₂ (Z : C) (k : 𝟙_ C ⊗ V ⟶ Z) : V ◁ η_ V V ≫ (α_ V V V).inv ≫ ε_ V V ▷ V ≫ k =
      (ρ_ V).hom ≫ (λ_ V).inv ≫ k := by
    rw [ExactPairing.coevaluation_evaluation_assoc]
  have h₃ (Z : C) (k : V ⊗ 𝟙_ C ⟶ Z) : η_ V V ▷ V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V ≫ k =
      (λ_ V).hom ≫ (ρ_ V).inv ≫ k := by
    rw [ExactPairing.evaluation_coevaluation_assoc]
  simp only [kauffmanCrossing_def, MonoidalPreadditive.add_whiskerRight,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, comp_whiskerRight, Preadditive.add_comp,
    Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.assoc,
    h₁, h₂, h₃, Iso.inv_hom_id_assoc, Iso.inv_hom_id, smul_smul]
  match_scalars
  linear_combination (-(↑A⁻¹ : R)) * hA

end CategoryTheory
