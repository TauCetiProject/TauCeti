/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.GradedMaps
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Basic
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

/-!
# Tensor length and total degree in the product presentation

In the braided product the two families of generators have bidegrees `(1, 0)` and `(0, 1)`,
so the presentation identifies length with total degree.
-/

public section

open scoped TensorProduct

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

variable {k A B V W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]
  (R : Relations k A V) (P : Relations k B W) (q : k)

local notation "Q" => productRelations R P q
local notation "mkGen" => GeneratorModule.mk k A B V W

/-- The tensor-length component of the product presentation corresponds to the total
degree component of the braided product, for any crossing parameter. -/
@[simp]
theorem presentationEquiv_mem_grading_iff {n : ℕ} {x : RelativeQuadraticAlgebra Q} :
    presentationEquiv R P q x ∈
      BraidedTensorProduct.grading (lengthPiece R) (lengthPiece P) (AddChar.natBichar q) n ↔
    x ∈ lengthPiece Q n := by
  refine map_mem_iff_of_injective Q _ (presentationEquiv R P q)
    (presentationEquiv R P q).injective ?_ ?_
  · intro c
    induction c using TensorProduct.inductionOn with
    | tmul a b =>
      rw [presentationEquiv_base]
      exact BraidedTensorProduct.tmul_mem_grading _ _ _
        (base_mem_lengthPiece_zero R a) (base_mem_lengthPiece_zero P b)
    | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  · intro g
    induction g using GeneratorModule.inductionOn_tmul with
    | ht v b a w =>
      have h : mkGen (v ⊗ₜ[k] b) (a ⊗ₜ[k] w) =
          mkGen (v ⊗ₜ[k] b) 0 + mkGen 0 (a ⊗ₜ[k] w) := by simp
      simp only [h, map_add, presentationEquiv_left, presentationEquiv_right]
      exact add_mem
        (BraidedTensorProduct.tmul_mem_grading _ _ _
          (ι_mem_lengthPiece_one R v) (base_mem_lengthPiece_zero P b))
        (BraidedTensorProduct.tmul_mem_grading _ _ _
          (base_mem_lengthPiece_zero R a) (ι_mem_lengthPiece_one P w))
    | ha _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
