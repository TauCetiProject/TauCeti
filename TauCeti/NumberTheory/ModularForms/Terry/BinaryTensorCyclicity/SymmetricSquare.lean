/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.BinaryTensorCyclicity.CanonicalOperator
public import TauCeti.LinearAlgebra.SymmetricPower.Coordinates

/-! # Actual symmetric coordinates and the canonical symmetric square
Contribution by jcguu95@gmail.com, aided by Muse Spark and Codex. -/

public noncomputable section
open scoped TensorProduct
open Module Matrix
namespace TauCeti.BinaryTensorCyclicity

/-- The unordered basis indices in the actual mixed-sum coordinate order. -/
private def symmetricIndex : Fin 3 → Sym (Fin 2) 2 :=
  ![Sym.ofFn ![0, 0], Sym.ofFn ![0, 1], Sym.ofFn ![1, 1]]

/-- The three actual coordinates enumerate all canonical symmetric-square basis indices. -/
private theorem symmetricIndex_bijective : Function.Bijective symmetricIndex := by
  constructor
  · intro i j h
    have h' := congrArg (fun s : Sym (Fin 2) 2 => (s : Multiset (Fin 2))) h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exfalso
        revert h'
        dsimp [symmetricIndex]
        simp only [Sym.coe_ofFn]
        decide
  · intro s
    rcases Sym.fin_two_two_cases s with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩

/-- Reindexing the existing canonical symmetric-power basis by actual coordinates. -/
private def symmetricIndexEquiv : Fin 3 ≃ Sym (Fin 2) 2 :=
  Equiv.ofBijective symmetricIndex symmetricIndex_bijective

/-- The canonical basis, in the published three-coordinate observation convention. -/
private def observationBasis : Basis (Fin 3) ℂ (Sym[ℂ]^2(Fin 2 → ℂ)) :=
  ((Pi.basisFun ℂ (Fin 2)).symmetricPower 2).reindex symmetricIndexEquiv.symm

/-- The actual coordinates are linearly equivalent to the canonical symmetric square. -/
def symmetricPowerObservationEquiv : Sym[ℂ]^2(Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  observationBasis.equivFun

/-- The coordinate map on a pure tensor uses the actual mixed-sum convention. -/
theorem symmetricPowerObservationEquiv_tprod (v : Fin 2 → Fin 2 → ℂ) :
    symmetricPowerObservationEquiv (⨂ₛ[ℂ] i, v i) =
      ![v 0 0 * v 1 0, v 0 0 * v 1 1 + v 0 1 * v 1 0, v 0 1 * v 1 1] := by
  ext i
  simp only [symmetricPowerObservationEquiv, Basis.equivFun_apply, observationBasis,
    Basis.repr_reindex_apply]
  change ((Pi.basisFun ℂ (Fin 2)).symmetricPower 2).repr (⨂ₛ[ℂ] j, v j)
    (symmetricIndex i) = _
  rw [Basis.symmetricPower_repr_tprod_apply, finsum_mem_def, finsum_eq_sum_of_fintype]
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  have h₀₁ : Sym.ofFn ![(0 : Fin 2), 0] ≠ Sym.ofFn ![0, 1] := by
    simp only [ne_eq, ← Sym.coe_inj, Sym.coe_ofFn]
    decide
  have h₀₂ : Sym.ofFn ![(0 : Fin 2), 0] ≠ Sym.ofFn ![1, 1] := by
    simp only [ne_eq, ← Sym.coe_inj, Sym.coe_ofFn]
    decide
  have h₁₂ : Sym.ofFn ![(0 : Fin 2), 1] ≠ Sym.ofFn ![1, 1] := by
    simp only [ne_eq, ← Sym.coe_inj, Sym.coe_ofFn]
    decide
  have hswap : Sym.ofFn ![(1 : Fin 2), 0] = Sym.ofFn ![0, 1] := by
    simp only [← Sym.coe_inj, Sym.coe_ofFn]
    decide
  fin_cases i <;>
    simp [symmetricIndex, Pi.basisFun_repr, Fin.prod_univ_two,
      hswap, h₀₁, h₀₂, h₁₂, Ne.symm h₀₁, Ne.symm h₀₂, Ne.symm h₁₂]

/-- The concrete symmetric-square action in the published mixed-sum coordinate convention. -/
private theorem symmetricObservationAction_eq_matrix (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (symmetricTensorProjection * tensorJetFrame A A * symmetricTensorEmbedding) =
      !![A 0 0 ^ 2, A 0 0 * A 0 1, A 0 1 ^ 2;
         2 * A 0 0 * A 1 0, A 0 0 * A 1 1 + A 0 1 * A 1 0, 2 * A 0 1 * A 1 1;
         A 1 0 ^ 2, A 1 0 * A 1 1, A 1 1 ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetricTensorProjection, symmetricTensorEmbedding,
      tensorJetFrame, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The actual action is conjugate to the canonical map for every complex matrix. -/
theorem symmetricPowerObservationEquiv_intertwines (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricPowerObservationEquiv.toLinearMap ∘ₗ SymmetricPower.map (ι := Fin 2) A.mulVecLin =
      (symmetricTensorProjection * tensorJetFrame A A * symmetricTensorEmbedding).mulVecLin ∘ₗ
        symmetricPowerObservationEquiv.toLinearMap := by
  apply SymmetricPower.ext
  intro v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, SymmetricPower.map_tprod]
  rw [symmetricPowerObservationEquiv_tprod, symmetricPowerObservationEquiv_tprod]
  ext i
  fin_cases i <;>
    simp [symmetricObservationAction_eq_matrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

/-- The concrete four-coordinate tensor frame preserves the canonical symmetric image. -/
private theorem tensor_embedding_intertwines (A : Matrix (Fin 2) (Fin 2) ℂ) :
    TauCeti.BinaryTensorCyclicity.tensorJetFrame A A * symmetricTensorEmbedding =
      symmetricTensorEmbedding *
        (symmetricTensorProjection * tensorJetFrame A A * symmetricTensorEmbedding) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetricTensorProjection, symmetricTensorEmbedding,
      TauCeti.BinaryTensorCyclicity.tensorJetFrame, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

/-- The actual embedding has no kernel, by the published projection right inverse. -/
private theorem embedding_injective : Function.Injective symmetricTensorEmbedding.mulVecLin := by
  intro x y h
  have h' := congrArg (fun v =>
    TauCeti.BinaryTensorCyclicity.symmetricTensorProjection *ᵥ v) h
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, projection_embedding,
    Matrix.one_mulVec] using h'

/-- The canonical symmetric square is the actual four-coordinate symmetric image. -/
def symmetricPowerTensorImageEquiv : Sym[ℂ]^2(Fin 2 → ℂ) ≃ₗ[ℂ]
    LinearMap.range symmetricTensorEmbedding.mulVecLin :=
  symmetricPowerObservationEquiv.trans (LinearEquiv.ofInjective symmetricTensorEmbedding.mulVecLin
    embedding_injective)

/-- The image equivalence uses the actual embedding of the canonical coordinates. -/
theorem symmetricPowerTensorImageEquiv_val (x : Sym[ℂ]^2(Fin 2 → ℂ)) :
    (symmetricPowerTensorImageEquiv x).val =
      symmetricTensorEmbedding *ᵥ symmetricPowerObservationEquiv x := by
  simp [symmetricPowerTensorImageEquiv, LinearEquiv.ofInjective_apply]

/-- The image of the embedding is exactly the original flip-fixed tensor space. -/
theorem mem_symmetricTensorEmbedding_range (v : Fin 4 → ℂ) :
    v ∈ LinearMap.range symmetricTensorEmbedding.mulVecLin ↔ v 1 = v 2 := by
  constructor
  · rintro ⟨x, rfl⟩
    apply (embedding_projection_fixed _).mp
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, projection_embedding,
      Matrix.one_mulVec]
  · intro hv
    exact ⟨TauCeti.BinaryTensorCyclicity.symmetricTensorProjection *ᵥ v,
      (embedding_projection_fixed v).mpr hv⟩

/-- The canonical map is the actual tensor action on the symmetric image. -/
theorem symmetricPowerTensorImageEquiv_intertwines (A : Matrix (Fin 2) (Fin 2) ℂ)
    (x : Sym[ℂ]^2(Fin 2 → ℂ)) :
    (symmetricPowerTensorImageEquiv (SymmetricPower.map (ι := Fin 2) A.mulVecLin x)).val =
      tensorJetFrame A A *ᵥ (symmetricPowerTensorImageEquiv x).val := by
  have h := LinearMap.congr_fun (symmetricPowerObservationEquiv_intertwines A) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply] at h
  rw [symmetricPowerTensorImageEquiv_val, symmetricPowerTensorImageEquiv_val, h]
  simp only [Matrix.mulVec_mulVec, tensor_embedding_intertwines]

/-- The original scalar three-column image receives the actual canonical action. -/
theorem cyclicMatrix_symmetricPower_map (a₁ a₀ da₁ da₀ : ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (x : Sym[ℂ]^2(Fin 2 → ℂ)) :
    cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀ *ᵥ
        (symmetricPowerTensorImageEquiv (SymmetricPower.map (ι := Fin 2) A.mulVecLin x)).val =
      ((cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀).submatrix id
        symmetricTensorColumnIndex *
          (symmetricTensorProjection * tensorJetFrame A A * symmetricTensorEmbedding)) *ᵥ
            symmetricPowerObservationEquiv x := by
  rw [symmetricPowerTensorImageEquiv_intertwines, symmetricPowerTensorImageEquiv_val]
  simp only [Matrix.mulVec_mulVec]
  conv_lhs => rw [cyclicMatrix_equal_factors_factorization]
  simp only [Matrix.mul_assoc]

end TauCeti.BinaryTensorCyclicity
