/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cuntz.Subequivalence
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix.ExtendByZero
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Basic
public import TauCeti.Analysis.CStarAlgebra.Matrix.Pinching
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Orthogonal
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# Cuntz comparison of matrix representatives

Cuntz subequivalence `a ≼ b` (`TauCeti.CuntzLE`) is compared across the matrix algebras `M_n(A)`
over a C⋆-algebra `A`, where positive elements of `A` and of matrix algebras over `A` are
represented by matrices (Rørdam, §4.1; Kirchberg–Rørdam, §2).

* **Independence of the matrix size.** For an embedding `e : m ↪ n`, positive `a, b ∈ M_m(A)`
  satisfy `a ⊕ 0 ≼ b ⊕ 0` in `M_n(A)` iff `a ≼ b` in `M_m(A)`
  (`TauCeti.cuntzLE_extendByZero_iff`); here `a ⊕ 0` is the corner embedding along `e`
  (`CStarMatrix.extendByZeroNonUnitalStarAlgHom`). Likewise, `a ≼ b` in `A` iff
  `a eᵢᵢ ≼ b eᵢᵢ` in `M_n(A)` (`TauCeti.cuntzLE_single_iff`). Compressions in the large algebra
  restrict to compressions in the corner.
* **Independence of the corner.** For embeddings `e f : m ↪ n` and positive `M ∈ M_m(A)`, the
  corner embeddings of `M` along `e` and along `f` are mutually subequivalent
  (`TauCeti.antisymmRel_cuntzLE_extendByZero`); in particular `M ⊕ 0 ∼ 0 ⊕ M`.
* **Permutations.** `M` and `[M_{σ i, σ j}]` are mutually subequivalent for every positive matrix
  `M` and permutation `σ` (`TauCeti.antisymmRel_cuntzLE_submatrix_perm`).
* **Direct sums.** If `aᵢ ≼ bᵢ` for every `i`, then
  `diag(a₁, …, aₙ) ≼ diag(b₁, …, bₙ)` (`TauCeti.CuntzLE.diagonal`), and the order of the
  summands does not matter: `diag(a_{σ 1}, …, a_{σ n})` and `diag(a₁, …, aₙ)` are mutually
  subequivalent for every permutation `σ` (`TauCeti.antisymmRel_cuntzLE_diagonal_comp_perm`).
* **A positive matrix lies below its diagonal**: `M ≼ diag(M₁₁, …, Mₙₙ)`
  (`TauCeti.cuntzLE_diagonal_diag`), by the pinching inequality
  `M ≤ n • diag(M₁₁, …, Mₙₙ)` (`CStarMatrix.le_card_smul_ofMatrix_diagonal`).
* **Sums and direct sums.** `(a₁ + ⋯ + aₙ) eᵢ₀ᵢ₀ ≼ diag(a₁, …, aₙ)`
  (`TauCeti.cuntzLE_single_sum_diagonal`), with mutual subequivalence when the `aᵢ` are pairwise
  orthogonal (`TauCeti.antisymmRel_cuntzLE_single_sum_diagonal`). For `n = 2` these are the
  relations `a + b ≼ a ⊕ b`, and `a + b ∼ a ⊕ b` when `a b = 0`. Writing `R` for the matrix whose
  row `i₀` is `(a₁^{1/2}, …, aₙ^{1/2})`, the sum is `R R⋆ ∼ R⋆ R`, and `R⋆ R` has diagonal
  `(a₁, …, aₙ)`; it is that diagonal when the `aᵢ` are orthogonal.

## References

* Rørdam, Part I of Rørdam–Størmer, *Classification of Nuclear C*-Algebras. Entropy in Operator
  Algebras*, Encyclopaedia of Mathematical Sciences 126, Springer, 2002, §4.1.
* E. Kirchberg and M. Rørdam, *Non-simple purely infinite C*-algebras*, Amer. J. Math. 122
  (2000), 637–666, §2.
-/

public section

open Filter Topology Matrix CStarMatrix

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {m n : Type*} [Fintype m] [Fintype n]

/-- **Cuntz comparison does not depend on the matrix size.** For an embedding `e : m ↪ n`,
positive matrices `a, b ∈ M_m(A)` satisfy `a ⊕ 0 ≼ b ⊕ 0` in `M_n(A)`, for the corner embedding
along `e`, exactly when `a ≼ b` in `M_m(A)`. -/
@[simp]
theorem cuntzLE_extendByZero_iff (e : m ↪ n) {a b : {a : CStarMatrix m m A // 0 ≤ a}} :
    CuntzLE ⟨extendByZeroNonUnitalStarAlgHom ℂ A e a, map_nonneg _ a.property⟩
      ⟨extendByZeroNonUnitalStarAlgHom ℂ A e b, map_nonneg _ b.property⟩ ↔ CuntzLE a b := by
  -- Restricting `x⋆ (b ⊕ 0) x` to the corner gives `y⋆ b y`, `y = x|_e`.
  have hr : Continuous fun y : CStarMatrix n n A => ofMatrix ((ofMatrix.symm y).submatrix e e) := by
    simp only [← ofMatrixL_symm_apply]
    rw [ofMatrix_eq_ofMatrixL]
    exact ofMatrixL.continuous.comp (ofMatrixL.symm.continuous.matrix_submatrix e e)
  refine cuntzLE_map_iff_of_leftInverse (extendByZeroNonUnitalStarAlgHom ℂ A e)
    (r := fun y => ofMatrix ((ofMatrix.symm y).submatrix e e)) hr
    (submatrix_extendByZeroNonUnitalStarAlgHom e) fun x => ?_
  apply ofMatrix.symm.injective
  simp only [ofMatrix_symm_mul, ofMatrix_symm_star, extendByZeroNonUnitalStarAlgHom_apply,
    Equiv.symm_apply_apply, mul_extendByZero_mul, conjTranspose_submatrix]
  ext i j
  simp [Matrix.mul_apply]

/-- **Cuntz comparison in a corner.** For `i : n`, positive `a, b ∈ A` satisfy `a eᵢᵢ ≼ b eᵢᵢ`
in `M_n(A)` exactly when `a ≼ b` in `A`. -/
@[simp]
theorem cuntzLE_single_iff [DecidableEq n] (i : n) {a b : {a : A // 0 ≤ a}} :
    CuntzLE ⟨ofMatrix (Matrix.single i i (a : A)),
        CStarMatrix.singleNonUnitalStarAlgHom_apply A i (a : A) ▸ map_nonneg _ a.property⟩
      ⟨ofMatrix (Matrix.single i i (b : A)),
        CStarMatrix.singleNonUnitalStarAlgHom_apply A i (b : A) ▸ map_nonneg _ b.property⟩ ↔
      CuntzLE a b := by
  -- The `(i, i)` entry of `x⋆ (b eᵢᵢ) x` is `xᵢᵢ⋆ b xᵢᵢ`.
  have h : CuntzLE ⟨singleNonUnitalStarAlgHom A i a, map_nonneg _ a.property⟩
      ⟨singleNonUnitalStarAlgHom A i b, map_nonneg _ b.property⟩ ↔ CuntzLE a b :=
    cuntzLE_map_iff_of_leftInverse (singleNonUnitalStarAlgHom A i) (r := fun y => y i i)
      (by simpa only [ofMatrixL_symm_apply, ofMatrix_symm_apply] using
        ofMatrixL.symm.continuous.matrix_elem i i)
      (fun c => by simp only [singleNonUnitalStarAlgHom_apply_apply, and_self, ite_true])
      fun x => star_mul_singleNonUnitalStarAlgHom_mul_apply x i b i i
  simpa only [CStarMatrix.singleNonUnitalStarAlgHom_apply] using h

/-- **The Cuntz class of a corner does not depend on the embedding**: for embeddings
`e f : m ↪ n` and a positive matrix `M ∈ M_m(A)`, the images of `M` in `M_n(A)` under the corner
embeddings along `e` and along `f` are mutually Cuntz subequivalent. For complementary blocks this
is `M ⊕ 0 ∼ 0 ⊕ M`. -/
theorem antisymmRel_cuntzLE_extendByZero (e f : m ↪ n) (M : {M : CStarMatrix m m A // 0 ≤ M}) :
    AntisymmRel CuntzLE
      ⟨extendByZeroNonUnitalStarAlgHom ℂ A e M, map_nonneg _ M.property⟩
      ⟨extendByZeroNonUnitalStarAlgHom ℂ A f M, map_nonneg _ M.property⟩ := by
  -- With `R` the matrix `S = M^{1/2}` extended by zero along `f` in the rows and `e` in the
  -- columns, the two matrices are `R⋆ R` and `R R⋆`.
  set S := CFC.sqrt (M : CStarMatrix m m A)
  have hS : (ofMatrix.symm S)ᴴ = ofMatrix.symm S := by
    rw [← ofMatrix_symm_star, CFC.star_sqrt]
  have hSS : ofMatrix.symm S * ofMatrix.symm S = ofMatrix.symm (M : CStarMatrix m m A) := by
    rw [← ofMatrix_symm_mul, CFC.sqrt_mul_sqrt_self _ M.property]
  convert antisymmRel_cuntzLE_star_mul_self_mul_star_self
    (ofMatrix ((ofMatrix.symm S).extendByZero f e)) using 2 <;>
  · apply ofMatrix.symm.injective
    simp only [extendByZeroNonUnitalStarAlgHom_apply, ofMatrix_symm_mul, ofMatrix_symm_star,
      Equiv.symm_apply_apply, conjTranspose_extendByZero, hS, ← extendByZero_mul, hSS]

/-- **Simultaneously permuting rows and columns preserves the Cuntz class**: for a positive matrix
`M ∈ M_n(A)` and a permutation `σ` of the indices, `[M_{σ i, σ j}]` and `M` are mutually Cuntz
subequivalent. -/
theorem antisymmRel_cuntzLE_submatrix_perm (σ : Equiv.Perm n)
    (M : {M : CStarMatrix n n A // 0 ≤ M}) :
    AntisymmRel CuntzLE
      ⟨ofMatrix ((ofMatrix.symm (M : CStarMatrix n n A)).submatrix σ σ),
        submatrix_nonneg σ M.property⟩ M := by
  -- `[M_{σ i, σ j}]` is the corner embedding along `σ⁻¹`, and `M` the one along the identity.
  convert antisymmRel_cuntzLE_extendByZero σ.symm.toEmbedding (.refl n) M using 2
  · rw [extendByZeroNonUnitalStarAlgHom_apply, extendByZero_toEmbedding, Equiv.symm_symm]
  · rw [extendByZeroNonUnitalStarAlgHom_refl, NonUnitalStarAlgHom.coe_id, id_eq]

variable [DecidableEq n]

/-- **Direct sums preserve Cuntz subequivalence.** If `aᵢ ≼ bᵢ` for every `i`, then
`diag(a₁, …, aₙ) ≼ diag(b₁, …, bₙ)` in `M_n(A)`. -/
theorem CuntzLE.diagonal {a b : n → {a : A // 0 ≤ a}} (h : ∀ i, CuntzLE (a i) (b i)) :
    CuntzLE ⟨ofMatrix (Matrix.diagonal fun i => (a i : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (a i).property⟩
      ⟨ofMatrix (Matrix.diagonal fun i => (b i : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (b i).property⟩ := by
  choose x hx using fun i => cuntzLE_iff_exists_tendsto.mp (h i)
  -- Compress by the diagonal matrices `diag(x₁ₖ, …, xₙₖ)`.
  refine cuntzLE_iff_exists_tendsto.mpr ⟨fun k => ofMatrix (Matrix.diagonal fun i => x i k), ?_⟩
  have hd : Continuous fun d : n → A => ofMatrix (Matrix.diagonal d) := by
    rw [ofMatrix_eq_ofMatrixL]
    exact ofMatrixL.continuous.comp continuous_id.matrix_diagonal
  have hlim : Tendsto (fun k => ofMatrix (Matrix.diagonal fun i =>
      star (x i k) * b i * x i k)) atTop (𝓝 (ofMatrix (Matrix.diagonal fun i => (a i : A)))) :=
    (hd.tendsto _).comp (tendsto_pi_nhds.mpr hx)
  refine hlim.congr fun k => ?_
  apply ofMatrix.symm.injective
  simp [ofMatrix_symm_mul, ofMatrix_symm_star, diagonal_conjTranspose, diagonal_mul_diagonal]

/-- **A positive matrix lies below its diagonal**: `M ≼ diag(M₁₁, …, Mₙₙ)` for positive
`M ∈ M_n(A)`. -/
theorem cuntzLE_diagonal_diag (M : {M : CStarMatrix n n A // 0 ≤ M}) :
    CuntzLE M ⟨ofMatrix (Matrix.diagonal fun i => (M : CStarMatrix n n A) i i),
      ofMatrix_diagonal_nonneg_iff.mpr fun i => diag_nonneg_of_nonneg M.property i⟩ := by
  refine (CuntzLE.of_le ?_).trans (cuntzLE_smul _ (Nat.cast_nonneg (Fintype.card n)))
  exact le_card_smul_ofMatrix_diagonal M.property

/-- For positive `aⱼ`, the row matrix `R` of the `aⱼ^{1/2}` has `R R⋆ = (∑ⱼ aⱼ) eᵢ₀ᵢ₀`. -/
private theorem rowMatrix_sqrt_mul_star (i₀ : n) (a : n → {a : A // 0 ≤ a}) :
    ofMatrix (updateRow (0 : Matrix n n A) i₀ fun i => CFC.sqrt (a i : A)) *
        star (ofMatrix (updateRow (0 : Matrix n n A) i₀ fun i => CFC.sqrt (a i : A))) =
      singleNonUnitalStarAlgHom A i₀ (∑ i, (a i : A)) := by
  apply ofMatrix.symm.injective
  simp only [ofMatrix_symm_mul, ofMatrix_symm_star, Equiv.symm_apply_apply,
    updateRow_zero_mul_conjTranspose_self, CFC.star_sqrt,
    CFC.sqrt_mul_sqrt_self _ (a _).property, CStarMatrix.singleNonUnitalStarAlgHom_apply]

/-- For the row matrix `R` of the `aⱼ^{1/2}`, `R⋆ R = [aᵢ^{1/2} aⱼ^{1/2}]`. -/
private theorem star_rowMatrix_sqrt_mul_apply (i₀ : n) (a : n → {a : A // 0 ≤ a}) (p q : n) :
    (star (ofMatrix (updateRow (0 : Matrix n n A) i₀ fun i => CFC.sqrt (a i : A))) *
        ofMatrix (updateRow (0 : Matrix n n A) i₀ fun i => CFC.sqrt (a i : A))) p q =
      CFC.sqrt (a p : A) * CFC.sqrt (a q : A) := by
  have h (v : n → A) : star (ofMatrix (updateRow (0 : Matrix n n A) i₀ v)) *
      ofMatrix (updateRow (0 : Matrix n n A) i₀ v) = ofMatrix (vecMulVec (star v) v) :=
    ofMatrix.symm.injective <| by
      simp only [ofMatrix_symm_mul, ofMatrix_symm_star, Equiv.symm_apply_apply,
        conjTranspose_updateRow_zero_mul_self]
  rw [h, ofMatrix_apply, vecMulVec_apply, Pi.star_apply, CFC.star_sqrt]

/-- **A sum lies below the direct sum of its terms**: for positive `a₁, …, aₙ ∈ A` and `i₀ : n`,
`(a₁ + ⋯ + aₙ) eᵢ₀ᵢ₀ ≼ diag(a₁, …, aₙ)` in `M_n(A)`. For `n = 2` this is `a + b ≼ a ⊕ b`. -/
theorem cuntzLE_single_sum_diagonal (i₀ : n) (a : n → {a : A // 0 ≤ a}) :
    CuntzLE ⟨singleNonUnitalStarAlgHom A i₀ (∑ i, (a i : A)),
        map_nonneg _ (Finset.sum_nonneg fun i _ => (a i).property)⟩
      ⟨ofMatrix (Matrix.diagonal fun i => (a i : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (a i).property⟩ := by
  -- `R` has row `i₀` equal to `(√a₁, …, √aₙ)`; the sum is `R R⋆ ≼ R⋆ R ≼ diag(R⋆ R)`.
  set R := ofMatrix (updateRow (0 : Matrix n n A) i₀ fun i => CFC.sqrt (a i : A)) with hR
  have h := (antisymmRel_cuntzLE_star_mul_self_mul_star_self R).2.trans
    (cuntzLE_diagonal_diag ⟨star R * R, star_mul_self_nonneg _⟩)
  convert h using 2
  · exact (rowMatrix_sqrt_mul_star i₀ a).symm
  · simp only [hR, star_rowMatrix_sqrt_mul_apply, CFC.sqrt_mul_sqrt_self _ (a _).property]

/-- **Orthogonal sums are direct sums**: if positive `a₁, …, aₙ ∈ A` are pairwise orthogonal,
`aᵢ aⱼ = 0` for `i ≠ j`, then `(a₁ + ⋯ + aₙ) eᵢ₀ᵢ₀` and `diag(a₁, …, aₙ)` are mutually Cuntz
subequivalent in `M_n(A)`. For `n = 2` this is `a + b ∼ a ⊕ b` when `a b = 0`. -/
theorem antisymmRel_cuntzLE_single_sum_diagonal (i₀ : n) {a : n → {a : A // 0 ≤ a}}
    (h : Pairwise fun i j => (a i : A) * a j = 0) :
    AntisymmRel CuntzLE
      (⟨singleNonUnitalStarAlgHom A i₀ (∑ i, (a i : A)),
        map_nonneg _ (Finset.sum_nonneg fun i _ => (a i).property)⟩ :
          {x : CStarMatrix n n A // 0 ≤ x})
      ⟨ofMatrix (Matrix.diagonal fun i => (a i : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (a i).property⟩ := by
  -- With `R` having row `i₀` equal to `(√a₁, …, √aₙ)`, the sum is `R R⋆ ∼ R⋆ R`, and `R⋆ R` is
  -- diagonal because the `√aᵢ` are pairwise orthogonal.
  have hs {i j : n} (hij : i ≠ j) : CFC.sqrt (a i : A) * CFC.sqrt (a j : A) = 0 := by
    rw [← (CFC.sqrt_nonneg _).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
        (CFC.sqrt_nonneg _).isSelfAdjoint,
      isStarOrtho_sqrt_left_iff (a i).property, isStarOrtho_sqrt_right_iff (a j).property,
      (a i).property.isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (a j).property.isSelfAdjoint]
    exact h hij
  convert (antisymmRel_cuntzLE_star_mul_self_mul_star_self
    (ofMatrix (updateRow (0 : Matrix n n A) i₀ fun i => CFC.sqrt (a i : A)))).symm using 2
  · exact (rowMatrix_sqrt_mul_star i₀ a).symm
  · ext p q
    rw [star_rowMatrix_sqrt_mul_apply, ofMatrix_apply]
    obtain rfl | hpq := eq_or_ne p q
    · rw [Matrix.diagonal_apply_eq, CFC.sqrt_mul_sqrt_self _ (a p).property]
    · rw [Matrix.diagonal_apply_ne _ hpq, hs hpq]

/-- **Direct sums do not depend on the order of the summands**: for positive `a₁, …, aₙ ∈ A`
and a permutation `σ` of the indices, `diag(a_{σ 1}, …, a_{σ n})` and `diag(a₁, …, aₙ)` are
mutually Cuntz subequivalent in `M_n(A)`. For `n = 2` this is `a ⊕ b ∼ b ⊕ a`. -/
theorem antisymmRel_cuntzLE_diagonal_comp_perm (σ : Equiv.Perm n) (a : n → {a : A // 0 ≤ a}) :
    AntisymmRel CuntzLE
      (⟨ofMatrix (Matrix.diagonal fun i => (a (σ i) : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (a (σ i)).property⟩ :
          {x : CStarMatrix n n A // 0 ≤ x})
      ⟨ofMatrix (Matrix.diagonal fun i => (a i : A)),
        ofMatrix_diagonal_nonneg_iff.mpr fun i => (a i).property⟩ := by
  convert antisymmRel_cuntzLE_submatrix_perm σ ⟨ofMatrix (Matrix.diagonal fun i => (a i : A)),
    ofMatrix_diagonal_nonneg_iff.mpr fun i => (a i).property⟩ using 2
  rw [Equiv.symm_apply_apply, submatrix_diagonal_equiv, Function.comp_def]

end TauCeti
