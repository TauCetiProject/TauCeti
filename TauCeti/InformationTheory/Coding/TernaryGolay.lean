/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.TernarySelfDual
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The extended ternary Golay code

The extended ternary Golay code is the row space of the systematic matrix `[I₆ | A]`
over `ZMod 3` displayed below. Its first six coordinates recover the message, and the same
matrix is a parity-check matrix. The code is Euclidean self-dual with parameters `[12,6,6]`.
Its weight distribution is 1, 264, 440, and 24 at weights 0, 6, 9, and 12, respectively. It follows
from the absence of words of weight three by
`Submodule.IsSelfDual.weightDistribution_ternary_of_card_eq_twelve`.
Every weight is divisible by three, and its homogeneous enumerator is
`X^12 + 264 X^6 Y^6 + 440 X^3 Y^9 + 24 Y^12`.
Self-duality and divisibility of the weights by three provide the code data for constructing
quadratic-isotropic Lagrangian subgroups over the standard `A₂` discriminant alphabet.

The matrix convention and code are those of Huffman and Pless,
*Fundamentals of Error-Correcting Codes* (2003), §1.9 and Chapter 9.
-/

public section

open Matrix

namespace TauCeti
namespace TernaryGolay

/-- The systematic generator of the extended ternary Golay code, with information
coordinates first. -/
def generator : Matrix (Fin 6) (Fin 12) (ZMod 3) :=
  !![1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1;
     0, 1, 0, 0, 0, 0, 1, 0, 1, 2, 2, 1;
     0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 2, 2;
     0, 0, 0, 1, 0, 0, 1, 2, 1, 0, 1, 2;
     0, 0, 0, 0, 1, 0, 1, 2, 2, 1, 0, 1;
     0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 0]

/-- The entries of the systematic generator. -/
theorem generator_def : generator =
    !![1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1;
       0, 1, 0, 0, 0, 0, 1, 0, 1, 2, 2, 1;
       0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 2, 2;
       0, 0, 0, 1, 0, 0, 1, 2, 1, 0, 1, 2;
       0, 0, 0, 0, 1, 0, 1, 2, 2, 1, 0, 1;
       0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 0] := (rfl)

/-- The extended ternary Golay code on twelve ordered coordinates. -/
noncomputable def code : Submodule (ZMod 3) (Fin 12 → ZMod 3) := generator.generatedBy

/-- The code is the row space of its displayed generator. -/
theorem code_def : code = generator.generatedBy := (rfl)

/-- A word belongs to the code exactly when it is the encoding of a message. -/
@[simp]
theorem mem_code_iff {x : Fin 12 → ZMod 3} :
    x ∈ code ↔ ∃ a : Fin 6 → ZMod 3, a ᵥ* generator = x := by
  rw [code_def, Matrix.mem_generatedBy_iff]

/-- Encoding a message by the generator, written in coordinates. -/
theorem vecMul_generator (a : Fin 6 → ZMod 3) :
    a ᵥ* generator =
      ![a 0, a 1, a 2, a 3, a 4, a 5,
        a 1 + a 2 + a 3 + a 4 + a 5,
        a 0 + a 2 + 2 * a 3 + 2 * a 4 + a 5,
        a 0 + a 1 + a 3 + 2 * a 4 + 2 * a 5,
        a 0 + 2 * a 1 + a 2 + a 4 + 2 * a 5,
        a 0 + 2 * a 1 + 2 * a 2 + a 3 + a 5,
        a 0 + a 1 + 2 * a 2 + 2 * a 3 + a 4] := by
  ext i
  fin_cases i <;> simp [generator_def, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Reading the first six coordinates recovers the message. -/
@[simp]
theorem vecMul_generator_castAdd (a : Fin 6 → ZMod 3) (i : Fin 6) :
    (a ᵥ* generator) (i.castAdd 6) = a i := by
  rw [vecMul_generator]
  fin_cases i <;> rfl

/-- The right half `A` of the generator `[I₆ | A]`. -/
def block : Matrix (Fin 6) (Fin 6) (ZMod 3) := generator.submatrix id (Fin.natAdd 6)

/-- The block consists of the last six columns of the generator. -/
theorem block_def : block = generator.submatrix id (Fin.natAdd 6) := (rfl)

/-- The square of the block of the generator is `-1`. -/
@[simp]
theorem block_mul_self : block * block = -1 := by decide

/-- Encoding a message appends its product with the block of the generator. -/
theorem vecMul_generator_eq_append (a : Fin 6 → ZMod 3) :
    a ᵥ* generator = Fin.append a (a ᵥ* block) := by
  ext i
  refine Fin.addCases (m := 6) (n := 6) (fun i ↦ ?_) (fun i ↦ ?_) i
  · rw [vecMul_generator_castAdd, Fin.append_left]
  · rw [Fin.append_right, block_def]
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]

/-- Encoding is injective because the generator is systematic. -/
theorem vecMul_generator_injective : Function.Injective (fun a ↦ a ᵥ* generator) := by
  intro a b h
  ext i
  simpa only [vecMul_generator_castAdd] using congrFun h (i.castAdd 6)

/-- The generator has rank six. -/
@[simp]
theorem rank_generator : generator.rank = 6 := by
  exact (Matrix.rank_eq_card_iff_vecMul_injective generator).2 vecMul_generator_injective

/-- The code has dimension six. -/
@[simp]
theorem finrank_code : Module.finrank (ZMod 3) code = 6 := by
  rw [code_def, Matrix.finrank_generatedBy, rank_generator]

/-- Encoding is a linear equivalence between messages and codewords. -/
noncomputable def encodingEquiv : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] code :=
  LinearCode.IsGeneratorMatrix.encodingEquiv
    ((LinearCode.isGeneratorMatrix_def _ _).mpr code_def.symm)
    (Matrix.vecMul_injective_iff.mp vecMul_generator_injective)

/-- The encoding equivalence sends each message to its product with the generator. -/
@[simp]
theorem encodingEquiv_apply (a : Fin 6 → ZMod 3) : (encodingEquiv a : Fin 12 → ZMod 3) =
    a ᵥ* generator := by
  rw [encodingEquiv, LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply]

/-- The inverse encoding equivalence reads the first six coordinates of a codeword. -/
@[simp]
theorem encodingEquiv_symm_apply (x : code) (i : Fin 6) :
    encodingEquiv.symm x i = x.val (i.castAdd 6) := by
  have h := congrArg (fun y : code ↦ y.val (i.castAdd 6)) (encodingEquiv.apply_symm_apply x)
  simpa only [encodingEquiv_apply, vecMul_generator_castAdd] using h

/-- The code has 729 words. -/
@[simp↓]
theorem natCard_code : Nat.card code = 729 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), finrank_code, Nat.card_zmod]
  norm_num

/-- The generator rows are mutually orthogonal. -/
@[simp]
theorem generator_mul_transpose_eq_zero : generator * generatorᵀ = 0 := by decide

/-- The extended ternary Golay code is Euclidean self-dual. -/
theorem isSelfDual_code : code.IsSelfDual := by
  rw [code_def]
  exact Matrix.generatedBy_isSelfDual_of_mul_transpose_eq_zero_and_card_le generator
    generator_mul_transpose_eq_zero (by simp)

/-- The Euclidean dual of the extended ternary Golay code is the code itself. -/
@[simp]
theorem euclideanDual_code : code.euclideanDual = code :=
  isSelfDual_code.euclideanDual_eq

/-- The generator is also a parity-check matrix of the same code. -/
@[simp↓]
theorem checkedBy_generator : generator.checkedBy = code := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, ← code_def, euclideanDual_code]

/-- No multiple of a row of the generator has weight three. -/
private theorem hammingNorm_smul_row_ne_three :
    ∀ (c : ZMod 3) (i : Fin 6), hammingNorm (c • generator.row i) ≠ 3 := by
  decide

/-- The encoding of a message of weight at most one is a multiple of a row of the generator, so its
weight is not three. -/
private theorem hammingNorm_append_ne_three {a : Fin 6 → ZMod 3} (ha : hammingNorm a ≤ 1) :
    hammingNorm (Fin.append a (a ᵥ* block)) ≠ 3 := by
  obtain ha | ha := Nat.le_one_iff_eq_zero_or_eq_one.mp ha
  · rw [hammingNorm_eq_zero.mp ha, Matrix.zero_vecMul, hammingNorm_append, hammingNorm_zero]
    decide
  · obtain ⟨i, c, -, rfl⟩ := hammingNorm_eq_one_iff_exists_eq_single.mp ha
    rw [← vecMul_generator_eq_append, Matrix.single_vecMul]
    exact hammingNorm_smul_row_ne_three c i

/-- No codeword has weight three: one of its halves would have weight at most one, and exchanging
the halves and negating one of them gives a codeword again, because the square of `block` is
`-1`. -/
private theorem hammingNorm_ne_three {x : Fin 12 → ZMod 3} (hx : x ∈ code) :
    hammingNorm x ≠ 3 := by
  obtain ⟨a, rfl⟩ := mem_code_iff.mp hx
  rw [vecMul_generator_eq_append]
  intro h
  have hadd := h
  rw [hammingNorm_append] at hadd
  by_cases ha : hammingNorm a ≤ 1
  · exact hammingNorm_append_ne_three ha h
  · refine hammingNorm_append_ne_three (a := a ᵥ* block) (by omega) ?_
    rw [Matrix.vecMul_vecMul, block_mul_self, Matrix.vecMul_neg, Matrix.vecMul_one,
      hammingNorm_append, hammingNorm_neg]
    omega

/-- The full weight distribution of the extended ternary Golay code. -/
@[simp]
theorem weightDistribution_code (w : ℕ) :
    (code : Set (Fin 12 → ZMod 3)).weightDistribution w =
      if w = 0 then 1 else if w = 6 then 264 else if w = 9 then 440
      else if w = 12 then 24 else 0 := by
  have h3 : (code : Set (Fin 12 → ZMod 3)).weightDistribution 3 = 0 := by
    by_contra h
    obtain ⟨x, hx, hx3⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp h
    exact hammingNorm_ne_three hx hx3
  have h := isSelfDual_code.weightDistribution_ternary_of_card_eq_twelve (by simp) w
  rw [h3] at h
  split_ifs at h ⊢ <;> omega

/-- Every word has weight zero, six, nine, or twelve. -/
theorem hammingNorm_mem {x : Fin 12 → ZMod 3} (hx : x ∈ code) :
    hammingNorm x ∈ ({0, 6, 9, 12} : Finset ℕ) := by
  have h := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨x, hx, rfl⟩
  rw [weightDistribution_code] at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs at h <;> omega

/-- Every weight of the extended ternary Golay code is divisible by three. -/
theorem three_dvd_hammingNorm {x : Fin 12 → ZMod 3} (hx : x ∈ code) :
    3 ∣ hammingNorm x :=
  three_dvd_hammingNorm_of_isSelfOrthogonal isSelfDual_code.isSelfOrthogonal hx

/-- The minimum distance of the extended ternary Golay code is six. -/
@[simp]
theorem hammingMinDist_code : (code : Set (Fin 12 → ZMod 3)).hammingMinDist = 6 := by
  rw [← Submodule.coe_toAddSubgroup,
    Set.hammingMinDist_eq_sInf_weightDistribution (Set.toFinite _), Submodule.coe_toAddSubgroup]
  have hs : {w | 0 < w ∧ (code : Set (Fin 12 → ZMod 3)).weightDistribution w ≠ 0} =
      ({6, 9, 12} : Set ℕ) := by
    ext w
    simp only [weightDistribution_code, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    split_ifs <;> omega
  rw [hs]
  norm_num

/-- The homogeneous weight enumerator of the extended ternary Golay code. -/
@[simp]
theorem weightEnumerator_code :
    (code : Set (Fin 12 → ZMod 3)).weightEnumerator =
      MvPolynomial.X 0 ^ 12 + 264 * MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 ^ 6 +
        440 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 9 + 24 * MvPolynomial.X 1 ^ 12 := by
  rw [Set.weightEnumerator_def]
  simp [Finset.sum_range_succ]

/-- The one-variable weight enumerator of the extended ternary Golay code. -/
@[simp]
theorem weightPolynomial_code :
    (code : Set (Fin 12 → ZMod 3)).weightPolynomial =
      1 + 264 * Polynomial.X ^ 6 + 440 * Polynomial.X ^ 9 + 24 * Polynomial.X ^ 12 := by
  rw [← Set.aeval_weightEnumerator, weightEnumerator_code]
  simp

end TernaryGolay
end TauCeti
