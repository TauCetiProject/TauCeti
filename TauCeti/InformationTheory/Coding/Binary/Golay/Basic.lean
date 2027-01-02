/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.Generators
public import TauCeti.InformationTheory.Coding.Binary.TypeII

import TauCeti.Data.ZMod.Two
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# The extended binary Golay code

The extended binary Golay code is the row space of the systematic matrix `[I₁₂ | B]`,
where `B` is the bordered reverse-circulant matrix over `ZMod 2`. The first twelve
coordinates recover the message. The generator is also a parity-check matrix.

This doubly-even self-dual binary code has parameters `[24, 12, 8]`. Its self-duality and
divisibility of weights by four make it an input to Construction A, which associates an even
unimodular lattice to such a code. The weight distribution and homogeneous weight enumerator
describe the numbers of codewords of each weight. They follow from the absence of words of weight
four by `TauCeti.BinaryCode.IsTypeII.weightDistribution_of_card_eq_twentyFour`.
Every one of the twenty-four coordinates is met by a codeword of weight eight, an *octad*. The
octads generate the code.

The matrix convention, and the argument that no codeword has weight four (exchange the halves, then
check the combinations of at most two rows of the generator), follow Huffman and Pless,
*Fundamentals of Error-Correcting Codes*, §1.9.1; see also Chapter 9.

Since the code is its own dual and has minimum distance eight, any seven coordinates are
independent: the code punctured to them is the whole word space
(`TauCeti.BinaryGolay.puncture_code_eq_top`).
-/

public section

namespace TauCeti.BinaryGolay

open Matrix

/-- The bordered reverse-circulant block in the binary Golay generator. Its interior is
indexed by sums modulo eleven in `{0, 1, 3, 4, 5, 9}`. -/
def block : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  !![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
     1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0;
     1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1;
     1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1;
     1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0;
     1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1;
     1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1;
     1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1;
     1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0;
     1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0;
     1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0;
     1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1]

/-- The entries of the border and of the reverse-circulant interior. -/
@[simp]
theorem block_apply (i j : Fin 12) :
    block i j = if i = 0 then (if j = 0 then 0 else 1) else if j = 0 then 1 else
      if (i.val + j.val - 2) % 11 ∈ ({0, 1, 3, 4, 5, 9} : Finset ℕ) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The block of the generator is its own inverse. -/
@[simp]
theorem block_mul_self : block * block = 1 := by
  decide +kernel

/-- The systematic generator `[I₁₂ | B]`, in the conventional coordinate order. -/
def generator : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  fun i ↦ Fin.append ((1 : Matrix (Fin 12) (Fin 12) (ZMod 2)) i) (block i)

/-- The extended binary Golay code, with twenty-four ordered coordinates. -/
noncomputable def code : LinearCode (ZMod 2) (Fin 24) := generator.generatedBy

/-- The code is the row space of its displayed generator. -/
theorem code_def : code = generator.generatedBy := (rfl)

/-- The generator has the systematic block form `[I₁₂ | B]`. -/
theorem generator_def : generator = fun i ↦
    Fin.append ((1 : Matrix (Fin 12) (Fin 12) (ZMod 2)) i) (block i) := (rfl)

/-- The information columns of the generator form the identity matrix. -/
@[simp]
theorem generator_castAdd (i j : Fin 12) :
    generator i (j.castAdd 12) = if i = j then 1 else 0 := by
  simp [generator, Matrix.one_apply]

/-- The last twelve columns of the generator form `block`. -/
@[simp]
theorem generator_addNat (i j : Fin 12) : generator i (j.addNat 12) = block i j := by
  simpa only [generator, Fin.natAdd_eq_addNat] using
    (Fin.append_right ((1 : Matrix (Fin 12) (Fin 12) (ZMod 2)) i) (block i) j)

/-- Encoding a message keeps it in the first twelve coordinates and appends its product with
`block`. -/
@[simp]
theorem vecMul_generator (a : Fin 12 → ZMod 2) :
    a ᵥ* generator = Fin.append a (a ᵥ* block) := by
  ext j
  refine Fin.addCases (m := 12) (n := 12) (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp [Matrix.vecMul, dotProduct]
  · rw [Fin.append_right]
    simp only [Matrix.vecMul, dotProduct, Fin.natAdd_eq_addNat, generator_addNat]

/-- Membership in the extended Golay code is systematic encoding of a message. -/
@[simp]
theorem mem_code_iff {x : Fin 24 → ZMod 2} :
    x ∈ code ↔ ∃ a : Fin 12 → ZMod 2, Fin.append a (a ᵥ* block) = x := by
  simp only [code_def, Matrix.mem_generatedBy_iff, vecMul_generator]

/-- The generator has zero Euclidean Gram matrix. -/
@[simp]
theorem generator_mul_transpose_eq_zero : generator * generator.transpose = 0 := by
  decide +kernel

/-- Encoding is injective because the generator is systematic. -/
theorem vecMul_generator_injective : Function.Injective (fun a ↦ a ᵥ* generator) := by
  intro a b hab
  have h := congrArg (fun x : Fin 24 → ZMod 2 ↦ fun i : Fin 12 ↦ x (i.castAdd 12)) hab
  simpa only [vecMul_generator, Fin.append_left] using h

/-- Systematic encoding gives a linear equivalence between messages and codewords. -/
noncomputable def encodingEquiv : (Fin 12 → ZMod 2) ≃ₗ[ZMod 2] code :=
  LinearCode.IsGeneratorMatrix.encodingEquiv
    ((LinearCode.isGeneratorMatrix_def _ _).mpr code_def.symm)
    (Matrix.vecMul_injective_iff.mp vecMul_generator_injective)

/-- The encoding equivalence sends a message to its systematic encoding. -/
@[simp]
theorem encodingEquiv_apply (a : Fin 12 → ZMod 2) :
    (encodingEquiv a : Fin 24 → ZMod 2) = Fin.append a (a ᵥ* block) := by
  rw [encodingEquiv, LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply, vecMul_generator]

/-- Decoding reads the first twelve coordinates. -/
@[simp]
theorem encodingEquiv_symm_apply (x : code) (i : Fin 12) :
    encodingEquiv.symm x i = x.val (i.castAdd 12) := by
  obtain ⟨a, rfl⟩ := encodingEquiv.surjective x
  simp

/-- Two codewords of the extended binary Golay code agreeing on the twelve information coordinates
are equal. -/
theorem eq_of_mem_code_of_forall_castAdd_eq {x y : Fin 24 → ZMod 2} (hx : x ∈ code) (hy : y ∈ code)
    (h : ∀ i : Fin 12, x (i.castAdd 12) = y (i.castAdd 12)) : x = y := by
  have hsub : (⟨x, hx⟩ : code) = ⟨y, hy⟩ :=
    encodingEquiv.symm.injective <| funext fun i ↦ by
      rw [encodingEquiv_symm_apply, encodingEquiv_symm_apply]
      exact h i
  exact congrArg Subtype.val hsub

/-- The extended binary Golay code has dimension twelve. -/
@[simp]
theorem finrank_code : Module.finrank (ZMod 2) code = 12 := by
  rw [← encodingEquiv.finrank_eq]
  simp

/-- Its displayed generator has rank twelve. -/
@[simp]
theorem rank_generator : generator.rank = 12 := by
  rw [← Matrix.finrank_generatedBy, ← code_def, finrank_code]

/-- The extended binary Golay code has 4096 words. -/
@[simp↓]
theorem natCard_code : Nat.card code = 4096 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_code]
  norm_num [Nat.card_eq_fintype_card]

/-- The extended binary Golay code is Euclidean self-dual. -/
theorem isSelfDual_code : code.IsSelfDual := by
  rw [code_def]
  exact Matrix.generatedBy_isSelfDual_of_mul_transpose_eq_zero_and_card_le generator
    generator_mul_transpose_eq_zero (by simp)

/-- The Euclidean dual of the extended binary Golay code is the code itself. -/
@[simp]
theorem euclideanDual_code : code.euclideanDual = code :=
  isSelfDual_code.euclideanDual_eq

/-- The same matrix is a parity-check matrix for the extended Golay code. -/
@[simp↓]
theorem checkedBy_generator : generator.checkedBy = code := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, ← code_def, euclideanDual_code]

/-- The extended binary Golay code is doubly even. -/
@[simp]
theorem isDoublyEven_code : BinaryCode.IsDoublyEven code := by
  rw [code_def, BinaryCode.isDoublyEven_generatedBy_iff]
  exact ⟨by decide +kernel, generator_mul_transpose_eq_zero⟩

/-- The extended binary Golay code is Type II: doubly even and Euclidean self-dual. -/
theorem isTypeII_code : BinaryCode.IsTypeII code :=
  isDoublyEven_code.isTypeII isSelfDual_code

/-- No combination of two rows of the generator has weight four. -/
private theorem hammingNorm_smul_add_smul_ne_four :
    ∀ (i j : Fin 12) (c d : ZMod 2), hammingNorm (c • generator i + d • generator j) ≠ 4 := by
  decide +kernel

/-- No codeword has weight four: one of its halves would have weight at most two, and exchanging
the halves gives a codeword again, because `block` is its own inverse. -/
private theorem hammingNorm_ne_four {x : Fin 24 → ZMod 2} (hx : x ∈ code) :
    hammingNorm x ≠ 4 := by
  -- The encoding of a message of weight at most two is a combination of two rows of the generator.
  have hlight {a : Fin 12 → ZMod 2} (ha : hammingNorm a ≤ 2) :
      hammingNorm (Fin.append a (a ᵥ* block)) ≠ 4 := by
    rw [hammingNorm] at ha
    obtain ⟨s, hs, hcard⟩ := Finset.exists_superset_card_eq ha (by simp)
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [← vecMul_generator, Matrix.vecMul_eq_sum,
      ← Finset.sum_subset (Finset.subset_univ {i, j}) fun k _ hk ↦ ?_, Finset.sum_pair hij]
    · exact hammingNorm_smul_add_smul_ne_four i j _ _
    · have hk0 : a k = 0 := by_contra fun h ↦ hk (hs (by simpa using h))
      rw [hk0, zero_smul]
  obtain ⟨a, rfl⟩ := mem_code_iff.mp hx
  intro h
  have hadd := h
  rw [hammingNorm_append] at hadd
  by_cases ha : hammingNorm a ≤ 2
  · exact hlight ha h
  · refine hlight (a := a ᵥ* block) (by omega) ?_
    rw [Matrix.vecMul_vecMul, block_mul_self, Matrix.vecMul_one, hammingNorm_append]
    omega

/-- The full weight distribution of the extended binary Golay code. -/
@[simp]
theorem weightDistribution_code (w : ℕ) :
    (code : Set (Fin 24 → ZMod 2)).weightDistribution w =
      if w = 0 ∨ w = 24 then 1 else
      if w = 8 ∨ w = 16 then 759 else if w = 12 then 2576 else 0 := by
  have h4 : (code : Set (Fin 24 → ZMod 2)).weightDistribution 4 = 0 := by
    by_contra h
    obtain ⟨x, hx, hx4⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp h
    exact hammingNorm_ne_four hx hx4
  have h := isTypeII_code.weightDistribution_of_card_eq_twentyFour (by simp) w
  rw [h4] at h
  split_ifs at h ⊢ <;> omega

/-- The only weights of the extended binary Golay code are `0`, `8`, `12`, `16`, and `24`. -/
theorem hammingNorm_mem {x : Fin 24 → ZMod 2} (hx : x ∈ code) :
    hammingNorm x ∈ ({0, 8, 12, 16, 24} : Finset ℕ) := by
  have h := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨x, hx, rfl⟩
  rw [weightDistribution_code] at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs at h <;> omega

/-- The homogeneous weight enumerator is
`X²⁴ + 759 X¹⁶Y⁸ + 2576 X¹²Y¹² + 759 X⁸Y¹⁶ + Y²⁴`. -/
@[simp]
theorem weightEnumerator_code :
    (code : Set (Fin 24 → ZMod 2)).weightEnumerator =
      MvPolynomial.X 0 ^ 24 + 759 * MvPolynomial.X 0 ^ 16 * MvPolynomial.X 1 ^ 8 +
      2576 * MvPolynomial.X 0 ^ 12 * MvPolynomial.X 1 ^ 12 +
      759 * MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 ^ 16 + MvPolynomial.X 1 ^ 24 := by
  simp [Set.weightEnumerator_def, Finset.sum_range_succ]

/-- Row `i` is a message whose systematic encoding is a codeword of weight eight which is
nonzero at coordinate `i`. Every row but the first is a standard basis vector, selecting a
single row of `generator`; coordinate `0` needs the sum of the first two rows. -/
private def octadMessage : Matrix (Fin 24) (Fin 12) (ZMod 2) :=
  !![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem octadMessage_spec : ∀ i : Fin 24,
    hammingNorm (octadMessage i ᵥ* generator) = 8 ∧ (octadMessage i ᵥ* generator) i ≠ 0 := by
  simp only [vecMul_generator]
  decide +kernel

/-- Every coordinate of the extended binary Golay code is met by an *octad*, a codeword of
weight eight. -/
theorem exists_mem_code_hammingNorm_eq_eight_and_apply_ne_zero (i : Fin 24) :
    ∃ x ∈ code, hammingNorm x = 8 ∧ x i ≠ 0 :=
  ⟨octadMessage i ᵥ* generator, code_def ▸ Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩,
    octadMessage_spec i⟩

/-- The messages `octadMessage i` include every standard basis vector but the first, and the sum
of the first two. -/
private theorem octadMessage_eq :
    (∀ i : Fin 12, i ≠ 0 → octadMessage (i.castAdd 12) = Pi.single i 1) ∧
      octadMessage 0 = Pi.single 0 1 + Pi.single 1 1 := by
  decide +kernel

/-- Every row of the systematic generator but the first is an octad, and so is the sum of the
first two rows: these are the codewords of `octadMessage_spec`. -/
private theorem hammingNorm_generator_aux :
    (∀ i : Fin 12, i ≠ 0 → hammingNorm (generator i) = 8) ∧
      hammingNorm (generator 0 + generator 1) = 8 := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have h := (octadMessage_spec (i.castAdd 12)).1
    rwa [octadMessage_eq.1 i hi, Matrix.single_one_vecMul] at h
  · have h := (octadMessage_spec 0).1
    rwa [octadMessage_eq.2, Matrix.add_vecMul, Matrix.single_one_vecMul,
      Matrix.single_one_vecMul] at h

/-- **Some octad of the extended binary Golay code is a difference of two octads.** -/
theorem exists_mem_code_hammingNorm_eq_eight_and_hammingNorm_sub_eq_eight :
    ∃ x ∈ code, ∃ y ∈ code, hammingNorm x = 8 ∧ hammingNorm y = 8 ∧ hammingNorm (x - y) = 8 := by
  have hrow (i : Fin 12) : generator i ∈ code := code_def ▸ Matrix.row_mem_generatedBy generator i
  have hsub : hammingNorm (generator 1 - generator 2) = 8 := by
    -- The entries of `block` are inlined so that the kernel can evaluate the weight.
    rw [generator_def, funext₂ block_apply]
    decide +kernel
  exact ⟨generator 1, hrow 1, generator 2, hrow 2, hammingNorm_generator_aux.1 _ (by decide),
    hammingNorm_generator_aux.1 _ (by decide), hsub⟩

/-- **The octads generate the extended binary Golay code**: eleven rows of the systematic generator
are octads, and the remaining row is a difference of two octads. -/
theorem closure_setOf_hammingNorm_eq_eight :
    AddSubgroup.closure {x : Fin 24 → ZMod 2 | x ∈ code ∧ hammingNorm x = 8} =
      code.toAddSubgroup := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr fun x hx ↦ hx.1) fun x hx ↦ ?_
  set H := AddSubgroup.closure {x : Fin 24 → ZMod 2 | x ∈ code ∧ hammingNorm x = 8}
  have hrow (i : Fin 12) : generator i ∈ code := code_def ▸ Matrix.row_mem_generatedBy generator i
  have hgen (i : Fin 12) : generator i ∈ H := by
    by_cases hi : i = 0
    · have h01 : generator 0 + generator 1 ∈ H :=
        AddSubgroup.subset_closure
          ⟨add_mem (hrow 0) (hrow 1), hammingNorm_generator_aux.2⟩
      have h1 : generator 1 ∈ H :=
        AddSubgroup.subset_closure ⟨hrow 1, hammingNorm_generator_aux.1 _ (by decide)⟩
      simpa [hi] using H.sub_mem h01 h1
    · exact AddSubgroup.subset_closure ⟨hrow i, hammingNorm_generator_aux.1 i hi⟩
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp (code_def ▸ hx)
  rw [Matrix.vecMul_eq_sum]
  refine H.sum_mem fun i _ ↦ ?_
  rcases ZMod.eq_zero_or_eq_one (a i) with h | h
  · simp [h]
  · simpa [h] using hgen i

/-- The extended binary Golay code has only even weights, so it lies in the
single-parity-check code. -/
theorem code_le_singleParityCheckCode :
    code ≤ singleParityCheckCode (ZMod 2) (Fin 24) :=
  BinaryCode.isEven_iff_le_singleParityCheckCode.mp isDoublyEven_code.isEven

/-- The extended binary Golay code has minimum distance eight. -/
@[simp]
theorem hammingMinDist_code : Set.hammingMinDist (code : Set (Fin 24 → ZMod 2)) = 8 := by
  rw [← Submodule.coe_toAddSubgroup, Set.hammingMinDist_eq_sInf_weightDistribution
    (Set.toFinite _), Submodule.coe_toAddSubgroup]
  apply IsLeast.csInf_eq
  constructor
  · norm_num
  · intro w hw
    simp only [Set.mem_ofPred_eq, weightDistribution_code] at hw
    split_ifs at hw <;> omega

/-- Every nonzero codeword of the extended binary Golay code has weight at least eight. -/
theorem eight_le_hammingNorm {x : Fin 24 → ZMod 2} (hx : x ∈ code) (hx0 : x ≠ 0) :
    8 ≤ hammingNorm x := by
  simpa using Set.hammingMinDist_le_hammingNorm code.zero_mem hx hx0

/-- **Any seven coordinates of the extended binary Golay code are independent**: the code
punctured to a set of at most seven coordinates is the whole word space, because the code is its
own dual and has minimum distance eight. -/
theorem puncture_code_eq_top {s : Set (Fin 24)} (hs : s.ncard ≤ 7) : puncture code s = ⊤ :=
  puncture_eq_top_of_ncard_lt_hammingMinDist_euclideanDual code s
    (by rw [euclideanDual_code, hammingMinDist_code]; omega)

/-- Distinct coordinates of `Fin 24` are separated by some codeword of `code`. -/
theorem eq_of_forall_mem_code_apply_eq {i j : Fin 24} (h : ∀ c ∈ code, c i = c j) : i = j := by
  by_contra hij
  -- The two coordinates are independent, so some codeword is `1` at `i` and `0` at `j`.
  have hs : ({i, j} : Set (Fin 24)).ncard ≤ 7 := (Set.ncard_pair hij).le.trans (by norm_num)
  have hmem : (fun k : ({i, j} : Set (Fin 24)) ↦ (Pi.single i 1 : Fin 24 → ZMod 2) k) ∈
      puncture code {i, j} := puncture_code_eq_top hs ▸ Submodule.mem_top
  obtain ⟨c, hc, hcv⟩ := mem_puncture.mp hmem
  have hi : c i = 1 := by rw [hcv ⟨i, Set.mem_insert i _⟩, Pi.single_eq_same]
  have hj : c j = 0 := by
    rw [hcv ⟨j, Set.mem_insert_of_mem i rfl⟩, Pi.single_eq_of_ne (Ne.symm hij)]
  exact one_ne_zero (hi.symm.trans ((h c hc).trans hj))

end TauCeti.BinaryGolay
