/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.Optimization.Qubit.Basic
public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The spectrum of the transverse-field mixer

The transverse-field mixer is the sum of the Pauli bit-flip operators on a finite register.
Its eigenvectors are the spin characters, indexed by subsets of the register: the character of
`S` takes the value `∏ i ∈ S, spin x i` at configuration `x`. These characters form an orthogonal
basis, and the eigenvalue at `S` is `card ι - 2 * S.card`. Grouping subsets by cardinality gives
the binomial multiplicities in the characteristic polynomial. In particular, both extreme
eigenvalues are simple. The normalized constant vector is the positive extreme eigenvector,
which supplies the initial state for alternating quantum optimization.

The characters are the existing Walsh characters `TauCeti.walsh`, transported from the
`ZMod 2` cube to Boolean configurations and then included in the complex numbers. Their
orthogonality is inherited from `TauCeti.expect_walsh_mul_walsh`.

All constructions include the empty register, whose configuration space has one element.
-/

public section

noncomputable section

open Finset Matrix Module

namespace TauCeti

variable {ι : Type*}

section Mixer

variable [Fintype ι] [DecidableEq ι]

/-- The transverse-field mixer on the register `ι`: the sum of the Pauli bit flips. -/
def mixer (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix (ι → Bool) (ι → Bool) ℂ :=
  ∑ i, pauliX i

theorem mixer_def : mixer ι = ∑ i : ι, pauliX i := (rfl)

/-- The mixer sums the amplitudes at all configurations differing in one bit. -/
theorem mixer_mulVec (v : (ι → Bool) → ℂ) (x : ι → Bool) :
    (mixer ι *ᵥ v) x = ∑ i, v (bitFlip i x) := by
  simp [mixer_def, sum_mulVec, Function.comp_def]

/-- The mixer is Hermitian. -/
theorem isHermitian_mixer : (mixer ι).IsHermitian := by
  rw [IsHermitian, mixer_def, conjTranspose_sum]
  exact sum_congr rfl fun i _ ↦ isHermitian_pauliX i

end Mixer

/-- The spin character indexed by `S`, viewed as a complex vector on configurations. -/
def spinCharacter (S : Finset ι) (x : ι → Bool) : ℂ :=
  walsh S (fun i ↦ (x i).toNat)

/-- The spin vector is the Walsh character on the corresponding `ZMod 2` configuration. -/
theorem spinCharacter_eq_walsh (S : Finset ι) (x : ι → Bool) :
    spinCharacter S x = (walsh S (fun i ↦ (x i).toNat) : ℂ) := (rfl)

theorem spinCharacter_apply (S : Finset ι) (x : ι → Bool) :
    spinCharacter S x = ∏ i ∈ S, (spin x i : ℂ) := by
  rw [spinCharacter_eq_walsh, walsh_def, Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  cases h : x i <;> simp [h, Bool.toNat, ZMod.val_one]

@[simp]
theorem spinCharacter_empty (x : ι → Bool) : spinCharacter ∅ x = 1 := by
  simp [spinCharacter_apply]

@[simp]
theorem spinCharacter_false (S : Finset ι) : spinCharacter S (fun _ ↦ false) = 1 := by
  simp [spinCharacter_apply]

@[simp]
theorem star_spinCharacter (S : Finset ι) (x : ι → Bool) :
    star (spinCharacter S x) = spinCharacter S x := by
  simp [spinCharacter_apply]

@[simp]
theorem spinCharacter_mul_self (S : Finset ι) (x : ι → Bool) :
    spinCharacter S x * spinCharacter S x = 1 := by
  simp [spinCharacter_eq_walsh, ← Complex.ofReal_mul]

/-- Flipping a bit multiplies its spin character by `-1` precisely when the bit is in `S`. -/
theorem spinCharacter_bitFlip [DecidableEq ι] (S : Finset ι) (i : ι) (x : ι → Bool) :
    spinCharacter S (bitFlip i x) = (if i ∈ S then -1 else 1) * spinCharacter S x := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, spinCharacter_apply, ← mul_prod_erase S _ hi,
      spin_bitFlip_self, Complex.ofReal_neg, spinCharacter_apply,
      ← mul_prod_erase S _ hi]
    simp only [neg_mul, one_mul]
    apply congrArg (fun z : ℂ ↦ -((spin x i : ℂ) * z))
    apply prod_congr rfl
    intro j hj
    simp only [mem_erase] at hj
    rw [spin_bitFlip_of_ne hj.1]
  · rw [ite_eq_right hi, one_mul, spinCharacter_apply, spinCharacter_apply]
    apply prod_congr rfl
    intro j hj
    rw [spin_bitFlip_of_ne (ne_of_mem_of_not_mem hj hi)]

/-- Distinct spin characters are orthogonal; their squared lengths are the number of
configurations. Since their entries are real, this is also the Hermitian inner product. -/
theorem dotProduct_spinCharacter [Fintype ι] [DecidableEq ι] (S T : Finset ι) :
    spinCharacter S ⬝ᵥ spinCharacter T = if S = T then (2 : ℂ) ^ Fintype.card ι else 0 := by
  let e : (ι → Bool) ≃ (ι → ZMod 2) :=
    Equiv.piCongrRight fun _ ↦ finTwoEquiv.symm.trans (ZMod.finEquiv 2).toEquiv
  have he (b : Bool) :
      (finTwoEquiv.symm.trans (ZMod.finEquiv 2).toEquiv) b = (b.toNat : ZMod 2) := by
    cases b <;> rfl
  have hsum : ∑ x : ι → Bool, walsh S (fun i ↦ (x i).toNat) *
      walsh T (fun i ↦ (x i).toNat) = ∑ x : ι → ZMod 2, walsh S x * walsh T x := by
    apply Fintype.sum_equiv e
    intro x
    have hex : e x = fun i ↦ ((x i).toNat : ZMod 2) := by
      funext i
      exact he (x i)
    rw [hex]
  have h := expect_walsh_mul_walsh S T
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity)] at h
  simp only [dotProduct, spinCharacter_eq_walsh, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [hsum, h]
  split_ifs <;> simp

/-- The Hermitian inner products of spin characters express their orthogonality. -/
theorem inner_spinCharacter [Fintype ι] [DecidableEq ι] (S T : Finset ι) :
    inner ℂ (WithLp.toLp 2 (spinCharacter S)) (WithLp.toLp 2 (spinCharacter T)) =
      if S = T then (2 : ℂ) ^ Fintype.card ι else 0 := by
  rw [EuclideanSpace.inner_toLp_toLp]
  have hs : star (spinCharacter S) = spinCharacter S := funext (star_spinCharacter S)
  rw [hs, dotProduct_spinCharacter]
  simp only [eq_comm]

/-- The spin characters are linearly independent. -/
theorem linearIndependent_spinCharacter [Finite ι] :
    LinearIndependent ℂ (spinCharacter (ι := ι)) := by
  classical
  let := Fintype.ofFinite ι
  apply LinearMap.BilinForm.linearIndependent_of_iIsOrtho
    (B := dotProductBilin ℂ ℂ)
  · intro S T h
    exact (dotProduct_spinCharacter S T).trans (ite_eq_right h)
  · intro S
    simp [dotProductBilin, dotProduct_spinCharacter]

variable [Fintype ι] [DecidableEq ι]

/-- The orthogonal spin-character basis of all amplitudes on the register. -/
def spinCharacterBasis : Basis (Finset ι) ℂ ((ι → Bool) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_spinCharacter (by
    simp [Module.finrank_fintype_fun_eq_card])

@[simp]
theorem spinCharacterBasis_apply (S : Finset ι) :
    spinCharacterBasis S = spinCharacter (ι := ι) S := by
  exact congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) S

/-- The character of `S` has mixer eigenvalue `card ι - 2 * S.card`. -/
theorem mixer_mulVec_spinCharacter (S : Finset ι) :
    mixer ι *ᵥ spinCharacter S =
      ((Fintype.card ι : ℂ) - 2 * S.card) • spinCharacter S := by
  ext x
  rw [mixer_mulVec]
  simp only [spinCharacter_bitFlip, ← sum_mul, Pi.smul_apply, smul_eq_mul]
  congr 1
  have h := sum_spin_eq_card_sub_two_mul_card (fun i : ι ↦ decide (i ∈ S))
  simpa [spin_def, apply_ite] using congrArg (fun r : ℝ ↦ (r : ℂ)) h

/-- Each spin character is a nonzero eigenvector of the mixer. -/
theorem hasEigenvector_mixer (S : Finset ι) :
    End.HasEigenvector (mixer ι).mulVecLin
      ((Fintype.card ι : ℂ) - 2 * S.card) (spinCharacter S) := by
  refine ⟨?_, ?_⟩
  · rw [End.mem_eigenspace_iff, mulVecLin_apply, mixer_mulVec_spinCharacter]
  · intro h
    have := congr_fun h (fun _ ↦ false)
    simp at this

private theorem mixer_apply_basis (S : Finset ι) :
    (mixer ι).mulVecLin (spinCharacterBasis S) =
      ((Fintype.card ι : ℂ) - 2 * S.card) • spinCharacterBasis S := by
  rw [spinCharacterBasis_apply, mulVecLin_apply, mixer_mulVec_spinCharacter]

/-- The mixer is diagonal in the spin-character basis. -/
theorem toMatrix_mixer_spinCharacterBasis :
    LinearMap.toMatrix spinCharacterBasis spinCharacterBasis (mixer ι).mulVecLin =
      diagonal (fun S : Finset ι ↦ (Fintype.card ι : ℂ) - 2 * S.card) :=
  (spinCharacterBasis.toMatrix_eq_diagonal_iff _ _ _).2 mixer_apply_basis

/-- The complex spectrum consists of the values `card ι - 2 * card S`. -/
theorem spectrum_mixer_complex :
    spectrum ℂ (mixer ι) =
      Set.range (fun S : Finset ι ↦ (Fintype.card ι : ℂ) - 2 * S.card) := by
  rw [← spectrum_mulVecLin, ← LinearMap.spectrum_toMatrix _ spinCharacterBasis,
    toMatrix_mixer_spinCharacterBasis, spectrum_diagonal]

/-- The real spectrum consists of the values `card ι - 2 * card S`. -/
theorem spectrum_mixer :
    spectrum ℝ (mixer ι) =
      Set.range (fun S : Finset ι ↦ (Fintype.card ι : ℝ) - 2 * S.card) := by
  rw [← spectrum.preimage_algebraMap ℂ, spectrum_mixer_complex]
  ext c
  simp only [Set.mem_preimage, Set.mem_range, Complex.coe_algebraMap]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, by exact_mod_cast hS⟩
  · rintro ⟨S, rfl⟩
    exact ⟨S, by push_cast; rfl⟩

/-- Each mixer eigenspace is spanned by the characters having the specified eigenvalue. -/
theorem eigenspace_mixer (c : ℂ) :
    End.eigenspace (mixer ι).mulVecLin c =
      Submodule.span ℂ (spinCharacterBasis ''
        {S : Finset ι | (Fintype.card ι : ℂ) - 2 * S.card = c}) :=
  spinCharacterBasis.eigenspace_eq_span_image mixer_apply_basis c

/-- The eigenvalue `card ι - 2k` has multiplicity `card ι choose k`, including `k > card ι`,
when it is not an eigenvalue. -/
theorem finrank_eigenspace_mixer (k : ℕ) :
    finrank ℂ (End.eigenspace (mixer ι).mulVecLin
      ((Fintype.card ι : ℂ) - 2 * k)) = (Fintype.card ι).choose k := by
  rw [spinCharacterBasis.finrank_eigenspace_eq_card mixer_apply_basis]
  have heq : ∀ S : Finset ι,
      (Fintype.card ι : ℂ) - 2 * S.card = (Fintype.card ι : ℂ) - 2 * k ↔ S.card = k := by
    intro S
    simp
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq), Nat.card_eq_fintype_card,
    Fintype.card_finset_len]

/-- The characteristic polynomial of the mixer, with its binomial multiplicities. -/
theorem charpoly_mixer :
    (mixer ι).charpoly = ∏ k ∈ range (Fintype.card ι + 1),
      (Polynomial.X - Polynomial.C ((Fintype.card ι : ℂ) - 2 * k)) ^
        (Fintype.card ι).choose k := by
  rw [← charpoly_mulVecLin,
    LinearMap.charpoly_eq_prod_of_apply_eq_smul spinCharacterBasis mixer_apply_basis]
  rw [← powerset_univ, prod_powerset]
  apply prod_congr rfl
  intro k _
  exact prod_powersetCard k univ
    (fun j ↦ Polynomial.X - Polynomial.C ((Fintype.card ι : ℂ) - 2 * j))

/-- The largest mixer eigenvalue is `card ι`. -/
theorem isGreatest_spectrum_mixer : IsGreatest (spectrum ℝ (mixer ι)) (Fintype.card ι) := by
  rw [spectrum_mixer]
  refine ⟨⟨∅, by simp⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  linarith

/-- The smallest mixer eigenvalue is `-card ι`. -/
theorem isLeast_spectrum_mixer : IsLeast (spectrum ℝ (mixer ι)) (-(Fintype.card ι : ℝ)) := by
  rw [spectrum_mixer]
  refine ⟨⟨univ, by simp; ring⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  have h : (S.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast S.card_le_univ
  linarith

/-- The largest mixer eigenvalue is simple. -/
theorem finrank_eigenspace_mixer_top :
    finrank ℂ (End.eigenspace (mixer ι).mulVecLin (Fintype.card ι : ℂ)) = 1 := by
  have h := finrank_eigenspace_mixer (ι := ι) 0
  rw [Nat.cast_zero, mul_zero, sub_zero, Nat.choose_zero_right] at h
  exact h

/-- The smallest mixer eigenvalue is simple. -/
theorem finrank_eigenspace_mixer_bot :
    finrank ℂ (End.eigenspace (mixer ι).mulVecLin (-(Fintype.card ι : ℂ))) = 1 := by
  have h := finrank_eigenspace_mixer (ι := ι) (Fintype.card ι)
  have heq : (Fintype.card ι : ℂ) - 2 * Fintype.card ι = -(Fintype.card ι : ℂ) := by ring
  rw [heq, Nat.choose_self] at h
  exact h

/-- The uniform positive unit state on the register; each amplitude is `2^(-card ι / 2)`. -/
def plusState (ι : Type*) [Fintype ι] : (ι → Bool) → ℂ :=
  fun _ ↦ ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι))⁻¹ : ℝ)

omit [DecidableEq ι] in
@[simp]
theorem plusState_apply (x : ι → Bool) :
    plusState ι x = ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) := (rfl)

omit [DecidableEq ι] in
/-- The entries of the uniform state are positive real numbers. -/
theorem plusState_re_pos (x : ι → Bool) : 0 < (plusState ι x).re := by
  simp only [plusState_apply, Complex.ofReal_re]
  positivity

/-- The uniform state has Euclidean norm one. -/
@[simp]
theorem norm_plusState : ‖WithLp.toLp 2 (plusState ι)‖ = 1 := by
  have hnonneg : (0 : ℝ) ≤ 2 ^ Fintype.card ι := by positivity
  have hs : ‖WithLp.toLp 2 (plusState ι)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [plusState_apply, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hnonneg]
  nlinarith [norm_nonneg (WithLp.toLp 2 (plusState ι))]

omit [DecidableEq ι] in
/-- The uniform state is nonzero, including on an empty register. -/
theorem plusState_ne_zero : plusState ι ≠ 0 := by
  intro h
  have := plusState_re_pos (ι := ι) (fun _ ↦ false)
  rw [h] at this
  simp at this

/-- The uniform state has the largest mixer eigenvalue. -/
@[simp]
theorem mixer_mulVec_plusState :
    mixer ι *ᵥ plusState ι = (Fintype.card ι : ℂ) • plusState ι := by
  ext x
  simp [mixer_mulVec]

/-- The uniform positive unit state is a top eigenvector. -/
theorem hasEigenvector_mixer_plusState :
    End.HasEigenvector (mixer ι).mulVecLin (Fintype.card ι : ℂ) (plusState ι) :=
  ⟨by rw [End.mem_eigenspace_iff, mulVecLin_apply, mixer_mulVec_plusState], plusState_ne_zero⟩

/-- The product of all spins is an eigenvector for the smallest eigenvalue. -/
theorem hasEigenvector_mixer_bot :
    End.HasEigenvector (mixer ι).mulVecLin (-(Fintype.card ι : ℂ))
      (spinCharacter (univ : Finset ι)) := by
  have h := hasEigenvector_mixer (univ : Finset ι)
  have heq : (Fintype.card ι : ℂ) - 2 * Fintype.card ι = -(Fintype.card ι : ℂ) := by ring
  simpa only [card_univ, heq] using h

/-- The top eigenspace is precisely the line through the uniform state. -/
theorem eigenspace_mixer_top :
    End.eigenspace (mixer ι).mulVecLin (Fintype.card ι : ℂ) =
      Submodule.span ℂ {plusState ι} := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hasEigenvector_mixer_plusState.1)
  · rw [finrank_eigenspace_mixer_top, finrank_span_singleton plusState_ne_zero]

/-- The bottom eigenspace is precisely the line through the product of all spins. -/
theorem eigenspace_mixer_bot :
    End.eigenspace (mixer ι).mulVecLin (-(Fintype.card ι : ℂ)) =
      Submodule.span ℂ {spinCharacter (univ : Finset ι)} := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hasEigenvector_mixer_bot.1)
  · rw [finrank_eigenspace_mixer_bot, finrank_span_singleton hasEigenvector_mixer_bot.2]

end TauCeti
