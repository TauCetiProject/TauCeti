/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.Optimization.Qubit.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The transverse-field mixer

The **transverse-field mixer** on the qubits `ι` is the operator `TauCeti.mixer ι = ∑ i, X_i`,
the sum of the Pauli operators `X` on all qubits. Its entry at `(x, y)` is `1` when the
configurations `x` and `y` differ in exactly one bit and `0` otherwise, so it is the adjacency
matrix of the hypercube on the configurations. It is the driving term of quantum annealing and
of the quantum approximate optimization algorithm, and its top eigenvector, the uniform
superposition `TauCeti.plusState ι`, is the state both start from.

The mixer is diagonalized by the products of spins: for each set `S` of qubits, the vector
`x ↦ ∏ i ∈ S, spin x i` (a Walsh character of the configurations) is an eigenvector with
eigenvalue `n - 2 |S|`, where `n` is the number of qubits, because flipping bit `i` changes its
sign exactly when `i ∈ S`. These `2 ^ n` vectors are pairwise orthogonal, so they form a basis,
`TauCeti.mixerEigenbasis ι`. Everything else follows from this basis: the eigenspaces and their
dimensions `n.choose k`, the spectrum `{n - 2 k}`, the characteristic polynomial, the simplicity
of the extreme eigenvalues `n` and `-n`, and the exponential, whose entry at `(x, y)` only
depends on the number `d` of bits in which `x` and `y` differ.

## Main definitions

* `TauCeti.mixer ι`: the transverse-field mixer `∑ i, X_i`.
* `TauCeti.plusState ι`: the uniform superposition, with every entry `2 ^ (-n / 2)`.
* `TauCeti.mixerEigenbasis ι`: the basis of eigenvectors `x ↦ ∏ i ∈ S, spin x i`.

## Main results

* `TauCeti.mixer_apply_eq_ite`, `TauCeti.mixer_apply_self`: the mixer is the adjacency matrix of
  the hypercube, with zero diagonal.
* `TauCeti.pauliX_mulVec_mixerEigenbasis`, `TauCeti.mixer_mulVec_mixerEigenbasis`,
  `TauCeti.hasEigenvector_mixer`: the vector of `S` is an eigenvector of `X_i` with eigenvalue
  `±1` and of the mixer with eigenvalue `n - 2 |S|`.
* `TauCeti.star_mixerEigenbasis_dotProduct`: the eigenbasis is orthogonal.
* `TauCeti.eigenspace_mixer`, `TauCeti.finrank_eigenspace_mixer`: the eigenspace of `n - 2 k` is
  spanned by the vectors of the sets of size `k`, and has dimension `n.choose k`.
* `TauCeti.spectrum_mixer`, `TauCeti.isGreatest_spectrum_mixer`,
  `TauCeti.isLeast_spectrum_mixer`: the spectrum is `{n - 2 |S|}`, from `-n` to `n`.
* `TauCeti.charpoly_mixer`: the characteristic polynomial is
  `∏ k ∈ range (n + 1), (X - (n - 2 k)) ^ n.choose k`.
* `TauCeti.eigenspace_mixer_card`, `TauCeti.eigenspace_mixer_neg_card`: the top eigenspace is
  spanned by `plusState ι` and the bottom one by `x ↦ ∏ i, spin x i`.
* `TauCeti.star_plusState_dotProduct_plusState`, `TauCeti.norm_plusState`: `plusState ι` is a
  unit vector; `TauCeti.plusState_re_pos` gives its positive entries.
* `TauCeti.toMatrix_mixer_mixerEigenbasis`, `TauCeti.spectrum_mixer_complex`: the diagonal
  matrix in the eigenbasis and the complex spectrum.
* `TauCeti.exp_smul_pauliX`, `TauCeti.exp_neg_mul_I_smul_pauliX`: the single-qubit exponentials
  `exp (z • X_i) = cosh z • 1 + sinh z • X_i` and
  `exp (-(β I) • X_i) = cos β • 1 - (sin β * I) • X_i`.
* `TauCeti.exp_smul_mixer`: the entry of `exp (z • mixer)` at `(x, y)` is the product over the
  qubits of `cosh z` where `x` and `y` agree and `sinh z` where they differ.
* `TauCeti.exp_smul_mixer_apply`, `TauCeti.exp_neg_mul_I_smul_mixer_apply`: the entry of
  `exp (z • mixer)` at `(x, y)` is `cosh z ^ (n - d) * sinh z ^ d`, and that of
  `exp (-(β I) • mixer)` is `cos β ^ (n - d) * (-I sin β) ^ d`.
* `TauCeti.exp_neg_add_pi_mul_I_smul_mixer`, `TauCeti.exp_neg_pi_mul_I_smul_mixer`: shifting `β`
  by `π` multiplies `exp (-(β I) • mixer)` by `(-1) ^ n`, and at `β = π` it is `(-1) ^ n`.

## References

* E. Farhi, J. Goldstone and S. Gutmann, *A quantum approximate optimization algorithm*,
  arXiv:1411.4028, 2014, Section I, for the mixer `B` and the initial state `|s⟩`.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Chapter 1, for
  the Walsh characters; `TauCeti.walsh` is their form on `ι → ZMod 2`.
-/

noncomputable section

public section

open Finset Matrix Module Polynomial

namespace TauCeti

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-! ### The mixer and the uniform superposition -/

/-- The **transverse-field mixer** on the qubits `ι`: the sum `∑ i, X_i` of the Pauli operators `X`
on all qubits. Its entry at `(x, y)` is `1` when `x` and `y` differ in exactly one bit and `0`
otherwise. -/
def mixer : Matrix (ι → Bool) (ι → Bool) ℂ :=
  ∑ i, pauliX i

/-- The **uniform superposition** of the qubits `ι`: the vector with every entry `2 ^ (-n / 2)`,
`n = Fintype.card ι`. It is the unit vector spanning the top eigenspace of the mixer. -/
def plusState : (ι → Bool) → ℂ :=
  fun _ ↦ ((√2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι

variable {ι}

theorem mixer_def : mixer ι = ∑ i, pauliX i :=
  (rfl)

omit [DecidableEq ι] in
@[simp]
theorem plusState_apply (x : ι → Bool) : plusState ι x = ((√2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι :=
  (rfl)

omit [DecidableEq ι] in
/-- Every amplitude of the uniform superposition has squared modulus `2⁻¹ ^ n`. -/
theorem norm_plusState_apply_sq (x : ι → Bool) :
    ‖plusState ι x‖ ^ 2 = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  simp [← pow_mul, pow_mul', Real.sq_sqrt]

/-- The mixer sends a vector `v` to the sum of its values at the one-bit flips. -/
@[simp]
theorem mixer_mulVec (v : (ι → Bool) → ℂ) : mixer ι *ᵥ v = fun x ↦ ∑ i, v (bitFlip i x) := by
  ext x
  simp [mixer_def, sum_mulVec, Finset.sum_apply]

/-- The entry of the mixer at `(x, y)` is the number of bits whose flip takes `x` to `y`. -/
theorem mixer_apply (x y : ι → Bool) : mixer ι x y = #{i | bitFlip i x = y} := by
  simp [mixer_def, Matrix.sum_apply, pauliX_apply]

/-- The entry of the mixer at `(x, y)` is `1` when `x` and `y` differ in exactly one bit and `0`
otherwise: the mixer is the adjacency matrix of the hypercube. -/
theorem mixer_apply_eq_ite (x y : ι → Bool) :
    mixer ι x y = if #{i | x i ≠ y i} = 1 then 1 else 0 := by
  have h (i : ι) : bitFlip i x = y ↔ ({j | x j ≠ y j} : Finset ι) = {i} := by
    simp only [funext_iff, Finset.ext_iff, bitFlip_apply, Function.update_apply, mem_filter,
      mem_univ, true_and, mem_singleton]
    refine forall_congr' fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj <;> cases x j <;> cases y j <;> simp [*]
  rw [mixer_apply, filter_congr fun i _ ↦ h i]
  split_ifs with hd
  · obtain ⟨k, hk⟩ := card_eq_one.mp hd
    simp [hk, filter_eq]
  · simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
    exact fun i hi ↦ hd (by rw [hi, card_singleton])

/-- The mixer has zero diagonal. -/
@[simp]
theorem mixer_apply_self (x : ι → Bool) : mixer ι x x = 0 := by
  simp [mixer_apply_eq_ite]

/-- The mixer is Hermitian. -/
theorem isHermitian_mixer : (mixer ι).IsHermitian := by
  simp only [IsHermitian, mixer_def, conjTranspose_sum, (isHermitian_pauliX _).eq]

/-! ### The eigenbasis -/

/-- Summing `-c` over the qubits of `S` and `c` over the others gives `(n - 2 |S|) c`. -/
private theorem sum_ite_mem_neg (S : Finset ι) (c : ℂ) :
    ∑ i, (if i ∈ S then -c else c) = ((Fintype.card ι : ℂ) - 2 * #S) * c := by
  have h (i : ι) : (if i ∈ S then -c else c) = c - 2 * if i ∈ S then c else 0 := by
    split_ifs <;> ring
  simp only [h, sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const, card_univ,
    nsmul_eq_mul]
  ring

/-- The spin product over a set `S` of qubits, written as a product over all qubits of a function
of one bit. -/
private theorem prod_spin_eq_prod_ite (S : Finset ι) (x : ι → Bool) :
    ∏ i ∈ S, (spin x i : ℂ) = ∏ i, if i ∈ S then (if x i then -1 else 1) else 1 := by
  rw [prod_ite_mem, univ_inter]
  exact prod_congr rfl fun i _ ↦ by cases h : x i <;> simp [h]

/-- A sum over the configurations of a function in product form times the spin product over `S`
factors as a product over the qubits of one-bit sums. -/
private theorem sum_prod_mul_prod_spin (g : ι → Bool → ℂ) (S : Finset ι) :
    ∑ y : ι → Bool, (∏ i, g i (y i)) * ∏ i ∈ S, (spin y i : ℂ) =
      ∏ i, ∑ b, g i b * if i ∈ S then (if b then -1 else 1) else 1 := by
  simp only [prod_spin_eq_prod_ite, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun i b ↦ g i b * if i ∈ S then (if b then -1 else 1) else 1).symm

/-- The spin products over two sets of qubits are orthogonal unless the sets are equal. -/
private theorem dotProduct_prod_spin (S T : Finset ι) :
    (fun x ↦ ∏ i ∈ S, (spin x i : ℂ)) ⬝ᵥ (fun x ↦ ∏ i ∈ T, (spin x i : ℂ)) =
      if S = T then 2 ^ Fintype.card ι else 0 := by
  have hf (i : ι) : ∑ b : Bool, (if i ∈ S then (if b then -1 else 1) else 1) *
      (if i ∈ T then (if b then -1 else 1) else 1 : ℂ) = if (i ∈ S ↔ i ∈ T) then 2 else 0 := by
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> norm_num [hS, hT]
  rw [dotProduct]
  simp only [prod_spin_eq_prod_ite S]
  rw [sum_prod_mul_prod_spin fun i b ↦ if i ∈ S then (if b then -1 else 1) else 1]
  simp only [hf, Fintype.prod_ite_zero, prod_const, card_univ, ← Finset.ext_iff]

variable (ι) in
/-- The **eigenbasis of the mixer**: the `2 ^ n` vectors `x ↦ ∏ i ∈ S, spin x i`, one for each set
`S` of qubits. These are the Walsh characters of the configurations; they are pairwise
orthogonal, and the vector of `S` is an eigenvector of the mixer with eigenvalue `n - 2 |S|`. -/
def mixerEigenbasis : Basis (Finset ι) ℂ ((ι → Bool) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_dotProduct_diagonal (w := fun T x ↦ ∏ i ∈ T, (spin x i : ℂ))
      (c := fun _ ↦ 2 ^ Fintype.card ι)
      (fun _ ↦ (IsRegular.of_ne_zero (pow_ne_zero _ two_ne_zero)).right)
      (fun S ↦ (dotProduct_prod_spin S S).trans (by simp))
      (fun S T h ↦ (dotProduct_prod_spin S T).trans (by simp [h])))
    (by simp [Module.finrank_fintype_fun_eq_card])

@[simp]
theorem mixerEigenbasis_apply (S : Finset ι) (x : ι → Bool) :
    mixerEigenbasis ι S x = ∏ i ∈ S, (spin x i : ℂ) := by
  simp [mixerEigenbasis]

/-- The eigenbasis of the mixer is orthogonal: the Hermitian inner product of the vectors of `S`
and `T` is `2 ^ n` if `S = T` and `0` otherwise. -/
theorem star_mixerEigenbasis_dotProduct (S T : Finset ι) :
    star (mixerEigenbasis ι S) ⬝ᵥ mixerEigenbasis ι T =
      if S = T then 2 ^ Fintype.card ι else 0 := by
  rw [← dotProduct_prod_spin]
  simp [dotProduct]

/-- The vector of `S` in the eigenbasis is an eigenvector of `X_i` with eigenvalue `-1` if `i ∈ S`
and `1` otherwise. -/
theorem pauliX_mulVec_mixerEigenbasis (i : ι) (S : Finset ι) :
    pauliX i *ᵥ mixerEigenbasis ι S =
      (if i ∈ S then (-1 : ℂ) else 1) • mixerEigenbasis ι S := by
  ext x
  simpa [apply_ite] using congr(($(prod_spin_bitFlip S i x) : ℂ))

/-- The vector of `S` in the eigenbasis is an eigenvector of the mixer with eigenvalue
`n - 2 |S|`. -/
theorem mixer_mulVec_mixerEigenbasis (S : Finset ι) :
    mixer ι *ᵥ mixerEigenbasis ι S =
      ((Fintype.card ι : ℂ) - 2 * #S) • mixerEigenbasis ι S := by
  rw [mixer_def, sum_mulVec]
  simp_rw [pauliX_mulVec_mixerEigenbasis, ← sum_smul]
  rw [sum_ite_mem_neg S 1, mul_one]

/-- The Hermitian inner products of the mixer eigenbasis express its orthogonality. -/
theorem inner_mixerEigenbasis (S T : Finset ι) :
    inner ℂ (WithLp.toLp 2 (mixerEigenbasis ι S)) (WithLp.toLp 2 (mixerEigenbasis ι T)) =
      if S = T then (2 : ℂ) ^ Fintype.card ι else 0 := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_mixerEigenbasis_dotProduct]

private theorem mulVecLin_mixer_mixerEigenbasis (S : Finset ι) :
    (mixer ι).mulVecLin (mixerEigenbasis ι S) =
      ((Fintype.card ι : ℂ) - 2 * #S) • mixerEigenbasis ι S := by
  rw [mulVecLin_apply, mixer_mulVec_mixerEigenbasis]

/-- The vector of `S` in the eigenbasis is an eigenvector of the mixer with eigenvalue
`n - 2 |S|`, in the language of `Module.End.HasEigenvector`. -/
theorem hasEigenvector_mixer (S : Finset ι) :
    End.HasEigenvector (mixer ι).mulVecLin ((Fintype.card ι : ℂ) - 2 * #S)
      (mixerEigenbasis ι S) :=
  End.hasEigenvector_iff.mpr
    ⟨End.mem_eigenspace_iff.mpr (mulVecLin_mixer_mixerEigenbasis S), (mixerEigenbasis ι).ne_zero S⟩

/-- The mixer is diagonal in its spin-product eigenbasis. -/
theorem toMatrix_mixer_mixerEigenbasis :
    LinearMap.toMatrix (mixerEigenbasis ι) (mixerEigenbasis ι) (mixer ι).mulVecLin =
      diagonal (fun S : Finset ι ↦ (Fintype.card ι : ℂ) - 2 * S.card) :=
  ((mixerEigenbasis ι).toMatrix_eq_diagonal_iff _ _ _).2 mulVecLin_mixer_mixerEigenbasis

/-- The complex spectrum consists of the values `card ι - 2 * card S`. -/
theorem spectrum_mixer_complex :
    spectrum ℂ (mixer ι) =
      Set.range (fun S : Finset ι ↦ (Fintype.card ι : ℂ) - 2 * S.card) := by
  rw [← spectrum_mulVecLin, ← LinearMap.spectrum_toMatrix _ (mixerEigenbasis ι),
    toMatrix_mixer_mixerEigenbasis, spectrum_diagonal]

/-! ### Eigenspaces, spectrum and characteristic polynomial -/

/-- The eigenspace of the mixer for `μ` is spanned by the vectors of the eigenbasis of the sets
`S` with `n - 2 |S| = μ`. -/
theorem eigenspace_mixer (μ : ℂ) :
    End.eigenspace (mixer ι).mulVecLin μ =
      Submodule.span ℂ (mixerEigenbasis ι '' {S | (Fintype.card ι : ℂ) - 2 * #S = μ}) :=
  (mixerEigenbasis ι).eigenspace_eq_span_image mulVecLin_mixer_mixerEigenbasis μ

omit [DecidableEq ι] in
/-- The eigenvalue `n - 2 |S|` determines the size of `S`. -/
private theorem card_sub_two_mul_eq_iff {S : Finset ι} {k : ℕ} :
    (Fintype.card ι : ℂ) - 2 * #S = Fintype.card ι - 2 * k ↔ #S = k := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have : ((#S : ℕ) : ℂ) = k := by linear_combination -h / 2
  exact_mod_cast this

/-- The eigenspace of the mixer for `n - 2 k` has dimension `n.choose k`, the number of sets of `k`
qubits; in particular it is `0` for `k > n`. -/
theorem finrank_eigenspace_mixer (k : ℕ) :
    finrank ℂ (End.eigenspace (mixer ι).mulVecLin ((Fintype.card ι : ℂ) - 2 * k)) =
      (Fintype.card ι).choose k := by
  rw [(mixerEigenbasis ι).finrank_eigenspace_eq_card mulVecLin_mixer_mixerEigenbasis,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ card_sub_two_mul_eq_iff),
    Nat.card_eq_fintype_card, Fintype.card_finset_len]

/-- The real spectrum of the mixer consists of the numbers `n - 2 |S|`, for the sets `S` of
qubits. -/
theorem spectrum_mixer :
    spectrum ℝ (mixer ι) = Set.range fun S : Finset ι ↦ (Fintype.card ι : ℝ) - 2 * #S := by
  rw [← spectrum.preimage_algebraMap ℂ, spectrum_mixer_complex]
  ext μ
  simp only [Set.mem_preimage, Set.mem_range, Complex.coe_algebraMap]
  exact exists_congr fun S ↦ by norm_cast

/-- The largest eigenvalue of the mixer is the number `n` of qubits. -/
theorem isGreatest_spectrum_mixer : IsGreatest (spectrum ℝ (mixer ι)) (Fintype.card ι) := by
  rw [spectrum_mixer]
  refine ⟨⟨∅, by simp⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  have : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  linarith

/-- The smallest eigenvalue of the mixer is `-n`. -/
theorem isLeast_spectrum_mixer : IsLeast (spectrum ℝ (mixer ι)) (-Fintype.card ι) := by
  rw [spectrum_mixer]
  refine ⟨⟨univ, by simp only [card_univ]; ring⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  have : (#S : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ S
  linarith

/-- **The characteristic polynomial of the mixer** is `∏ k ∈ range (n + 1), (X - (n - 2 k)) ^
n.choose k`. -/
theorem charpoly_mixer :
    (mixer ι).charpoly =
      ∏ k ∈ range (Fintype.card ι + 1),
        (X - C ((Fintype.card ι : ℂ) - 2 * k)) ^ (Fintype.card ι).choose k := by
  rw [← charpoly_mulVecLin, LinearMap.charpoly_eq_prod_of_apply_eq_smul (mixerEigenbasis ι)
    mulVecLin_mixer_mixerEigenbasis]
  have hmaps (S : Finset ι) (_ : S ∈ (univ : Finset (Finset ι))) :
      #S ∈ range (Fintype.card ι + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S))
  rw [← prod_fiberwise_of_maps_to' hmaps fun k : ℕ ↦ X - C ((Fintype.card ι : ℂ) - 2 * k)]
  refine prod_congr rfl fun k _ ↦ ?_
  simp [prod_const]

/-! ### The extreme eigenspaces -/

/-- The uniform superposition is the multiple `2 ^ (-n / 2)` of the constant vector `1`, the
vector of `∅` in the eigenbasis. -/
theorem plusState_eq_smul_mixerEigenbasis_empty :
    plusState ι = (((√2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι) • mixerEigenbasis ι ∅ := by
  ext x
  simp

/-- The uniform superposition is an eigenvector of the mixer with eigenvalue `n`. -/
theorem mixer_mulVec_plusState : mixer ι *ᵥ plusState ι = (Fintype.card ι : ℂ) • plusState ι := by
  rw [plusState_eq_smul_mixerEigenbasis_empty, mulVec_smul, mixer_mulVec_mixerEigenbasis,
    smul_comm]
  simp

/-- The uniform superposition is a unit vector. -/
theorem star_plusState_dotProduct_plusState : star (plusState ι) ⬝ᵥ plusState ι = 1 := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  simp [dotProduct, ← mul_inv, ← mul_pow, h2]

/-- **The top eigenvalue of the mixer is simple**: its eigenspace for `n` is spanned by the uniform
superposition. -/
theorem eigenspace_mixer_card :
    End.eigenspace (mixer ι).mulVecLin (Fintype.card ι : ℂ) =
      Submodule.span ℂ {plusState ι} := by
  have hset : {S : Finset ι | (Fintype.card ι : ℂ) - 2 * #S = Fintype.card ι} = {∅} := by
    ext S
    simp
  rw [eigenspace_mixer, hset, Set.image_singleton, plusState_eq_smul_mixerEigenbasis_empty,
    Submodule.span_singleton_smul_eq (Ne.isUnit (by simp))]

/-- **The bottom eigenvalue of the mixer is simple**: its eigenspace for `-n` is spanned by the
product `x ↦ ∏ i, spin x i` of all spins. -/
theorem eigenspace_mixer_neg_card :
    End.eigenspace (mixer ι).mulVecLin (-(Fintype.card ι : ℂ)) =
      Submodule.span ℂ {fun x ↦ ∏ i, (spin x i : ℂ)} := by
  have hset : {S : Finset ι | (Fintype.card ι : ℂ) - 2 * #S = -Fintype.card ι} = {univ} := by
    ext S
    have h := card_sub_two_mul_eq_iff (S := S) (k := Fintype.card ι)
    rw [show (Fintype.card ι : ℂ) - 2 * (Fintype.card ι : ℕ) = -Fintype.card ι by ring,
      card_eq_iff_eq_univ] at h
    simpa using h
  rw [eigenspace_mixer, hset, Set.image_singleton]
  congr 2
  ext x
  simp

omit [DecidableEq ι] in
/-- The entries of the uniform state are positive real numbers. -/
theorem plusState_re_pos (x : ι → Bool) : 0 < (plusState ι x).re := by
  simp only [plusState_apply, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

omit [DecidableEq ι] in
/-- The uniform state is nonzero, including on an empty register. -/
theorem plusState_ne_zero : plusState ι ≠ 0 := by
  intro h
  have := plusState_re_pos (ι := ι) (fun _ ↦ false)
  rw [h] at this
  simp at this

/-- The uniform state has Euclidean norm one. -/
@[simp]
theorem norm_plusState : ‖WithLp.toLp 2 (plusState ι)‖ = 1 := by
  have h : inner ℂ (WithLp.toLp 2 (plusState ι)) (WithLp.toLp 2 (plusState ι)) = 1 := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_plusState_dotProduct_plusState]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h]
  norm_num

/-- The uniform positive unit state is a top eigenvector. -/
theorem hasEigenvector_mixer_plusState :
    End.HasEigenvector (mixer ι).mulVecLin (Fintype.card ι : ℂ) (plusState ι) :=
  End.hasEigenvector_iff.mpr
    ⟨End.mem_eigenspace_iff.mpr (by rw [mulVecLin_apply, mixer_mulVec_plusState]),
      plusState_ne_zero⟩

/-! ### The exponential -/

/-- The exponential of `z • X_i` is `cosh z • 1 + sinh z • X_i`. -/
theorem exp_smul_pauliX (z : ℂ) (i : ι) :
    NormedSpace.exp (z • pauliX i) = Complex.cosh z • 1 + Complex.sinh z • pauliX i := by
  refine toLin'.injective ((mixerEigenbasis ι).ext fun S ↦ ?_)
  have hA : (z • pauliX i) *ᵥ mixerEigenbasis ι S =
      ((if i ∈ S then (-1 : ℂ) else 1) * z) • mixerEigenbasis ι S := by
    rw [smul_mulVec, pauliX_mulVec_mixerEigenbasis, smul_smul, mul_comm]
  simp only [toLin'_apply', mulVecLin_apply, add_mulVec, smul_mulVec, one_mulVec,
    pauliX_mulVec_mixerEigenbasis]
  rw [Matrix.exp_mulVec_of_mulVec_eq_smul hA, ← Complex.exp_eq_exp_ℂ, smul_smul, ← add_smul]
  congr 1
  by_cases hi : i ∈ S
  · simp [hi, ← Complex.cosh_sub_sinh, sub_eq_add_neg]
  · simp [hi, ← Complex.cosh_add_sinh]

/-- The single-qubit mixing operator is `cos β • 1 - (sin β * I) • X_i`. -/
theorem exp_neg_mul_I_smul_pauliX (β : ℂ) (i : ι) :
    NormedSpace.exp (-(β * Complex.I) • pauliX i) =
      Complex.cos β • 1 - (Complex.sin β * Complex.I) • pauliX i := by
  rw [exp_smul_pauliX, Complex.cosh_neg, Complex.sinh_neg, Complex.cosh_mul_I, Complex.sinh_mul_I,
    neg_smul, sub_eq_add_neg]

/-- The matrix with entry `∏ i, (cosh z if x i = y i, sinh z otherwise)` at `(x, y)` scales the
vector of `S` in the eigenbasis by `exp ((n - 2 |S|) z)`. -/
private theorem prod_cosh_sinh_mulVec_mixerEigenbasis (z : ℂ) (S : Finset ι) :
    (of fun x y : ι → Bool ↦ ∏ i, if x i = y i then Complex.cosh z else Complex.sinh z) *ᵥ
        mixerEigenbasis ι S =
      Complex.exp (((Fintype.card ι : ℂ) - 2 * #S) * z) • mixerEigenbasis ι S := by
  ext x
  -- each qubit contributes `exp z`, or `exp (-z)` times its spin when it lies in `S`
  have hf (i : ι) : ∑ b, (if x i = b then Complex.cosh z else Complex.sinh z) *
      (if i ∈ S then (if b then -1 else 1) else 1) =
      Complex.exp (if i ∈ S then -z else z) * if i ∈ S then (if x i then -1 else 1) else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> cases h : x i <;>
      simp [hi, ← Complex.cosh_add_sinh, add_comm]
  simp only [mulVec, dotProduct, of_apply, mixerEigenbasis_apply]
  rw [sum_prod_mul_prod_spin fun i b ↦ if x i = b then Complex.cosh z else Complex.sinh z,
    prod_congr rfl fun i _ ↦ hf i, prod_mul_distrib, ← Complex.exp_sum]
  simp [sum_ite_mem_neg, prod_spin_eq_prod_ite]

/-- **The exponential of the mixer as a product over the qubits.** For complex `z`, the entry of
`exp (z • mixer)` at `(x, y)` is the product over the qubits of `cosh z` where `x` and `y` agree
and `sinh z` where they differ. Informally, this is the entry of the `n`-fold tensor power of
the one-qubit `cosh z + sinh z X`. -/
theorem exp_smul_mixer (z : ℂ) :
    NormedSpace.exp (z • mixer ι) =
      of fun x y ↦ ∏ i, if x i = y i then Complex.cosh z else Complex.sinh z := by
  have hA (S : Finset ι) : (z • mixer ι) *ᵥ mixerEigenbasis ι S =
      (((Fintype.card ι : ℂ) - 2 * #S) * z) • mixerEigenbasis ι S := by
    rw [smul_mulVec, mixer_mulVec_mixerEigenbasis, smul_smul, mul_comm]
  refine toLin'.injective ((mixerEigenbasis ι).ext fun S ↦ ?_)
  simp only [toLin'_apply', mulVecLin_apply]
  rw [exp_mulVec_of_mulVec_eq_smul (hA S),
    prod_cosh_sinh_mulVec_mixerEigenbasis, Complex.exp_eq_exp_ℂ]

/-- **The exponential of the mixer.** For complex `z`, the entry of `exp (z • mixer)` at `(x, y)`
is `cosh z ^ (n - d) * sinh z ^ d`, where `d` is the number of bits in which `x` and `y`
differ. -/
theorem exp_smul_mixer_apply (z : ℂ) (x y : ι → Bool) :
    NormedSpace.exp (z • mixer ι) x y =
      Complex.cosh z ^ (Fintype.card ι - #{i | x i ≠ y i}) *
        Complex.sinh z ^ #{i | x i ≠ y i} := by
  rw [exp_smul_mixer, of_apply, prod_ite, prod_const, prod_const]
  congr 2
  have h := card_filter_add_card_filter_not (s := univ) fun i ↦ x i = y i
  simp only [card_univ, ne_eq] at h ⊢
  omega

/-- **The mixing operator.** For complex `β`, the entry of `exp (-(β I) • mixer)` at `(x, y)` is
`cos β ^ (n - d) * (-I sin β) ^ d`, where `d` is the number of bits in which `x` and `y` differ.
For real `β` this is the QAOA mixing unitary. -/
theorem exp_neg_mul_I_smul_mixer_apply (β : ℂ) (x y : ι → Bool) :
    NormedSpace.exp (-(β * Complex.I) • mixer ι) x y =
      Complex.cos β ^ (Fintype.card ι - #{i | x i ≠ y i}) *
        (-(Complex.sin β * Complex.I)) ^ #{i | x i ≠ y i} := by
  rw [exp_smul_mixer_apply, Complex.cosh_neg, Complex.sinh_neg, Complex.cosh_mul_I,
    Complex.sinh_mul_I]

/-- **The mixing operator is `π`-periodic up to sign.** Shifting `β` by `π` multiplies
`exp (-(β I) • mixer)` by `(-1) ^ n`, `n` the number of qubits. -/
theorem exp_neg_add_pi_mul_I_smul_mixer (β : ℂ) :
    NormedSpace.exp (-((β + Real.pi) * Complex.I) • mixer ι) =
      (-1 : ℂ) ^ Fintype.card ι • NormedSpace.exp (-(β * Complex.I) • mixer ι) := by
  ext x y
  have hd : #{i | x i ≠ y i} ≤ Fintype.card ι := card_le_univ _
  rw [Matrix.smul_apply, exp_neg_mul_I_smul_mixer_apply, exp_neg_mul_I_smul_mixer_apply,
    Complex.cos_add_pi, Complex.sin_add_pi, smul_eq_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  -- the sign is `(-1) ^ k` from the cosines times `(-1) ^ d` from the sines
  rw [hk, Nat.add_sub_cancel_left, neg_pow (Complex.cos β), pow_add,
    show -(-Complex.sin β * Complex.I) = -1 * -(Complex.sin β * Complex.I) by ring, mul_pow]
  ring

/-- The mixing operator at `β = π` is the scalar `(-1) ^ n`. -/
theorem exp_neg_pi_mul_I_smul_mixer :
    NormedSpace.exp (-(Real.pi * Complex.I) • mixer ι) = (-1 : ℂ) ^ Fintype.card ι • 1 := by
  simpa using exp_neg_add_pi_mul_I_smul_mixer (ι := ι) 0

end TauCeti
