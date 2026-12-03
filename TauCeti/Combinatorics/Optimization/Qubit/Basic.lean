/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Cuts
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic

/-!
# Diagonal Hamiltonians and Pauli operators on qubits

The state space of a register of qubits indexed by a finite type `ι` is `(ι → Bool) → ℂ`: a
vector assigns an amplitude to each configuration `x : ι → Bool`, and the basis state of `x` is
`Pi.single x 1`. Operators are complex matrices indexed by configurations.

A real cost function `C : (ι → Bool) → ℝ` becomes an operator through its **diagonal
Hamiltonian** `TauCeti.diagHam C`, the diagonal matrix with entries `C x`. The map
`C ↦ diagHam C` is an injective homomorphism of real algebras whose values are Hermitian, so the
algebra of cost functions sits inside the operators as the diagonal matrices. Its spectrum is the
range of `C`, the eigenspace of a value `c` is spanned by the basis states of the configurations
with cost `c`, and in particular the lowest eigenspace is spanned by the minimizers of `C`, and
it is one-dimensional exactly when the minimizer is unique. Its exponential is diagonal with
entries `exp (z * C x)`.

The Pauli operator `Z` on qubit `i` is the diagonal Hamiltonian `TauCeti.pauliZ i` of the spin
`spin x i`, and the Pauli operator `X` on qubit `i` is the permutation matrix `TauCeti.pauliX i`
of the bit flip `TauCeti.bitFlip i`. Through the algebra homomorphism, the diagonal Hamiltonian of
the Ising energy `ising J h` is `∑ i, ∑ j, J i j • Z_i Z_j + ∑ i, h i • Z_i`, and that of the cut
weight of a symmetric weight matrix `w` is `∑ i, ∑ j, (w i j / 4) • (1 - Z_i Z_j)`. Conjugating a
diagonal Hamiltonian by `X_i` composes the cost function with the flip of bit `i`; this gives the
relations `X_i² = Z_i² = 1`, `X_i Z_i = -Z_i X_i`, and the commutation of operators on distinct
qubits.

## Main definitions

* `TauCeti.bitFlip i`: the involution of `ι → Bool` negating bit `i`.
* `TauCeti.diagHam`: the diagonal Hamiltonian, as a homomorphism of real algebras.
* `TauCeti.pauliZ i`, `TauCeti.pauliX i`: the Pauli operators `Z` and `X` on qubit `i`.

## Main results

* `TauCeti.diagHam_injective`, `TauCeti.isHermitian_diagHam`: `diagHam` is injective with
  Hermitian values.
* `TauCeti.diagHam_ising`, `Matrix.IsSymm.diagHam_cutWeight`: the diagonal Hamiltonians of Ising
  energies and of symmetric cut weights in terms of the Pauli operators `Z`.
* `TauCeti.spectrum_diagHam`: the real spectrum of `diagHam C` is the range of `C`.
* `TauCeti.eigenspace_diagHam`, `TauCeti.finrank_eigenspace_diagHam`: the eigenspace of a value
  `c` is spanned by the basis states of the configurations of cost `c`, and its dimension is
  their number.
* `TauCeti.eigenspace_diagHam_of_isLeast`, `TauCeti.finrank_eigenspace_diagHam_eq_one_iff`: the
  lowest eigenspace is spanned by the basis states of the minimizers of `C`, and has dimension one
  exactly when the minimizer is unique.
* `TauCeti.exp_smul_diagHam`: `exp (z • diagHam C)` is diagonal with entries `exp (z * C x)`.
* `TauCeti.pauliX_mul_diagHam`: `X_i * diagHam C = diagHam (C ∘ bitFlip i) * X_i`.
* `TauCeti.pauliX_mul_self`, `TauCeti.pauliZ_mul_self`, `TauCeti.pauliX_mul_pauliZ_self`,
  `TauCeti.commute_pauliX`, `TauCeti.commute_pauliZ`, `TauCeti.commute_pauliX_pauliZ`: the Pauli
  relations.

## References

* A. Lucas, *Ising formulations of many NP problems*, Front. Phys. **2** (2014), 5,
  arXiv:1302.5843, §1.1, equation (4).
-/

noncomputable section

public section

open Finset Matrix Module

namespace TauCeti

variable {ι : Type*}

/-! ### Bit flips -/

section BitFlip

variable [DecidableEq ι]

/-- The involution of the configurations `ι → Bool` negating bit `i` and keeping the others. -/
def bitFlip (i : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm (fun x ↦ Function.update x i (!x i)) fun x ↦ by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

theorem bitFlip_apply (i : ι) (x : ι → Bool) : bitFlip i x = Function.update x i (!x i) :=
  (rfl)

@[simp]
theorem bitFlip_apply_self (i : ι) (x : ι → Bool) : bitFlip i x i = !x i := by
  simp [bitFlip_apply]

@[simp]
theorem bitFlip_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : bitFlip i x j = x j := by
  simp [bitFlip_apply, h]

@[simp]
theorem bitFlip_bitFlip (i : ι) (x : ι → Bool) : bitFlip i (bitFlip i x) = x :=
  Function.Involutive.toPerm_involutive _ x

@[simp]
theorem bitFlip_symm (i : ι) : (bitFlip i).symm = bitFlip i :=
  Function.Involutive.toPerm_symm _

@[simp]
theorem bitFlip_mul_self (i : ι) : bitFlip i * bitFlip i = 1 :=
  Equiv.ext (bitFlip_bitFlip i)

/-- Flips of any two bits commute. -/
theorem commute_bitFlip (i j : ι) : Commute (bitFlip i) (bitFlip j) := by
  refine Equiv.ext fun x ↦ funext fun k ↦ ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki hkj
    simp
  · subst hki
    simp [hkj]
  · subst hkj
    simp [hki]
  · simp [hki, hkj]

@[simp]
theorem spin_bitFlip_self (i : ι) (x : ι → Bool) : spin (bitFlip i x) i = -spin x i := by
  cases h : x i <;> simp [h]

@[simp]
theorem spin_bitFlip_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) :
    spin (bitFlip i x) j = spin x j := by
  simp [spin_def, h]

end BitFlip

/-! ### Diagonal Hamiltonians -/

variable [Fintype ι] [DecidableEq ι]

/-- The **diagonal Hamiltonian** of a real cost function `C` on the configurations of the qubits
`ι`: the complex diagonal matrix with entry `C x` at the basis state of `x`. It is a homomorphism
of real algebras from the cost functions to the operators on the qubits. -/
def diagHam : ((ι → Bool) → ℝ) →ₐ[ℝ] Matrix (ι → Bool) (ι → Bool) ℂ :=
  (diagonalAlgHom ℝ).comp ((Algebra.ofId ℝ ℂ).compLeft (ι → Bool))

theorem diagHam_eq_diagonal (C : (ι → Bool) → ℝ) : diagHam C = diagonal fun x ↦ (C x : ℂ) :=
  (rfl)

@[simp]
theorem diagHam_apply_self (C : (ι → Bool) → ℝ) (x : ι → Bool) : diagHam C x x = C x := by
  simp [diagHam_eq_diagonal]

@[simp]
theorem diagHam_apply_of_ne (C : (ι → Bool) → ℝ) {x y : ι → Bool} (h : x ≠ y) :
    diagHam C x y = 0 := by
  simp [diagHam_eq_diagonal, h]

@[simp]
theorem diagHam_mulVec (C : (ι → Bool) → ℝ) (v : (ι → Bool) → ℂ) :
    diagHam C *ᵥ v = fun x ↦ C x * v x := by
  ext x
  simp [diagHam_eq_diagonal, mulVec_diagonal]

@[simp]
theorem diagHam_const (c : ℝ) : diagHam (fun _ : ι → Bool ↦ c) = c • 1 := by
  rw [← Algebra.algebraMap_eq_smul_one, ← AlgHom.commutes diagHam c, Pi.algebraMap_def,
    Algebra.algebraMap_self_apply]

theorem diagHam_injective : Function.Injective (diagHam : _ → Matrix (ι → Bool) (ι → Bool) ℂ) :=
  fun C D h ↦ funext fun x ↦ by
    simpa using congr_fun₂ h x x

@[simp]
theorem diagHam_inj {C D : (ι → Bool) → ℝ} : diagHam C = diagHam D ↔ C = D :=
  diagHam_injective.eq_iff

theorem isHermitian_diagHam (C : (ι → Bool) → ℝ) : (diagHam C).IsHermitian := by
  rw [diagHam_eq_diagonal]
  exact isHermitian_diagonal_ofReal C

/-- Diagonal Hamiltonians commute with each other. -/
theorem commute_diagHam (C D : (ι → Bool) → ℝ) : Commute (diagHam C) (diagHam D) :=
  (Commute.all C D).map diagHam

/-! ### The Pauli operator `Z` -/

/-- The **Pauli operator `Z`** on qubit `i`: the diagonal Hamiltonian of the spin of bit `i`, with
eigenvalue `1` on the basis states where bit `i` is `false` and `-1` where it is `true`. -/
def pauliZ (i : ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  diagHam fun x ↦ spin x i

theorem pauliZ_def (i : ι) : pauliZ i = diagHam fun x ↦ spin x i :=
  (rfl)

@[simp]
theorem pauliZ_mulVec (i : ι) (v : (ι → Bool) → ℂ) : pauliZ i *ᵥ v = fun x ↦ spin x i * v x :=
  diagHam_mulVec _ v

theorem isHermitian_pauliZ (i : ι) : (pauliZ i).IsHermitian :=
  isHermitian_diagHam _

@[simp]
theorem pauliZ_mul_self (i : ι) : pauliZ i * pauliZ i = 1 := by
  rw [pauliZ_def, ← map_mul, ← map_one diagHam]
  congr 1
  ext x
  simp

/-- Pauli operators `Z` on any two qubits commute. -/
theorem commute_pauliZ (i j : ι) : Commute (pauliZ i) (pauliZ j) :=
  commute_diagHam _ _

/-- The diagonal Hamiltonian of the bit `i` is `(1 - Z_i) / 2`. -/
theorem diagHam_bit (i : ι) : diagHam (fun x ↦ bit x i) = (1 / 2 : ℝ) • (1 - pauliZ i) := by
  have : (fun x ↦ bit x i) = (1 / 2 : ℝ) • (1 - fun x : ι → Bool ↦ spin x i) := by
    ext x
    simp [bit_eq_one_sub_spin_div_two]
    ring
  rw [this, map_smul, map_sub, map_one, pauliZ_def]

/-- The diagonal Hamiltonian of the Ising energy `ising J h` is
`∑ i, ∑ j, J i j • Z_i Z_j + ∑ i, h i • Z_i`. -/
theorem diagHam_ising (J : Matrix ι ι ℝ) (h : ι → ℝ) :
    diagHam (ising J h) =
      ∑ i, ∑ j, J i j • (pauliZ i * pauliZ j) + ∑ i, h i • pauliZ i := by
  have : ising J h = ∑ i, ∑ j, J i j • ((fun x : ι → Bool ↦ spin x i) * fun x ↦ spin x j) +
      ∑ i, h i • fun x : ι → Bool ↦ spin x i := by
    ext x
    simp [ising_def, Finset.sum_apply, mul_assoc]
  simp [this, map_sum, pauliZ_def]

end TauCeti

namespace Matrix.IsSymm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open TauCeti

/-- For a symmetric weight matrix `w`, the diagonal Hamiltonian of the cut weight is
`∑ i, ∑ j, (w i j / 4) • (1 - Z_i Z_j)`. -/
theorem diagHam_cutWeight {w : Matrix ι ι ℝ} (hw : w.IsSymm) :
    diagHam (cutWeight w) = ∑ i, ∑ j, (w i j / 4) • (1 - pauliZ i * pauliZ j) := by
  have : cutWeight w = (fun _ ↦ (∑ i, ∑ j, w i j) / 4) - ising ((1 / 4 : ℝ) • w) 0 := by
    ext x
    exact hw.cutWeight_eq_const_sub_ising x
  rw [this, map_sub, diagHam_const, diagHam_ising]
  simp only [smul_sub, Finset.sum_sub_distrib, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero, Matrix.smul_apply, smul_eq_mul, Finset.sum_div, ← Finset.sum_smul,
    one_div_mul_eq_div]

end Matrix.IsSymm

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Spectrum, eigenspaces and exponential -/

/-- The real spectrum of a diagonal Hamiltonian is the range of the cost function. -/
@[simp]
theorem spectrum_diagHam (C : (ι → Bool) → ℝ) : spectrum ℝ (diagHam C) = Set.range C := by
  rw [← spectrum.preimage_algebraMap ℂ, diagHam_eq_diagonal, spectrum_diagonal]
  ext c
  simp

/-- The eigenspace of a diagonal Hamiltonian for the value `c` is spanned by the basis states of
the configurations of cost `c`. -/
theorem eigenspace_diagHam (C : (ι → Bool) → ℝ) (c : ℝ) :
    End.eigenspace (diagHam C).mulVecLin (c : ℂ) =
      Submodule.span ℂ (Pi.basisFun ℂ (ι → Bool) '' {x | C x = c}) := by
  have hf (x : ι → Bool) : (diagHam C).mulVecLin (Pi.basisFun ℂ (ι → Bool) x) =
      (C x : ℂ) • Pi.basisFun ℂ (ι → Bool) x := by
    rw [Pi.basisFun_apply, diagHam_eq_diagonal]
    exact (hasEigenvector_mulVecLin_diagonal _ x).apply_eq_smul
  simpa using (Pi.basisFun ℂ (ι → Bool)).eigenspace_eq_span_image hf (c : ℂ)

/-- The eigenspace of a diagonal Hamiltonian for the value `c` has dimension the number of
configurations of cost `c`. -/
theorem finrank_eigenspace_diagHam (C : (ι → Bool) → ℝ) (c : ℝ) :
    finrank ℂ (End.eigenspace (diagHam C).mulVecLin (c : ℂ)) = Nat.card {x // C x = c} := by
  rw [eigenspace_diagHam, ← Subtype.range_coe_subtype, ← Set.range_comp,
    finrank_span_eq_card ((Pi.basisFun ℂ _).linearIndependent.comp _ Subtype.val_injective),
    Nat.card_eq_fintype_card]

/-- The configurations whose cost is the least eigenvalue of `diagHam C` are the minimizers of
`C`. -/
private theorem setOf_eq_isMinOn_of_isLeast {C : (ι → Bool) → ℝ} {c : ℝ}
    (hc : IsLeast (spectrum ℝ (diagHam C)) c) :
    {x | C x = c} = {x | IsMinOn C Set.univ x} := by
  rw [spectrum_diagHam] at hc
  obtain ⟨⟨x₀, rfl⟩, hle⟩ := hc
  ext x
  simp only [Set.mem_ofPred_eq, isMinOn_univ_iff]
  exact ⟨fun h y ↦ h ▸ hle ⟨y, rfl⟩, fun h ↦ le_antisymm (h x₀) (hle ⟨x, rfl⟩)⟩

/-- The lowest eigenspace of a diagonal Hamiltonian is spanned by the basis states of the
minimizers of the cost function. -/
theorem eigenspace_diagHam_of_isLeast {C : (ι → Bool) → ℝ} {c : ℝ}
    (hc : IsLeast (spectrum ℝ (diagHam C)) c) :
    End.eigenspace (diagHam C).mulVecLin (c : ℂ) =
      Submodule.span ℂ (Pi.basisFun ℂ (ι → Bool) '' {x | IsMinOn C Set.univ x}) := by
  rw [eigenspace_diagHam, setOf_eq_isMinOn_of_isLeast hc]

/-- The lowest eigenspace of a diagonal Hamiltonian is one-dimensional exactly when the cost
function has a unique minimizer. -/
theorem finrank_eigenspace_diagHam_eq_one_iff {C : (ι → Bool) → ℝ} {c : ℝ}
    (hc : IsLeast (spectrum ℝ (diagHam C)) c) :
    finrank ℂ (End.eigenspace (diagHam C).mulVecLin (c : ℂ)) = 1 ↔
      ∃! x, IsMinOn C Set.univ x := by
  rw [finrank_eigenspace_diagHam, Nat.card_eq_one_iff_exists]
  have hset := Set.ext_iff.mp (setOf_eq_isMinOn_of_isLeast hc)
  simp only [Set.mem_ofPred_eq] at hset
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨x, (hset x).mp hx, fun y hy ↦ congrArg Subtype.val (h ⟨y, (hset y).mpr hy⟩)⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, (hset x).mpr hx⟩, fun y ↦ Subtype.ext (h y ((hset y).mp y.property))⟩

/-- The exponential of a complex multiple `z • diagHam C` of a diagonal Hamiltonian is the
diagonal matrix with entries `exp (z * C x)`; for `z = -(γ * I)` with real `γ`, these are the
phases `exp (-(γ * C x) * I)`. -/
theorem exp_smul_diagHam (z : ℂ) (C : (ι → Bool) → ℝ) :
    NormedSpace.exp (z • diagHam C) = diagonal fun x ↦ Complex.exp (z * C x) := by
  rw [diagHam_eq_diagonal, ← diagonal_smul, exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  simp

/-! ### The Pauli operator `X` -/

/-- The **Pauli operator `X`** on qubit `i`: the permutation matrix of the flip of bit `i`, which
exchanges the basis states of `x` and `bitFlip i x`. -/
def pauliX (i : ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  (bitFlip i).permMatrix ℂ

theorem pauliX_def (i : ι) : pauliX i = (bitFlip i).permMatrix ℂ :=
  (rfl)

theorem pauliX_apply (i : ι) (x y : ι → Bool) :
    pauliX i x y = if bitFlip i x = y then 1 else 0 := by
  simp [pauliX_def, eq_comm]

@[simp]
theorem pauliX_mulVec (i : ι) (v : (ι → Bool) → ℂ) : pauliX i *ᵥ v = v ∘ bitFlip i :=
  permMatrix_mulVec _

theorem isHermitian_pauliX (i : ι) : (pauliX i).IsHermitian := by
  rw [IsHermitian, pauliX_def, conjTranspose_permMatrix, Equiv.Perm.inv_def, bitFlip_symm]

@[simp]
theorem pauliX_mul_self (i : ι) : pauliX i * pauliX i = 1 := by
  rw [pauliX_def, ← permMatrix_mul, bitFlip_mul_self, permMatrix_one]

/-- Pauli operators `X` on any two qubits commute. -/
theorem commute_pauliX (i j : ι) : Commute (pauliX i) (pauliX j) := by
  rw [Commute, SemiconjBy, pauliX_def, pauliX_def, ← permMatrix_mul, ← permMatrix_mul,
    (commute_bitFlip i j).eq]

/-- Moving a diagonal Hamiltonian past the Pauli operator `X` on qubit `i` composes the cost
function with the flip of bit `i`. -/
theorem pauliX_mul_diagHam (i : ι) (C : (ι → Bool) → ℝ) :
    pauliX i * diagHam C = diagHam (C ∘ bitFlip i) * pauliX i := by
  ext x y
  rw [diagHam_eq_diagonal, diagHam_eq_diagonal, mul_diagonal, diagonal_mul, pauliX_apply]
  split_ifs with h
  · simp [← h]
  · simp

/-- The Pauli operators `X` and `Z` on the same qubit anticommute. -/
theorem pauliX_mul_pauliZ_self (i : ι) : pauliX i * pauliZ i = -(pauliZ i * pauliX i) := by
  rw [pauliZ_def, pauliX_mul_diagHam, ← neg_mul, ← map_neg]
  congr 2
  ext x
  simp

/-- The Pauli operators `X` and `Z` on distinct qubits commute. -/
theorem commute_pauliX_pauliZ {i j : ι} (h : i ≠ j) : Commute (pauliX i) (pauliZ j) := by
  rw [Commute, SemiconjBy, pauliZ_def, pauliX_mul_diagHam]
  congr 2
  ext x
  simp [Ne.symm h]

end TauCeti
