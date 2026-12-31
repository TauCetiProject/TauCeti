/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.LinearAlgebra.BilinearForm.Polarization
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Module.ZMod.Sign
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Finite

/-!
# Pauli operators on qubits

A register of qubits indexed by a finite type `ι` has the configurations `s : ι → ZMod 2` as its
classical states. Its state space is the space `(ι → ZMod 2) → ℂ` of complex functions on the
configurations, and its operators are the matrices indexed by configurations, acting by
`Matrix.mulVec`.

For `a b : ι → ZMod 2`, the **Pauli operator** `pauliOp a b = X(a) Z(b)` sends the basis vector of
the configuration `s` to `(-1) ^ (b ⬝ᵥ s)` times the basis vector of `s + a`: the phase flip
`Z(b)` multiplies by the sign of `b ⬝ᵥ s`, and the bit flip `X(a)` shifts by `a`. On one qubit,
`X(1)` and `Z(1)` are the Pauli matrices `σₓ` and `σ_z`, and `X(1) Z(1)` is `-i σ_y`; on several
qubits the Pauli operators are, up to the phases `±1, ±i`, the tensor products of `1, σₓ, σ_y, σ_z`.
These are the errors against which quantum error-correcting codes are measured, and their algebra
is governed by the binary symplectic form

  `ω((a, b), (a', b')) = a ⬝ᵥ b' + b ⬝ᵥ a'`

on `(ι → ZMod 2) × (ι → ZMod 2)`:

* the product rule `X(a) Z(b) · X(a') Z(b') = (-1) ^ (b ⬝ᵥ a') X(a + a') Z(b + b')`;
* two Pauli operators commute when `ω` vanishes on their labels and anticommute otherwise;
* trace orthogonality: `tr ((X(a) Z(b))ᴴ X(a') Z(b'))` is `2 ^ |ι|` when `(a, b) = (a', b')` and `0`
  otherwise, so the `4 ^ |ι|` Pauli operators form a basis of the operators, and the coordinates
  of an operator in this basis are normalized traces.

The symplectic form is the skew part of the polarized form `((a, b), (a', b')) ↦ a ⬝ᵥ b'` of the
dot product (`LinearMap.polarizedForm`), and the Pauli operators are, up to the sign
`(-1) ^ (a ⬝ᵥ b)`, the operators of the polarized Schrödinger representation
(`LinearMap.polarizedSchroedinger`) of the Heisenberg group of this pairing for the sign
character `p ↦ (-1) ^ p` of `ZMod 2`; their trace is the character of that representation.

## Main definitions

* `TauCeti.pauliOp a b`: the Pauli operator `X(a) Z(b)`.
* `TauCeti.pauliHermUnit a b`: the Hermitian Pauli involution `i ^ (a ⬝ᵥ b) X(a) Z(b)` as a unit.
* `TauCeti.symplecticForm`: the binary symplectic form on `(ι → ZMod 2) × (ι → ZMod 2)`.
* `TauCeti.pauliBasis`: the Pauli operators as a basis of the operators.

## Main results

* `TauCeti.pauliOp_mulVec_single`: the action of `X(a) Z(b)` on basis vectors.
* `TauCeti.pauliOp_eq_smul_toMatrix'_polarizedSchroedinger`: `X(a) Z(b)` is `(-1) ^ (a ⬝ᵥ b)`
  times the polarized Schrödinger operator of `(0, (a, b))`.
* `TauCeti.pauliOp_mul_pauliOp`: the product rule.
* `TauCeti.coe_mul_of_eq_smul_pauliOp`, `TauCeti.coe_inv_of_eq_smul_pauliOp`: product and inverse
  rules for invertible operators that are scalar multiples of Pauli operators.
* `TauCeti.conjTranspose_pauliOp`: `(X(a) Z(b))ᴴ = (-1) ^ (a ⬝ᵥ b) X(a) Z(b)`; so Pauli operators
  are unitary (`TauCeti.pauliOp_mem_unitaryGroup`), Hermitian exactly when `a ⬝ᵥ b = 0`
  (`TauCeti.isHermitian_pauliOp_iff`), and `i ^ (a ⬝ᵥ b) X(a) Z(b)` is a Hermitian involution
  (`TauCeti.isHermitian_I_pow_smul_pauliOp`, `TauCeti.I_pow_smul_pauliOp_mul_self`), packaged as the
  unit `TauCeti.pauliHermUnit` (`TauCeti.pauliHermUnit_zero_zero`).
* `TauCeti.nondegenerate_symplecticForm`: the binary symplectic form is nondegenerate.
* `TauCeti.commute_pauliOp_iff`, `TauCeti.commute_pauliHermUnit_iff`: `X(a) Z(b)` and
  `X(a') Z(b')` (or their Hermitian units) commute if and only if `ω((a, b), (a', b')) = 0`, and
  `TauCeti.pauliOp_mul_pauliOp_eq_neg_iff`: they anticommute otherwise.
* `TauCeti.trace_pauliOp`, `TauCeti.trace_conjTranspose_pauliOp_mul_pauliOp`: trace orthogonality,
  and `TauCeti.trace_conjTranspose_pauliOp_mul_sum`: it extracts the coefficients of a linear
  combination of Pauli operators.
* `TauCeti.linearIndependent_pauliOp`, `TauCeti.span_pauliOp_eq_top`: the Pauli operators are a
  basis, and `TauCeti.pauliBasis_repr_apply` gives the coordinates as traces.

## References

* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, *Quantum error correction via
  codes over GF(4)*, IEEE Transactions on Information Theory 44 (1998), §2;
  arXiv:quant-ph/9608006.
* D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), §3.1; arXiv:0904.2557.
-/

public section

open Matrix Module Multiplicative

namespace TauCeti

attribute [local instance] trivialMulDistribMulAction

variable {ι : Type*} [Fintype ι]

/-- The sign `(-1) ^ p.val` on `ZMod 2` is the additive character `AddChar.zmodChar 2` at `-1`,
so it is multiplicative in `p`. -/
private theorem neg_one_pow_val_add (p q : ZMod 2) :
    (-1 : ℂ) ^ (p + q).val = (-1) ^ p.val * (-1) ^ q.val :=
  (AddChar.zmodChar 2 (neg_one_sq (R := ℂ))).map_add_eq_mul p q

/-- The sign `(-1) ^ p.val` on `ZMod 2` squares to `1`. -/
private theorem neg_one_pow_val_mul_self (p : ZMod 2) : (-1 : ℂ) ^ p.val * (-1) ^ p.val = 1 := by
  rw [← neg_one_pow_val_add, ZModModule.add_self, ZMod.val_zero, pow_zero]

/-- The sign `(-1) ^ p.val` on `ZMod 2` is `1` exactly when `p = 0`. -/
private theorem neg_one_pow_val_eq_one_iff (p : ZMod 2) : (-1 : ℂ) ^ p.val = 1 ↔ p = 0 := by
  rcases p.eq_zero_or_eq_one with rfl | rfl <;> norm_num [ZMod.val_one]

/-- For `p : ZMod 2`, conjugating the phase `i ^ p.val` and multiplying by the sign `(-1) ^ p.val`
gives the phase back. -/
private theorem star_I_pow_val_mul_neg_one_pow_val (p : ZMod 2) :
    star (Complex.I ^ p.val) * (-1) ^ p.val = Complex.I ^ p.val := by
  rcases p.eq_zero_or_eq_one with rfl | rfl <;> simp [ZMod.val_one]

/-- For `p : ZMod 2`, the phase `i ^ p.val` squares to the sign `(-1) ^ p.val`. -/
private theorem I_pow_val_mul_self_mul_neg_one_pow_val (p : ZMod 2) :
    Complex.I ^ p.val * Complex.I ^ p.val * (-1) ^ p.val = 1 := by
  rcases p.eq_zero_or_eq_one with rfl | rfl <;> simp [ZMod.val_one]

/-! ### Pauli operators and the product rule -/

/-- The **Pauli operator** `X(a) Z(b)` on the qubits indexed by `ι`: its entry in row `s` and
column `t` is `(-1) ^ (b ⬝ᵥ t)` when `s = t + a` and `0` otherwise. It sends the basis vector of
`t` to `(-1) ^ (b ⬝ᵥ t)` times the basis vector of `t + a`. -/
noncomputable def pauliOp (a b : ι → ZMod 2) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun s t ↦ if s = t + a then (-1) ^ (b ⬝ᵥ t).val else 0

/-- The entries of `X(a) Z(b)`. -/
theorem pauliOp_apply (a b s t : ι → ZMod 2) :
    pauliOp a b s t = if s = t + a then (-1) ^ (b ⬝ᵥ t).val else 0 := (rfl)

/-- `X(0) Z(0)` is the identity. -/
@[simp]
theorem pauliOp_zero_zero : pauliOp (0 : ι → ZMod 2) 0 = 1 := by
  ext s t
  simp [pauliOp_apply, Matrix.one_apply]

/-- The Pauli operator `X(a) Z(b)` sends the basis vector of `s` to `(-1) ^ (b ⬝ᵥ s)` times the
basis vector of `s + a`. -/
theorem pauliOp_mulVec_single [DecidableEq ι] (a b s : ι → ZMod 2) :
    pauliOp a b *ᵥ Pi.single s 1 = (-1 : ℂ) ^ (b ⬝ᵥ s).val • Pi.single (s + a) 1 := by
  ext u
  simp only [mulVec_single_one, col_apply, pauliOp_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The value of `X(a) Z(b) ψ` at `s` is `(-1) ^ (b ⬝ᵥ (s + a)) ψ (s + a)`. -/
theorem pauliOp_mulVec_apply [DecidableEq ι] (a b : ι → ZMod 2) (ψ : (ι → ZMod 2) → ℂ)
    (s : ι → ZMod 2) :
    (pauliOp a b *ᵥ ψ) s = (-1) ^ (b ⬝ᵥ (s + a)).val * ψ (s + a) := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single (s + a) fun t ht ↦ by
    have h : s ≠ t + a := fun h ↦ ht (ZModModule.add_eq_iff_eq_add.mpr h).symm
    simp [pauliOp_apply, h]]
  simp [pauliOp_apply, add_assoc, ZModModule.add_self]

/-- **Pauli operators are Schrödinger operators.** `X(a) Z(b)` is `(-1) ^ (a ⬝ᵥ b)` times the
matrix of the operator of `(0, (a, b))` in the polarized Schrödinger representation of the
Heisenberg group of the dot product on `ι → ZMod 2`, for the sign character `p ↦ (-1) ^ p` of
`ZMod 2`. -/
theorem pauliOp_eq_smul_toMatrix'_polarizedSchroedinger [DecidableEq ι] (a b : ι → ZMod 2) :
    pauliOp a b = (-1 : ℂ) ^ (a ⬝ᵥ b).val • LinearMap.toMatrix'
      ((dotProductBilin (ZMod 2) (ZMod 2)).polarizedSchroedinger
        (AddChar.zmodChar 2 (neg_one_sq (R := ℂ))) ℂ ⟨ofAdd 0, ofAdd (a, b)⟩) := by
  ext s t
  simp only [pauliOp_apply, LinearMap.toMatrix'_apply, LinearMap.polarizedSchroedinger_apply,
    toAdd_ofAdd, zero_add, dotProductBilin_apply_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Matrix.smul_apply]
  by_cases h : s = t + a
  · subst h
    simp only [add_assoc, ZModModule.add_self, add_zero, ite_true, AddChar.zmodChar_apply,
      add_dotProduct, neg_one_pow_val_add, dotProduct_comm a b]
    rw [dotProduct_comm t b, mul_left_comm, neg_one_pow_val_mul_self, mul_one]
  · have h' : s + a ≠ t := mt ZModModule.add_eq_iff_eq_add.mp h
    simp [h, h']

/-- **The product rule** for Pauli operators:
`X(a) Z(b) · X(a') Z(b') = (-1) ^ (b ⬝ᵥ a') X(a + a') Z(b + b')`. -/
@[simp]
theorem pauliOp_mul_pauliOp [DecidableEq ι] (a b a' b' : ι → ZMod 2) :
    pauliOp a b * pauliOp a' b' = (-1 : ℂ) ^ (b ⬝ᵥ a').val • pauliOp (a + a') (b + b') := by
  ext s u
  rw [Matrix.mul_apply, Fintype.sum_eq_single (u + a') fun t ht ↦ by simp [pauliOp_apply, ht]]
  simp only [pauliOp_apply, Matrix.smul_apply, smul_eq_mul, dotProduct_add, add_dotProduct,
    neg_one_pow_val_add, add_comm a a', ← add_assoc]
  split_ifs <;> ring

/-- A Pauli operator squares to `(-1) ^ (a ⬝ᵥ b)`. -/
theorem pauliOp_mul_self [DecidableEq ι] (a b : ι → ZMod 2) :
    pauliOp a b * pauliOp a b = (-1 : ℂ) ^ (a ⬝ᵥ b).val • 1 := by
  rw [pauliOp_mul_pauliOp, ZModModule.add_self, ZModModule.add_self, pauliOp_zero_zero,
    dotProduct_comm]

/-- The conjugate transpose of `X(a) Z(b)` is `(-1) ^ (a ⬝ᵥ b) X(a) Z(b)`. -/
@[simp]
theorem conjTranspose_pauliOp (a b : ι → ZMod 2) :
    (pauliOp a b)ᴴ = (-1 : ℂ) ^ (a ⬝ᵥ b).val • pauliOp a b := by
  ext s t
  by_cases h : s = t + a
  · subst h
    simp only [conjTranspose_apply, Matrix.smul_apply, pauliOp_apply, add_assoc,
      ZModModule.add_self, add_zero, ite_true, dotProduct_add, neg_one_pow_val_add,
      dotProduct_comm b a, smul_eq_mul, star_mul', star_pow, star_neg, star_one]
    ring
  · have h' : t ≠ s + a := fun h' ↦ h (ZModModule.add_eq_iff_eq_add.mp h'.symm)
    simp [pauliOp_apply, h, h']

/-- The product of the adjoint of `X(a) Z(b)` and `X(a') Z(b')`:
`(X(a) Z(b))ᴴ X(a') Z(b') = (-1) ^ ((a ⬝ᵥ b).val + (b ⬝ᵥ a').val) X(a + a') Z(b + b')`. -/
theorem conjTranspose_pauliOp_mul_pauliOp [DecidableEq ι] (a b a' b' : ι → ZMod 2) :
    (pauliOp a b)ᴴ * pauliOp a' b' =
      (-1 : ℂ) ^ ((a ⬝ᵥ b).val + (b ⬝ᵥ a').val) • pauliOp (a + a') (b + b') := by
  rw [conjTranspose_pauliOp, smul_mul_assoc, pauliOp_mul_pauliOp, smul_smul, ← pow_add]

/-- A Pauli operator is nonzero. -/
@[simp]
theorem pauliOp_ne_zero (a b : ι → ZMod 2) : pauliOp a b ≠ 0 := fun h ↦ by
  simpa [pauliOp_apply] using congrFun (congrFun h a) 0

/-- `X(a) Z(b)` is unitary: `(X(a) Z(b))ᴴ X(a) Z(b) = 1`. -/
theorem conjTranspose_pauliOp_mul_self [DecidableEq ι] (a b : ι → ZMod 2) :
    (pauliOp a b)ᴴ * pauliOp a b = 1 := by
  rw [conjTranspose_pauliOp, smul_mul_assoc, pauliOp_mul_self, smul_smul,
    neg_one_pow_val_mul_self, one_smul]

/-- `X(a) Z(b)` is unitary: `X(a) Z(b) (X(a) Z(b))ᴴ = 1`. -/
theorem pauliOp_mul_conjTranspose_self [DecidableEq ι] (a b : ι → ZMod 2) :
    pauliOp a b * (pauliOp a b)ᴴ = 1 := by
  rw [conjTranspose_pauliOp, mul_smul_comm, pauliOp_mul_self, smul_smul,
    neg_one_pow_val_mul_self, one_smul]

/-- Pauli operators are unitary. -/
theorem pauliOp_mem_unitaryGroup [DecidableEq ι] (a b : ι → ZMod 2) :
    pauliOp a b ∈ unitaryGroup (ι → ZMod 2) ℂ :=
  mem_unitaryGroup_iff'.mpr (conjTranspose_pauliOp_mul_self a b)

/-- `X(a) Z(b)` is Hermitian exactly when `a ⬝ᵥ b = 0`. -/
theorem isHermitian_pauliOp_iff (a b : ι → ZMod 2) :
    (pauliOp a b).IsHermitian ↔ a ⬝ᵥ b = 0 := by
  rw [IsHermitian, conjTranspose_pauliOp,
    (smul_left_injective ℂ (pauliOp_ne_zero a b)).eq_iff' (one_smul ℂ _),
    neg_one_pow_val_eq_one_iff]

/-- The rescaled Pauli operator `i ^ (a ⬝ᵥ b) X(a) Z(b)` is Hermitian. -/
theorem isHermitian_I_pow_smul_pauliOp (a b : ι → ZMod 2) :
    (Complex.I ^ (a ⬝ᵥ b).val • pauliOp a b).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_pauliOp, smul_smul,
    star_I_pow_val_mul_neg_one_pow_val]

/-- The rescaled Pauli operator `i ^ (a ⬝ᵥ b) X(a) Z(b)` squares to `1`. -/
theorem I_pow_smul_pauliOp_mul_self [DecidableEq ι] (a b : ι → ZMod 2) :
    (Complex.I ^ (a ⬝ᵥ b).val • pauliOp a b) * (Complex.I ^ (a ⬝ᵥ b).val • pauliOp a b) = 1 := by
  rw [smul_mul_smul_comm, pauliOp_mul_self, smul_smul, I_pow_val_mul_self_mul_neg_one_pow_val,
    one_smul]

/-- The Hermitian Pauli involution `i ^ (a ⬝ᵥ b) X(a) Z(b)` as an invertible operator. -/
noncomputable def pauliHermUnit [DecidableEq ι] (a b : ι → ZMod 2) :
    (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ :=
  Units.mkOfMulEqOne (Complex.I ^ (a ⬝ᵥ b).val • pauliOp a b)
    (Complex.I ^ (a ⬝ᵥ b).val • pauliOp a b) (I_pow_smul_pauliOp_mul_self a b)

/-- The underlying matrix of `TauCeti.pauliHermUnit a b` is `i ^ (a ⬝ᵥ b) X(a) Z(b)`. -/
@[simp]
theorem coe_pauliHermUnit [DecidableEq ι] (a b : ι → ZMod 2) :
    (pauliHermUnit a b : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      Complex.I ^ (a ⬝ᵥ b).val • pauliOp a b :=
  (rfl)

/-- Every `TauCeti.pauliHermUnit` squares to `1`. -/
@[simp]
theorem pauliHermUnit_mul_self [DecidableEq ι] (a b : ι → ZMod 2) :
    pauliHermUnit a b * pauliHermUnit a b = 1 :=
  Units.ext (by
    rw [Units.val_mul, coe_pauliHermUnit, I_pow_smul_pauliOp_mul_self, Units.val_one])

/-- The inverse of `TauCeti.pauliHermUnit` is itself. -/
@[simp]
theorem pauliHermUnit_inv [DecidableEq ι] (a b : ι → ZMod 2) :
    (pauliHermUnit a b)⁻¹ = pauliHermUnit a b :=
  inv_eq_of_mul_eq_one_right (pauliHermUnit_mul_self a b)

/-- `TauCeti.pauliHermUnit 0 0` is the identity unit. -/
@[simp]
theorem pauliHermUnit_zero_zero [DecidableEq ι] :
    pauliHermUnit (0 : ι → ZMod 2) 0 = 1 :=
  Units.ext (by simp [coe_pauliHermUnit])

/-- The product of two invertible operators that are scalar multiples of Pauli operators
`X(a) Z(b)` and `X(a') Z(b')` is the corresponding phase multiple of `X(a + a') Z(b + b')`. -/
theorem coe_mul_of_eq_smul_pauliOp [DecidableEq ι]
    {g h : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} {c d : ℂ} {a b a' b' : ι → ZMod 2}
    (hg : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • pauliOp a b)
    (hh : (h : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = d • pauliOp a' b') :
    ((g * h : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
        Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      (c * d * (-1 : ℂ) ^ (b ⬝ᵥ a').val) • pauliOp (a + a') (b + b') := by
  rw [Units.val_mul, hg, hh, smul_mul_smul_comm, pauliOp_mul_pauliOp, smul_smul]

/-- The inverse of an invertible operator that is a scalar multiple `c • X(a) Z(b)` is
`(c⁻¹ * (-1) ^ (a ⬝ᵥ b)) • X(a) Z(b)`. -/
theorem coe_inv_of_eq_smul_pauliOp [DecidableEq ι]
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} {c : ℂ} {a b : ι → ZMod 2}
    (hg : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • pauliOp a b) :
    ((g⁻¹ : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
        Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      (c⁻¹ * (-1 : ℂ) ^ (a ⬝ᵥ b).val) • pauliOp a b := by
  have hc : c ≠ 0 := left_ne_zero_of_smul (hg ▸ g.ne_zero)
  rw [← smul_smul, ← conjTranspose_pauliOp]
  exact Units.inv_eq_of_mul_eq_one_right (by
    rw [hg, smul_mul_smul_comm, pauliOp_mul_conjTranspose_self, mul_inv_cancel₀ hc, one_smul])

/-! ### The symplectic form and commutation -/

/-- The **binary symplectic form** on `(ι → ZMod 2) × (ι → ZMod 2)`:
`ω((a, b), (a', b')) = a ⬝ᵥ b' + b ⬝ᵥ a'`, the skew part of the polarized form
`((a, b), (a', b')) ↦ a ⬝ᵥ b'` of the dot product (signs do not matter in characteristic `2`).
It decides whether the Pauli operators `X(a) Z(b)` and `X(a') Z(b')` commute
(`TauCeti.commute_pauliOp_iff`). -/
noncomputable def symplecticForm : LinearMap.BilinForm (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)) :=
  (dotProductBilin (ZMod 2) (ZMod 2)).polarizedForm -
    (dotProductBilin (ZMod 2) (ZMod 2)).polarizedForm.flip

/-- The value of the binary symplectic form. -/
@[simp]
theorem symplecticForm_apply (u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    symplecticForm u v = u.1 ⬝ᵥ v.2 + u.2 ⬝ᵥ v.1 := by
  simp [symplecticForm, sub_eq_add_neg, ZModModule.neg_eq_self, dotProduct_comm v.1]

/-- The binary symplectic form is alternating. -/
theorem isAlt_symplecticForm :
    (symplecticForm : LinearMap.BilinForm (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))).IsAlt :=
  LinearMap.isAlt_polarizedForm_sub_flip _

/-- The binary symplectic form vanishes on the diagonal. -/
theorem symplecticForm_self (u : (ι → ZMod 2) × (ι → ZMod 2)) : symplecticForm u u = 0 :=
  isAlt_symplecticForm.self_eq_zero u

/-- The binary symplectic form is symmetric. -/
theorem isSymm_symplecticForm :
    (symplecticForm : LinearMap.BilinForm (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr fun u v ↦ by
    rw [symplecticForm_apply, symplecticForm_apply, dotProduct_comm u.1, dotProduct_comm u.2,
      add_comm]

/-- The binary symplectic form is nondegenerate. -/
theorem nondegenerate_symplecticForm :
    (symplecticForm :
      LinearMap.BilinForm (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))).Nondegenerate :=
  isSymm_symplecticForm.isRefl.nondegenerate_iff_separatingLeft.mpr
    (LinearMap.separatingLeft_polarizedForm_sub_flip
      (dotProductBilin_isPerfPair (ZMod 2) ι).nondegenerate)

/-- **The commutation rule** for Pauli operators:
`X(a) Z(b) · X(a') Z(b') = (-1) ^ ω((a, b), (a', b')) X(a') Z(b') · X(a) Z(b)`. -/
theorem pauliOp_mul_pauliOp_comm [DecidableEq ι] (a b a' b' : ι → ZMod 2) :
    pauliOp a b * pauliOp a' b' =
      (-1 : ℂ) ^ (symplecticForm (a, b) (a', b')).val • (pauliOp a' b' * pauliOp a b) := by
  rw [pauliOp_mul_pauliOp, pauliOp_mul_pauliOp, smul_smul, symplecticForm_apply,
    neg_one_pow_val_add, add_comm a', add_comm b', dotProduct_comm a b', mul_right_comm,
    neg_one_pow_val_mul_self, one_mul]

/-- The product of two Pauli operators is nonzero. -/
private theorem pauliOp_mul_pauliOp_ne_zero [DecidableEq ι] (a b a' b' : ι → ZMod 2) :
    pauliOp a b * pauliOp a' b' ≠ 0 := by
  rw [pauliOp_mul_pauliOp]
  exact smul_ne_zero (pow_ne_zero _ (by norm_num)) (pauliOp_ne_zero _ _)

/-- Two Pauli operators `X(a) Z(b)` and `X(a') Z(b')` commute if and only if the symplectic form
vanishes on their labels. -/
theorem commute_pauliOp_iff [DecidableEq ι] (a b a' b' : ι → ZMod 2) :
    Commute (pauliOp a b) (pauliOp a' b') ↔ symplecticForm (a, b) (a', b') = 0 := by
  rw [Commute, SemiconjBy, pauliOp_mul_pauliOp_comm,
    (smul_left_injective ℂ (pauliOp_mul_pauliOp_ne_zero a' b' a b)).eq_iff' (one_smul ℂ _),
    neg_one_pow_val_eq_one_iff]

/-- Two Hermitian Pauli units `TauCeti.pauliHermUnit a b` and `TauCeti.pauliHermUnit a' b'`
commute if and only if the symplectic form vanishes on their labels. -/
theorem commute_pauliHermUnit_iff [DecidableEq ι] (a b a' b' : ι → ZMod 2) :
    Commute (pauliHermUnit a b) (pauliHermUnit a' b') ↔
      symplecticForm (a, b) (a', b') = 0 := by
  have h1 : Complex.I ^ (a ⬝ᵥ b).val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have h2 : Complex.I ^ (a' ⬝ᵥ b').val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [← Commute.units_val_iff, coe_pauliHermUnit, coe_pauliHermUnit, Commute.smul_left_iff₀ h1,
    Commute.smul_right_iff₀ h2, commute_pauliOp_iff]

/-- Two Pauli operators `X(a) Z(b)` and `X(a') Z(b')` anticommute if and only if the symplectic
form is `1` on their labels. Together with `TauCeti.commute_pauliOp_iff`, any two Pauli operators
either commute or anticommute. -/
theorem pauliOp_mul_pauliOp_eq_neg_iff [DecidableEq ι] (a b a' b' : ι → ZMod 2) :
    pauliOp a b * pauliOp a' b' = -(pauliOp a' b' * pauliOp a b) ↔
      symplecticForm (a, b) (a', b') = 1 := by
  rw [pauliOp_mul_pauliOp_comm, ← neg_one_smul ℂ (pauliOp a' b' * pauliOp a b),
    (smul_left_injective ℂ (pauliOp_mul_pauliOp_ne_zero a' b' a b)).eq_iff]
  generalize symplecticForm (a, b) (a', b') = x
  rcases x.eq_zero_or_eq_one with rfl | rfl <;> norm_num [ZMod.val_one]

/-! ### Trace orthogonality and the Pauli basis -/

/-- The trace of `X(a) Z(b)` is `2 ^ |ι|` when `a = 0` and `b = 0`, and `0` otherwise. This is
the character of the finite Schrödinger representation
(`LinearMap.character_polarizedSchroedinger_eq_ite`), transported along
`TauCeti.pauliOp_eq_smul_toMatrix'_polarizedSchroedinger`. -/
@[simp]
theorem trace_pauliOp [DecidableEq ι] (a b : ι → ZMod 2) :
    trace (pauliOp a b) = if a = 0 ∧ b = 0 then 2 ^ Fintype.card ι else 0 := by
  have hB : (dotProductBilin (ZMod 2) (ZMod 2) :
      (ι → ZMod 2) →ₗ[ZMod 2] _ →ₗ[ZMod 2] _).SeparatingRight := fun y h ↦
    dotProduct_eq_zero_iff.mp fun x ↦ by rw [dotProduct_comm]; exact h x
  have hψ : AddChar.zmodChar 2 (neg_one_sq (R := ℂ)) ≠ 1 := fun h ↦ by
    have := congrArg (· (1 : ZMod 2)) h
    norm_num [AddChar.zmodChar_apply, ZMod.val_one] at this
  have h := LinearMap.character_polarizedSchroedinger_eq_ite _ _ hB hψ ⟨ofAdd 0, ofAdd (a, b)⟩
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _),
    LinearMap.toMatrix_eq_toMatrix'] at h
  rw [pauliOp_eq_smul_toMatrix'_polarizedSchroedinger, trace_smul, h]
  simp only [ofAdd_eq_one, Prod.mk_eq_zero, toAdd_ofAdd, AddChar.map_zero_eq_one, mul_one,
    Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  split_ifs with hab
  · rw [hab.1, zero_dotProduct, ZMod.val_zero, pow_zero, one_smul]
  · rw [smul_zero]

/-- **Trace orthogonality** of the Pauli operators: `tr ((X(a) Z(b))ᴴ X(a') Z(b'))` is `2 ^ |ι|`
when `(a, b) = (a', b')` and `0` otherwise. -/
theorem trace_conjTranspose_pauliOp_mul_pauliOp [DecidableEq ι] (a b a' b' : ι → ZMod 2) :
    trace ((pauliOp a b)ᴴ * pauliOp a' b') =
      if a = a' ∧ b = b' then 2 ^ Fintype.card ι else 0 := by
  rw [conjTranspose_pauliOp, smul_mul_assoc, pauliOp_mul_pauliOp, smul_smul, trace_smul,
    trace_pauliOp]
  simp only [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [dotProduct_comm b a, neg_one_pow_val_mul_self, one_smul]
  · rw [smul_zero]

/-- Trace orthogonality extracts coefficients: for a linear combination
`M = ∑ g (a', b') X(a') Z(b')` of Pauli operators, `tr ((X(a) Z(b))ᴴ M)` is `2 ^ |ι|` times the
coefficient `g (a, b)`. -/
theorem trace_conjTranspose_pauliOp_mul_sum [DecidableEq ι]
    (g : (ι → ZMod 2) × (ι → ZMod 2) → ℂ) (w : (ι → ZMod 2) × (ι → ZMod 2)) :
    trace ((pauliOp w.1 w.2)ᴴ * ∑ v, g v • pauliOp v.1 v.2) = g w * 2 ^ Fintype.card ι := by
  simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul,
    trace_conjTranspose_pauliOp_mul_pauliOp, ← Prod.ext_iff, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The `4 ^ |ι|` Pauli operators are linearly independent. -/
theorem linearIndependent_pauliOp :
    LinearIndependent ℂ fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp v.1 v.2 := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg w
  have h := trace_conjTranspose_pauliOp_mul_sum g w
  rw [hg, Matrix.mul_zero, trace_zero] at h
  simpa using h.symm

/-- Distinct labels give distinct Pauli operators. -/
theorem pauliOp_injective :
    Function.Injective fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp v.1 v.2 :=
  linearIndependent_pauliOp.injective

/-- For `c ≠ 0`, the rescaled Pauli operators `c X(a) Z(b)` and `c' X(a') Z(b')` are equal exactly
when `c = c'`, `a = a'` and `b = b'`. -/
theorem smul_pauliOp_eq_smul_pauliOp_iff {c c' : ℂ} (hc : c ≠ 0) {a b a' b' : ι → ZMod 2} :
    c • pauliOp a b = c' • pauliOp a' b' ↔ c = c' ∧ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, fun ⟨hc', ha, hb⟩ ↦ by rw [hc', ha, hb]⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp
    (linearIndependent_pauliOp.eq_of_smul_apply_eq_smul_apply c c' (a, b) (a', b') hc h)
  exact ⟨smul_left_injective ℂ (pauliOp_ne_zero a b) h, rfl, rfl⟩

/-- The Pauli operators span the space of all operators. -/
theorem span_pauliOp_eq_top :
    Submodule.span ℂ (Set.range fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp v.1 v.2) = ⊤ := by
  classical
  exact linearIndependent_pauliOp.span_eq_top_of_card_eq_finrank (by simp [finrank_matrix])

/-- The **Pauli basis**: the Pauli operators `X(a) Z(b)`, indexed by the pairs `(a, b)`, as a basis
of the operators on the qubits indexed by `ι`. -/
noncomputable def pauliBasis :
    Basis ((ι → ZMod 2) × (ι → ZMod 2)) ℂ (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :=
  .mk linearIndependent_pauliOp span_pauliOp_eq_top.ge

/-- The basis vector of `pauliBasis` at `(a, b)` is `X(a) Z(b)`. -/
@[simp]
theorem pauliBasis_apply (v : (ι → ZMod 2) × (ι → ZMod 2)) :
    pauliBasis v = pauliOp v.1 v.2 :=
  Basis.mk_apply _ _ _

/-- The coordinate of an operator `M` along `X(a) Z(b)` in the Pauli basis is the normalized trace
`tr ((X(a) Z(b))ᴴ M) / 2 ^ |ι|`. -/
theorem pauliBasis_repr_apply [DecidableEq ι] (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (v : (ι → ZMod 2) × (ι → ZMod 2)) :
    pauliBasis.repr M v = trace ((pauliOp v.1 v.2)ᴴ * M) / 2 ^ Fintype.card ι := by
  conv_rhs => rw [← pauliBasis.sum_repr M]
  simp only [pauliBasis_apply, trace_conjTranspose_pauliOp_mul_sum]
  exact (mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)).symm

end TauCeti
