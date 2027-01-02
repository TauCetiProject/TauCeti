/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.StarSqrt
public import TauCeti.QuantumGroups.UqSl2.ClassicalSpecialization.Basic
public import TauCeti.QuantumGroups.UqSl2.LadderModule.NormalizedBasis
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.HopfAlgebra.Antipode
import Mathlib.Tactic.FieldSimp

/-!
# The fundamental matrix representation of `U_q(sl₂)`

For a parameter `q` with `q - q⁻¹ ≠ 0` and a unit `β`, this file defines the algebra map
`TauCeti.UqSl2.fundamentalRep q hq β : UqSl2 q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` with

`E ↦ [[0, β], [0, 0]]`, `F ↦ [[0, 0], [β⁻¹, 0]]`, `K ↦ diag(q, q⁻¹)`, `K⁻¹ ↦ diag(q⁻¹, q)`.

It is the action of `U_q(sl₂)` on the two-dimensional positive ladder module `L_1^+` in the basis
`v₀, β v₁`; the scalar `β` records the normalization of that basis. For `β = 1` this is the ladder
basis (`TauCeti.UqSl2.fundamentalRep_one_eq_toMatrixAlgEquiv_basis`), and for real `q > 0` and
`β = q^(-1/2)` it is the orthonormal basis of the invariant inner product
(`TauCeti.UqSl2.fundamentalRep_eq_toMatrixAlgEquiv_normalizedBasis`). The matrices of this
representation are the values of the Hopf pairing of `U_q(sl₂)` with the quantum coordinate algebra
`O_q(SL₂)` on its fundamental matrix, see `TauCeti.QuantumGroups.OqSL2.Pairing`.

At `β = 1`, coordinates in `LadderModule.basis q 1 1` give a `UqSl2 q`-linear equivalence from
`LadderModule q 1 1` to `Fin 2 → ℂ`, with the action through `fundamentalRep q hq 1`.

The antipode acts on the fundamental representation by the quantum adjugate,
`ρ(S x) = [[ρ(x)₁₁, -q⁻¹ ρ(x)₀₁], [-q ρ(x)₁₀, ρ(x)₀₀]]`
(`TauCeti.UqSl2.fundamentalRep_antipode`), matching the antipode of `O_q(SL₂)` on its
generators.

## Main definitions

* `TauCeti.UqSl2.fundamentalRep`: the fundamental representation as an algebra map to `2 × 2`
  matrices.
* `TauCeti.UqSl2.fundamentalColumnModule`: the named fundamental coordinate action.
* `TauCeti.UqSl2.fundamentalLadderEquiv`: the `UqSl2 q`-linear equivalence from the positive
  ladder module at `β = 1` to its two coordinates.

## Main results

* `TauCeti.UqSl2.fundamentalRep_e` and its companions: the values on the generators.
* `TauCeti.UqSl2.fundamentalRep_one_eq_toMatrixAlgEquiv_basis`,
  `TauCeti.UqSl2.fundamentalRep_eq_toMatrixAlgEquiv_normalizedBasis`: comparison with the action
  on `L_1^+` in the ladder basis and in the orthonormal basis.
* `Complex.star_mk0_inv_sqrt`: the orthonormal basis parameter satisfies the star
  normalization.
* `TauCeti.UqSl2.fundamentalRep_star`: preservation of the compact star structure in a
  unitary normalization.
* `TauCeti.UqSl2.fundamentalRep_antipode`: the antipode acts by the quantum adjugate.
* `TauCeti.UqSl2.fundamentalRep_surjective`: the image is the full `2 × 2` matrix algebra.
* `TauCeti.UqSl2.LadderModule.basis_one_equivFun_smul`: ladder coordinates intertwine the action
  with `fundamentalRep q hq 1`.

## References

* A. Klimyk and K. Schmüdgen, *Quantum Groups and Their Representations*, Springer, 1997,
  Chapter 3, for the finite-dimensional representations of `U_q(sl₂)`.
-/

public section

open Matrix

namespace TauCeti.UqSl2

/-- The generator tuple of the fundamental representation. -/
private noncomputable def fundamentalTuple (q : ℂ) (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) :
    GeneratorTuple q (Matrix (Fin 2) (Fin 2) ℂ) where
  e := !![0, (β : ℂ); 0, 0]
  f := !![0, 0; ((β⁻¹ : ℂˣ) : ℂ), 0]
  k := !![q, 0; 0, q⁻¹]
  kInv := !![q⁻¹, 0; 0, q]
  k_mul_kInv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ne_zero_of_sub_inv_ne_zero hq]
  kInv_mul_k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ne_zero_of_sub_inv_ne_zero hq]
  k_mul_e := by
    have := ne_zero_of_sub_inv_ne_zero hq
    rw [mul_fin_two, mul_fin_two, smul_of]
    simp
    field_simp
  k_mul_f := by
    have := ne_zero_of_sub_inv_ne_zero hq
    rw [mul_fin_two, mul_fin_two]
    simp
    field_simp
  e_mul_f_sub_f_mul_e := by
    have h : (q - q⁻¹)⁻¹ * (q⁻¹ - q) = -1 := by rw [← neg_sub q q⁻¹, mul_neg, inv_mul_cancel₀ hq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq, h]

/-- **The fundamental representation of `U_q(sl₂)`**, for `q - q⁻¹ ≠ 0` and a unit `β`: the
algebra map to `2 × 2` matrices with `E ↦ [[0, β], [0, 0]]`, `F ↦ [[0, 0], [β⁻¹, 0]]` and
`K ↦ diag(q, q⁻¹)`. It is the action on `L_1^+` in the basis `v₀, β v₁`. -/
noncomputable def fundamentalRep (q : ℂ) (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) :
    UqSl2 q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  lift (fundamentalTuple q hq β)

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ)

/-- The fundamental representation sends `E` to `[[0, β], [0, 0]]`. -/
@[simp]
theorem fundamentalRep_e : fundamentalRep q hq β (e q) = !![0, (β : ℂ); 0, 0] := by
  simp [fundamentalRep, fundamentalTuple]

/-- The fundamental representation sends `F` to `[[0, 0], [β⁻¹, 0]]`. -/
@[simp]
theorem fundamentalRep_f : fundamentalRep q hq β (f q) = !![0, 0; ((β⁻¹ : ℂˣ) : ℂ), 0] := by
  simp [fundamentalRep, fundamentalTuple]

/-- The fundamental representation sends `K` to `diag(q, q⁻¹)`. -/
@[simp]
theorem fundamentalRep_k : fundamentalRep q hq β (k q) = !![q, 0; 0, q⁻¹] := by
  simp [fundamentalRep, fundamentalTuple]

/-- The fundamental representation sends `K⁻¹` to `diag(q⁻¹, q)`. -/
@[simp]
theorem fundamentalRep_kInv : fundamentalRep q hq β (kInv q) = !![q⁻¹, 0; 0, q] := by
  simp [fundamentalRep, fundamentalTuple]

/-- The fundamental representation is diagonal on products of powers of `K` and `K⁻¹`. -/
theorem fundamentalRep_k_pow_mul_kInv_pow (a b : ℕ) :
    fundamentalRep q hq β (k q ^ a * kInv q ^ b) =
      Matrix.diagonal ![q ^ a * q⁻¹ ^ b, q⁻¹ ^ a * q ^ b] := by
  rw [map_mul, map_pow, map_pow, fundamentalRep_k, fundamentalRep_kInv,
    ← Matrix.diagonal_vec2, ← Matrix.diagonal_vec2, Matrix.diagonal_pow,
    Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The powers of an element with zero square: `x ^ n` is `1`, `x` or `0` according as `n` is
`0`, `1` or at least `2`. -/
private theorem pow_eq_ite_of_sq_eq_zero {M : Type*} [MonoidWithZero M] {x : M} (hx : x ^ 2 = 0)
    (n : ℕ) : x ^ n = if n = 0 then 1 else if n = 1 then x else 0 := by
  rcases n with _ | _ | n
  · simp
  · simp
  · simp [pow_eq_zero_of_le (by omega : 2 ≤ n + 2) hx]

/-- Powers of `E` in the fundamental representation. -/
theorem fundamentalRep_e_pow (r : ℕ) :
    fundamentalRep q hq β (e q ^ r) =
      if r = 0 then 1 else if r = 1 then !![0, (β : ℂ); 0, 0] else 0 := by
  rw [map_pow, fundamentalRep_e]
  refine pow_eq_ite_of_sq_eq_zero ?_ r
  rw [sq, Matrix.mul_fin_two]
  simp only [mul_zero, zero_mul, add_zero]
  exact (Matrix.eta_fin_two 0).symm

/-- Powers of `F` in the fundamental representation. -/
theorem fundamentalRep_f_pow (s : ℕ) :
    fundamentalRep q hq β (f q ^ s) =
      if s = 0 then 1 else if s = 1 then !![0, 0; ((β⁻¹ : ℂˣ) : ℂ), 0] else 0 := by
  rw [map_pow, fundamentalRep_f]
  refine pow_eq_ite_of_sq_eq_zero ?_ s
  rw [sq, Matrix.mul_fin_two]
  simp only [mul_zero, zero_mul, add_zero]
  exact (Matrix.eta_fin_two 0).symm

section BasisVectors

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ)

/-- The fundamental representation satisfies `E e₀ = 0`. -/
theorem fundamentalRep_e_mulVec_single_zero :
    (fundamentalRep q hq β (e q)).mulVec (Pi.single 0 1 : Fin 2 → ℂ) = 0 := by
  rw [fundamentalRep_e]; ext i; fin_cases i <;> simp [Matrix.mulVec]

/-- The fundamental representation satisfies `E e₁ = β e₀`. -/
theorem fundamentalRep_e_mulVec_single_one :
    (fundamentalRep q hq β (e q)).mulVec (Pi.single 1 1 : Fin 2 → ℂ) =
      (β : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ) := by
  rw [fundamentalRep_e]; ext i; fin_cases i <;> simp [Matrix.mulVec]

/-- The fundamental representation satisfies `F e₀ = β⁻¹ e₁`. -/
theorem fundamentalRep_f_mulVec_single_zero :
    (fundamentalRep q hq β (f q)).mulVec (Pi.single 0 1 : Fin 2 → ℂ) =
      ((β⁻¹ : ℂˣ) : ℂ) • (Pi.single 1 1 : Fin 2 → ℂ) := by
  rw [fundamentalRep_f]; ext i; fin_cases i <;> simp [Matrix.mulVec]

/-- The fundamental representation satisfies `F e₁ = 0`. -/
theorem fundamentalRep_f_mulVec_single_one :
    (fundamentalRep q hq β (f q)).mulVec (Pi.single 1 1 : Fin 2 → ℂ) = 0 := by
  rw [fundamentalRep_f]; ext i; fin_cases i <;> simp [Matrix.mulVec]

/-- The fundamental representation satisfies `K e₀ = q e₀`. -/
theorem fundamentalRep_k_mulVec_single_zero :
    (fundamentalRep q hq β (k q)).mulVec (Pi.single 0 1 : Fin 2 → ℂ) =
      q • (Pi.single 0 1 : Fin 2 → ℂ) := by
  rw [fundamentalRep_k]; ext i; fin_cases i <;> simp [Matrix.mulVec]

/-- The fundamental representation satisfies `K e₁ = q⁻¹ e₁`. -/
theorem fundamentalRep_k_mulVec_single_one :
    (fundamentalRep q hq β (k q)).mulVec (Pi.single 1 1 : Fin 2 → ℂ) =
      q⁻¹ • (Pi.single 1 1 : Fin 2 → ℂ) := by
  rw [fundamentalRep_k]; ext i; fin_cases i <;> simp [Matrix.mulVec]

/-- The fundamental representation satisfies `K⁻¹ e₀ = q⁻¹ e₀`. -/
theorem fundamentalRep_kInv_mulVec_single_zero :
    (fundamentalRep q hq β (kInv q)).mulVec (Pi.single 0 1 : Fin 2 → ℂ) =
      q⁻¹ • (Pi.single 0 1 : Fin 2 → ℂ) := by
  rw [fundamentalRep_kInv]; ext i; fin_cases i <;> simp [Matrix.mulVec]

/-- The fundamental representation satisfies `K⁻¹ e₁ = q e₁`. -/
theorem fundamentalRep_kInv_mulVec_single_one :
    (fundamentalRep q hq β (kInv q)).mulVec (Pi.single 1 1 : Fin 2 → ℂ) =
      q • (Pi.single 1 1 : Fin 2 → ℂ) := by
  rw [fundamentalRep_kInv]; ext i; fin_cases i <;> simp [Matrix.mulVec]

end BasisVectors

/-- For `β = 1` the fundamental representation is the action on the positive ladder module
`L_1^+` in its ladder basis `v₀, v₁`. -/
theorem fundamentalRep_one_eq_toMatrixAlgEquiv_basis [Fact (q ≠ 0)] :
    fundamentalRep q hq 1 =
      (LinearMap.toMatrixAlgEquiv (LadderModule.basis q 1 1)).toAlgHom.comp
        (LadderModule.rep q 1 1) := by
  refine UqSl2.hom_ext ?_ ?_ ?_ <;>
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearMap.toMatrixAlgEquiv,
      AlgEquiv.ofLinearEquiv_apply, LadderModule.toMatrix_rep_e (m := 1) hq,
      LadderModule.toMatrix_rep_f (m := 1) hq, LadderModule.toMatrix_rep_k (m := 1)] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ladderMatrixE_apply, ladderMatrixF_apply, ladderMatrixK_apply]

/-- For real `q > 0` and `β = q^(-1/2)` the fundamental representation is the action on the
positive ladder module `L_1^+` in the orthonormal basis of its invariant inner product. -/
theorem fundamentalRep_eq_toMatrixAlgEquiv_normalizedBasis {q : ℝ} (hq : 0 < q)
    (hd : q - q⁻¹ ≠ 0) [Fact ((q : ℂ) ≠ 0)] :
    fundamentalRep (q : ℂ) (by exact_mod_cast hd)
        (Units.mk0 (Real.sqrt q : ℂ)⁻¹
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))) =
      (LinearMap.toMatrixAlgEquiv (LadderModule.normalizedBasis hq hd 1)).toAlgHom.comp
        (LadderModule.rep (q : ℂ) 1 1) := by
  refine UqSl2.hom_ext ?_ ?_ ?_ <;>
    simp [LinearMap.toMatrixAlgEquiv, LadderModule.toMatrix_rep_e_normalizedBasis_one,
      LadderModule.toMatrix_rep_f_normalizedBasis_one,
      LadderModule.toMatrix_rep_k_normalizedBasis_one]

/-- The fundamental representation preserves the compact star structure when the basis
normalization satisfies `conj β = q⁻¹ β⁻¹`, equivalently `|β|² = q⁻¹`. -/
@[simp]
theorem fundamentalRep_star [Fact (IsSelfAdjoint q)]
    (hβ : star (β : ℂ) = q⁻¹ * (β : ℂ)⁻¹) (x : UqSl2 q) :
    fundamentalRep q hq β (star x) = star (fundamentalRep q hq β x) := by
  have hqr : star q = q := (Fact.out : IsSelfAdjoint q).star_eq
  induction x using UqSl2.induction with
  | algebraMap r => simp [← algebraMap_star_comm]
  | generator g =>
    cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hqr, hβ]
  | mul x y hx hy => simp only [star_mul, map_mul, hx, hy]
  | add x y hx hy => simp only [star_add, map_add, hx, hy]

/-- The antipode acts on the fundamental representation by the quantum adjugate:
`ρ(S x) = [[ρ(x)₁₁, -q⁻¹ ρ(x)₀₁], [-q ρ(x)₁₀, ρ(x)₀₀]]`. -/
theorem fundamentalRep_antipode [Fact (q ≠ 0)] (x : UqSl2 q) :
    fundamentalRep q hq β (HopfAlgebra.antipode ℂ x) =
      !![fundamentalRep q hq β x 1 1, -q⁻¹ * fundamentalRep q hq β x 0 1;
        -q * fundamentalRep q hq β x 1 0, fundamentalRep q hq β x 0 0] := by
  have hq0 : q ≠ 0 := Fact.out
  induction x using UqSl2.induction with
  | algebraMap c =>
    rw [TauCeti.HopfAlgebra.antipode_algebraMap, AlgHom.commutes]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]
  | generator g => cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [mul_comm]
  | mul x y hx hy =>
    rw [_root_.HopfAlgebra.antipode_mul_antidistrib, map_mul, hx, hy, map_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      ring
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The fundamental representation has the full 2 × 2 matrix algebra as its image. -/
theorem fundamentalRep_surjective (q : ℂ) (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) :
    Function.Surjective (fundamentalRep q hq β) := by
  intro A
  refine ⟨A 0 0 • (e q * f q) + (A 0 1 * ((β⁻¹ : ℂˣ) : ℂ)) • e q +
    (A 1 0 * (β : ℂ)) • f q + A 1 1 • (f q * e q), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [map_add, map_smul, map_mul]


noncomputable section

/-- Coordinates in the ladder basis `LadderModule.basis q 1 1` intertwine the fundamental matrix
action at β=1. -/
theorem LadderModule.basis_one_equivFun_smul (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ (x : UqSl2 q) (v : LadderModule q 1 1),
    (LadderModule.basis q 1 1).equivFun (x • v) =
      fundamentalRep q hq 1 x *ᵥ (LadderModule.basis q 1 1).equivFun v := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro x v
  have hm : LinearMap.toMatrixAlgEquiv (LadderModule.basis q 1 1)
      (LadderModule.rep q 1 1 x) = LinearMap.toMatrix (LadderModule.basis q 1 1)
        (LadderModule.basis q 1 1) (LadderModule.rep q 1 1 x) := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  rw [LadderModule.smul_def, fundamentalRep_one_eq_toMatrixAlgEquiv_basis]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [hm]
  simpa only [Module.Basis.equivFun_apply] using
    (LinearMap.toMatrix_mulVec_repr (LadderModule.basis q 1 1)
      (LadderModule.basis q 1 1) (LadderModule.rep q 1 1 x) v).symm

/-- The action on two coordinates pulled back through the fundamental representation at β = 1.
Use this structure as a local instance when working with `fundamentalLadderEquiv`. -/
abbrev fundamentalColumnModule (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    Module (UqSl2 q) (Fin 2 → ℂ) :=
  Module.compHom (Fin 2 → ℂ) (fundamentalRep q hq 1).toRingHom

/-- The named fundamental coordinate action is multiplication by its representation matrix. -/
@[simp] theorem fundamentalColumnModule_smul (q : ℂ) (hq : q - q⁻¹ ≠ 0)
    (x : UqSl2 q) (w : Fin 2 → ℂ) :
    letI := fundamentalColumnModule q hq
    x • w = fundamentalRep q hq 1 x *ᵥ w := rfl

/-- The `UqSl2 q`-linear equivalence from `LadderModule q 1 1` to `Fin 2 → ℂ`, with the action
through `fundamentalRep q hq 1`, given by coordinates in `LadderModule.basis q 1 1`. -/
def fundamentalLadderEquiv (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    letI := fundamentalColumnModule q hq
    LadderModule q 1 1 ≃ₗ[UqSl2 q] (Fin 2 → ℂ) := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  letI := fundamentalColumnModule q hq
  exact { (LadderModule.basis q 1 1).equivFun.toAddEquiv with
    map_smul' := by
      intro x v
      rw [fundamentalColumnModule_smul]
      exact LadderModule.basis_one_equivFun_smul q hq x v }

/-- The action equivalence uses coordinates in the ladder basis `LadderModule.basis q 1 1`. -/
@[simp] theorem fundamentalLadderEquiv_apply (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ (v : LadderModule q 1 1),
    letI := fundamentalColumnModule q hq
    fundamentalLadderEquiv q hq v = (LadderModule.basis q 1 1).equivFun v := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro v
  rfl

/-- The inverse action equivalence reconstructs a vector from its coordinates in the ladder basis
`LadderModule.basis q 1 1`. -/
@[simp] theorem fundamentalLadderEquiv_symm_apply (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ (w : Fin 2 → ℂ),
    letI := fundamentalColumnModule q hq
    (fundamentalLadderEquiv q hq).symm w = (LadderModule.basis q 1 1).equivFun.symm w := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro w
  rfl

end

end TauCeti.UqSl2
