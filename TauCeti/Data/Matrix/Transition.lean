/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Transition matrices and scaled lifts under ring homomorphisms

For a ring homomorphism `ι : A →+* B` and a subsemiring `S : Subsemiring A`, we establish
matrix-lifting and transition-matrix identities for semilinear equations `R * M.map σ = M`:
transition-matrix invariance (`RingHom.map_matrix_inv_mul_eq_self_of_mul_map_eq`), invertible
lifting of `M⁻¹ * N` (`Matrix.exists_transition_matrix_of_mul_map_eq`), commuting-twist
invariance (`Matrix.mul_map_map_eq_of_commute`), scaled inverse products
(`Matrix.mul_eq_pow_smul_one_of_map_eq_pow_smul`), compatible-action scaling
(`Matrix.smul_mul_map_eq_of_map_eq_pow_smul`), and scaled endomorphism transition matrices
(`Matrix.exists_map_eq_pow_smul_mul_of_map_eq_pow_smul`).

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` (`frobTwist`, `exists_transition_matrix`,
`exists_map_mul_smul_eq`, the height product in `exists_isPeriodMatrixOf`, and
`exists_frob_of_hasInvariantColumns`).
-/

public section

namespace RingHom

/-- If `M` is invertible with `R * M.map σ = M` and `R * N.map σ = N`, then `σ` fixes `M⁻¹ * N`. -/
theorem map_matrix_inv_mul_eq_self_of_mul_map_eq {κ μ B : Type*} [Fintype κ] [DecidableEq κ]
    [Semiring B] (σ : B →+* B) {R : Matrix κ κ B} {M : (Matrix κ κ B)ˣ} {N : Matrix κ μ B}
    (hM : R * M.val.map σ = M.val) (hN : R * N.map σ = N) :
    (M⁻¹.val * N).map σ = M⁻¹.val * N := by
  have h1 : M.val * (M⁻¹.val * N).map σ = N := by
    calc M.val * (M⁻¹.val * N).map σ
        = R * (M.val.map σ * (M⁻¹.val * N).map σ) := by rw [← Matrix.mul_assoc, hM]
      _ = R * (M.val * (M⁻¹.val * N)).map σ := by rw [← Matrix.map_mul]
      _ = N := by rw [← Matrix.mul_assoc, M.mul_inv, Matrix.one_mul, hN]
  calc (M⁻¹.val * N).map σ
      = M⁻¹.val * (M.val * (M⁻¹.val * N).map σ) := by
        rw [← Matrix.mul_assoc, M.inv_mul, Matrix.one_mul]
    _ = M⁻¹.val * N := by rw [h1]

end RingHom

namespace Matrix

section Semiring

variable {κ A B : Type*} [Semiring A] [Semiring B]

/-- If `M, N` satisfy `R g * M.map (σ g) = M` and `R g * N.map (σ g) = N`, and `σ`-fixed elements
lift to `S ⊆ A` along injective `ι`, then `M⁻¹ * N` and `N⁻¹ * M` lift to mutual inverses over
`S`. -/
theorem exists_transition_matrix_of_mul_map_eq [Fintype κ] [DecidableEq κ] {G : Type*}
    {ι : A →+* B} (hι : Function.Injective ι) {S : Subsemiring A} {σ : G → B →+* B}
    {R : G → Matrix κ κ B} {M N : (Matrix κ κ B)ˣ} (hM : ∀ g, R g * M.val.map (σ g) = M.val)
    (hN : ∀ g, R g * N.val.map (σ g) = N.val)
    (hlift : ∀ b : B, (∀ g, σ g b = b) → ∃ s ∈ S, ι s = b) :
    ∃ X X' : Matrix κ κ A, (∀ i j, X i j ∈ S) ∧ (∀ i j, X' i j ∈ S) ∧
      X.map ι = M⁻¹.val * N.val ∧ X'.map ι = N⁻¹.val * M.val ∧ X' * X = 1 ∧ X * X' = 1 := by
  choose X hX_mem hX using fun i j ↦ hlift ((M⁻¹.val * N.val) i j) fun g ↦
    congrFun (congrFun ((σ g).map_matrix_inv_mul_eq_self_of_mul_map_eq (hM g) (hN g)) i) j
  choose X' hX'_mem hX' using fun i j ↦ hlift ((N⁻¹.val * M.val) i j) fun g ↦
    congrFun (congrFun ((σ g).map_matrix_inv_mul_eq_self_of_mul_map_eq (hN g) (hM g)) i) j
  have hXm : (Matrix.of X).map ι = M⁻¹.val * N.val := Matrix.ext hX
  have hX'm : (Matrix.of X').map ι = N⁻¹.val * M.val := Matrix.ext hX'
  refine ⟨Matrix.of X, Matrix.of X', hX_mem, hX'_mem, hXm, hX'm, Matrix.map_injective hι ?_,
    Matrix.map_injective hι ?_⟩ <;>
    simp [Matrix.map_mul, hXm, hX'm, mul_assoc]

/-- If `φ` commutes with `σ` and fixes `R`, then `R * M.map σ = M` passes to `M.map φ`. -/
theorem mul_map_map_eq_of_commute [Fintype κ] {μ : Type*} {φ σ : B →+* B}
    {R : Matrix κ κ B} {M : Matrix κ μ B}
    (hcomm : ∀ b, φ (σ b) = σ (φ b)) (hR : R.map φ = R) (hM : R * M.map σ = M) :
    R * (M.map φ).map σ = M.map φ := by
  have h := congrArg (Matrix.map · φ) hM
  rw [Matrix.map_mul, hR] at h
  simpa only [Matrix.map_map, Function.comp_def, hcomm] using h

end Semiring

section CommSemiring

variable {κ A B : Type*} [Fintype κ] [CommSemiring A] [CommSemiring B]

/-- If `U` lifts `c ^ a • M` and `U'` lifts `c ^ b • M⁻¹` along injective `ι`, then
`U * U' = c ^ (a + b) • 1`. -/
theorem mul_eq_pow_smul_one_of_map_eq_pow_smul [DecidableEq κ] {ι : A →+* B}
    (hι : Function.Injective ι) {c : A} {a b : ℕ} {M : (Matrix κ κ B)ˣ} {U U' : Matrix κ κ A}
    (hU : U.map ι = ι c ^ a • M.val) (hU' : U'.map ι = ι c ^ b • M⁻¹.val) :
    U * U' = c ^ (a + b) • (1 : Matrix κ κ A) := by
  apply Matrix.map_injective hι; dsimp only
  rw [Matrix.map_mul, hU, hU', smul_mul_smul, ← pow_add, M.mul_inv]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- If `U` lifts `c ^ a • M` along injective `ι`, `gA` and `g` are compatible,
`R_A.map ι * M.map g = M`, and `g (ι c) * ι r = ι c`, then `(r ^ a • R_A) * U.map gA = U`. -/
theorem smul_mul_map_eq_of_map_eq_pow_smul {μ : Type*} {ι : A →+* B}
    (hι : Function.Injective ι) {gA : A →+* A} {g : B →+* B} (hcomp : ∀ x, ι (gA x) = g (ι x))
    {c r : A} (hcr : g (ι c) * ι r = ι c) {a : ℕ} {R_A : Matrix κ κ A} {U : Matrix κ μ A}
    {M : Matrix κ μ B} (hU : U.map ι = ι c ^ a • M) (hM : R_A.map ι * M.map g = M) :
    (r ^ a • R_A) * U.map gA = U := by
  have hUg : (U.map gA).map ι = g (ι c) ^ a • M.map g := by
    ext i j; simpa [hcomp] using congrArg g (congrFun (congrFun hU i) j)
  have hR : (r ^ a • R_A).map ι = ι r ^ a • R_A.map ι := by ext i j; simp
  apply Matrix.map_injective hι; dsimp only
  rw [Matrix.map_mul, hR, hUg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow,
    mul_comm (ι r), hcr, hM, hU]

/-- If `U` lifts `(e * τ) ^ a • M`, `φ(ι τ) = ι(e * τ * v)`, `φA e ∈ S` has inverse `w ∈ S`, and
`X, X'` over `S` satisfy `X' * X = 1` and `X.map ι = M⁻¹ * φ(M)`, then the scaled transition
matrices `F = (φA e) ^ a • X` and `F' = w ^ a • X'` lie over `S`, satisfy `F' * F = F * F' = 1`,
and give `U.map φA = v ^ a • (U * F)`. -/
theorem exists_map_eq_pow_smul_mul_of_map_eq_pow_smul [DecidableEq κ] {ι : A →+* B}
    (hι : Function.Injective ι) {φA : A →+* A} {φ : B →+* B} (hcomp : ∀ x, ι (φA x) = φ (ι x))
    {S : Subsemiring A} {e τ v w : A} {a : ℕ} {M : (Matrix κ κ B)ˣ} {U : Matrix κ κ A}
    (hU : U.map ι = ι (e * τ) ^ a • M.val) (hφτ : φ (ι τ) = ι (e * τ * v)) (hφe : φA e ∈ S)
    (hw : w ∈ S) (hwe : w * φA e = 1) {X X' : Matrix κ κ A} (hX_mem : ∀ i j, X i j ∈ S)
    (hX'_mem : ∀ i j, X' i j ∈ S) (hX : X.map ι = M⁻¹.val * M.val.map φ) (hX'X : X' * X = 1) :
    ∃ F F' : Matrix κ κ A, (∀ i j, F i j ∈ S) ∧ (∀ i j, F' i j ∈ S) ∧
      F' * F = 1 ∧ F * F' = 1 ∧ U.map φA = v ^ a • (U * F) := by
  have hXX' : X * X' = 1 := mul_eq_one_comm.mp hX'X
  refine ⟨φA e ^ a • X, w ^ a • X', fun i j ↦ S.mul_mem (S.pow_mem hφe a) (hX_mem i j),
    fun i j ↦ S.mul_mem (S.pow_mem hw a) (hX'_mem i j),
    by rw [smul_mul_smul, ← mul_pow, hwe, one_pow, one_smul, hX'X],
    by rw [smul_mul_smul, ← mul_pow, mul_comm (φA e), hwe, one_pow, one_smul, hXX'],
    Matrix.map_injective hι ?_⟩
  have hUφ : (U.map φA).map ι = (φ (ι e) * ι (e * τ * v)) ^ a • M.val.map φ := by
    ext i j; simpa [hcomp, hφτ, map_mul, mul_pow] using congrArg φ (congrFun (congrFun hU i) j)
  have hF : (φA e ^ a • X).map ι = φ (ι e) ^ a • (M⁻¹.val * M.val.map φ) := by
    ext i j; simpa [hcomp] using congrArg (φ (ι e) ^ a * ·) (congrFun (congrFun hX i) j)
  have hmul : (U * (φA e ^ a • X)).map ι = (ι (e * τ) * φ (ι e)) ^ a • M.val.map φ := by
    rw [Matrix.map_mul, hU, hF, smul_mul_smul, ← mul_pow, ← mul_assoc, M.mul_inv, one_mul]
  dsimp only; rw [hUφ]; ext i j
  have he := congrFun (congrFun hmul i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow] at he ⊢
  rw [he]; simp only [mul_pow]; ac_rfl

end CommSemiring

end Matrix
