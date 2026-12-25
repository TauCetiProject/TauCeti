/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import Mathlib.Algebra.Lie.Classical
import TauCeti.LinearAlgebra.Matrix.Determinant.Block.Compression
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks

/-!
# Determinants of the blocks of one sign in adapted frames

Let `t`, `s` be signs on finite types and `σ` a sign. For matrices `x` and `G` the product of their
blocks on the indices of sign `σ` is a square matrix, and its determinant is a value of a matrix of
linear forms of `TauCeti.Fock.signBlockForm`. This file computes these determinants for matrices
written in frames that carry the signs `t'`, `s'` to the exchange of the two copies of a type `p`
and the signs `t`, `s`.

## Main results

* `TauCeti.Fock.det_toBlock_mul_toBlock_of_frames`: in frames, the determinant for
  `diag(-α, -α, u)` and `diag(-1, -1, F)` is `det α` times that for `u` and `F`.

## References

Ported from `New.diagonal_sign_eq` and `New.principalMinor_conj_fromBlocks` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
The source treats one hyperbolic plane (`p = Unit`) and a scalar `α`.
-/

public section

open Matrix

namespace TauCeti.Fock

variable {R C R' C' p : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  [Fintype R'] [DecidableEq R'] [Fintype C'] [DecidableEq C'] [Fintype p] [DecidableEq p]
  {t : R → ℤˣ} {s : C → ℤˣ} {t' : R' → ℤˣ} {s' : C' → ℤˣ}

/-- The determinant of `diag(α, α)` cut down to the `σ`-eigenspace of the exchange `J` of the two
summands and completed by `1` on the other eigenspace is `det α`. -/
private theorem det_eigenspace_exchange (α : Matrix p p ℂ) (σ : ℤˣ) {e : Matrix (p ⊕ p) (p ⊕ p) ℂ}
    (he : e = (2⁻¹ : ℂ) • (1 + ((σ : ℤ) : ℂ) • LieAlgebra.Orthogonal.JD p ℂ)) :
    (1 - e + e * -(fromBlocks α 0 0 α) * e * -1 * e).det = α.det := by
  have h_e : e = fromBlocks ((2⁻¹ : ℂ) • 1) ((2⁻¹ * ((σ : ℤ) : ℂ)) • 1)
      ((2⁻¹ * ((σ : ℤ) : ℂ)) • 1) ((2⁻¹ : ℂ) • 1) := by
    rw [he, LieAlgebra.Orthogonal.JD, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add,
      fromBlocks_smul]
    simp [smul_smul]
  have h_sq : (((σ : ℤ) : ℂ)) * ((σ : ℤ) : ℂ) = 1 := by
    obtain rfl | rfl := Int.units_eq_one_or σ <;> simp
  have h_idem : e * e = e := by
    rw [h_e, fromBlocks_multiply]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
    congr 2 <;> first | ring1 | linear_combination (1 / 4 : ℂ) * h_sq
  have h_comm : e * fromBlocks α 0 0 α = fromBlocks α 0 0 α * e := by
    rw [h_e, fromBlocks_multiply, fromBlocks_multiply]
    simp
  have h_eq : 1 - e + e * -(fromBlocks α 0 0 α) * e * -1 * e =
      fromBlocks ((2⁻¹ : ℂ) • (α + 1)) ((2⁻¹ * ((σ : ℤ) : ℂ)) • (α - 1))
        ((2⁻¹ * ((σ : ℤ) : ℂ)) • (α - 1)) ((2⁻¹ : ℂ) • (α + 1)) := by
    have h_prod : e * -(fromBlocks α 0 0 α) * e * -1 * e = fromBlocks α 0 0 α * e := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_one]
      rw [h_comm, Matrix.mul_assoc _ e e, h_idem, Matrix.mul_assoc _ e e, h_idem]
    rw [h_prod, h_e, fromBlocks_multiply, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, fromBlocks_add]
    simp only [Matrix.mul_smul, Matrix.mul_one, zero_add]
    congr 1 <;> module
  rw [h_eq, det_fromBlocks_eq_det_add_mul_det_sub]
  obtain rfl | rfl := Int.units_eq_one_or σ
  · rw [show (2⁻¹ : ℂ) • (α + 1) + (2⁻¹ * (((1 : ℤˣ) : ℤ) : ℂ)) • (α - 1) = α by
        push_cast; module,
      show (2⁻¹ : ℂ) • (α + 1) - (2⁻¹ * (((1 : ℤˣ) : ℤ) : ℂ)) • (α - 1) = 1 by
        push_cast; module, det_one, mul_one]
  · rw [show (2⁻¹ : ℂ) • (α + 1) + (2⁻¹ * (((-1 : ℤˣ) : ℤ) : ℂ)) • (α - 1) = 1 by
        push_cast; module,
      show (2⁻¹ : ℂ) • (α + 1) - (2⁻¹ * (((-1 : ℤˣ) : ℤ) : ℂ)) • (α - 1) = α by
        push_cast; module, det_one, one_mul]

omit [Fintype R] [Fintype p] in
/-- The projection on the `σ`-eigenspace of the exchange of the two copies of `p` and on the
coordinates of sign `σ` is `(1 + σ diag(J, S)) / 2`. -/
private theorem fromBlocks_diagonal_ite_eq {σ : ℤˣ} {e : Matrix (p ⊕ p) (p ⊕ p) ℂ}
    (he : e = (2⁻¹ : ℂ) • (1 + ((σ : ℤ) : ℂ) • LieAlgebra.Orthogonal.JD p ℂ)) (t : R → ℤˣ) :
    fromBlocks e 0 0 (diagonal fun i ↦ if t i = σ then (1 : ℂ) else 0) =
      (2⁻¹ : ℂ) • (1 + ((σ : ℤ) : ℂ) •
        fromBlocks (LieAlgebra.Orthogonal.JD p ℂ) 0 0 (signMatrix t)) := by
  rw [diagonal_ite_eq_smul_signMatrix, he]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply, mul_add]

/-- **Determinants of blocks of one sign in adapted frames.** Let the unitary matrix `P` and the
matrix `K` with `K Q = 1` carry the signs `t'` and `s'` to the exchange of the two copies of `p`
and the signs `t` and `s`. The determinant of the product of the blocks of sign `σ` of
`P diag(-α, -α, u) K` and `Q diag(-1, -1, F) Pᴴ` is `det α` times that of the product of the blocks
of sign `σ` of `u` and `F`. -/
theorem det_toBlock_mul_toBlock_of_frames {P : Matrix R' ((p ⊕ p) ⊕ R) ℂ}
    {K : Matrix ((p ⊕ p) ⊕ C) C' ℂ} {Q : Matrix C' ((p ⊕ p) ⊕ C) ℂ} (hP : P * Pᴴ = 1)
    (hP' : Pᴴ * P = 1)
    (hPt : signMatrix t' * P = P * fromBlocks (LieAlgebra.Orthogonal.JD p ℂ) 0 0 (signMatrix t))
    (hKs : K * signMatrix s' = fromBlocks (LieAlgebra.Orthogonal.JD p ℂ) 0 0 (signMatrix s) * K)
    (hKQ : K * Q = 1) (α : Matrix p p ℂ) (u : Matrix R C ℂ) (F : Matrix C R ℂ) (σ : ℤˣ) :
    ((P * fromBlocks (-(fromBlocks α 0 0 α)) 0 0 u * K).toBlock (t' · = σ) (s' · = σ) *
        (Q * fromBlocks (-1) 0 0 F * Pᴴ).toBlock (s' · = σ) (t' · = σ)).det =
      α.det * (u.toBlock (t · = σ) (s · = σ) * F.toBlock (s · = σ) (t · = σ)).det := by
  set e : Matrix (p ⊕ p) (p ⊕ p) ℂ :=
    (2⁻¹ : ℂ) • (1 + ((σ : ℤ) : ℂ) • LieAlgebra.Orthogonal.JD p ℂ) with he
  rw [det_toBlock_mul_toBlock_eq, det_toBlock_mul_toBlock_eq, ← det_eigenspace_exchange α σ he]
  set E' := diagonal fun i ↦ if t' i = σ then (1 : ℂ) else 0 with hE'
  set H' := diagonal fun i ↦ if s' i = σ then (1 : ℂ) else 0 with hH'
  set E := diagonal fun i ↦ if t i = σ then (1 : ℂ) else 0 with hE
  set H := diagonal fun i ↦ if s i = σ then (1 : ℂ) else 0 with hH
  -- In the frames the projections on the indices of sign `σ` are block diagonal.
  have h_block := fromBlocks_diagonal_ite_eq he t
  have h_block' := fromBlocks_diagonal_ite_eq he s
  have hPE : E' * P = P * fromBlocks e 0 0 E := by
    rw [hE, h_block, hE', diagonal_ite_eq_smul_signMatrix]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hPt]
  have hPE' : Pᴴ * E' = fromBlocks e 0 0 E * Pᴴ := by
    calc Pᴴ * E' = Pᴴ * (E' * P) * Pᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hP, Matrix.mul_one]
      _ = fromBlocks e 0 0 E * Pᴴ := by rw [hPE, ← Matrix.mul_assoc, hP', Matrix.one_mul]
  have hKH : K * H' = fromBlocks e 0 0 H * K := by
    rw [hH, h_block', hH', diagonal_ite_eq_smul_signMatrix]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hKs]
  have h_mid : 1 - E' + E' * (P * fromBlocks (-(fromBlocks α 0 0 α)) 0 0 u * K) * H' *
      (Q * fromBlocks (-1) 0 0 F * Pᴴ) * E' =
      P * fromBlocks (1 - e + e * -(fromBlocks α 0 0 α) * e * -1 * e) 0 0
        (1 - E + E * u * H * F * E) * Pᴴ := by
    have h_blocks : fromBlocks (1 - e + e * -(fromBlocks α 0 0 α) * e * -1 * e) 0 0
        (1 - E + E * u * H * F * E) = 1 - fromBlocks e 0 0 E +
          fromBlocks e 0 0 E * fromBlocks (-(fromBlocks α 0 0 α)) 0 0 u * fromBlocks e 0 0 H *
            fromBlocks (-1) 0 0 F * fromBlocks e 0 0 E := by
      simp only [fromBlocks_multiply, ← fromBlocks_one (l := p ⊕ p) (m := R), sub_eq_add_neg,
        fromBlocks_neg, fromBlocks_add]
      simp
    have h_one : 1 - E' = P * (1 - fromBlocks e 0 0 E) * Pᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP, ← hPE, Matrix.mul_assoc, hP,
        Matrix.mul_one]
    calc _ = 1 - E' + E' * P * fromBlocks (-(fromBlocks α 0 0 α)) 0 0 u * (K * H' * Q) *
          fromBlocks (-1) 0 0 F * (Pᴴ * E') := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hKH, Matrix.mul_assoc _ K Q, hKQ, Matrix.mul_one, hPE, hPE', h_one, h_blocks,
          Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_assoc]
  rw [h_mid, det_conj_of_mul_eq_one hP hP', det_fromBlocks_zero₂₁]

end TauCeti.Fock
