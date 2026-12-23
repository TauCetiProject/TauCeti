/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.CompletionAtInfty.PolynomialLattice.SuccessiveMinima
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

/-!
# Shrinking inequality for symmetric polynomial lattices

Over a finite field `k = 𝔽_q`, let `A = k[T]` and `K_∞ = RatFunc.CompletionAtInfty k`. For a
vector `y ∈ K_∞^n`, write `|y| = TauCeti.inftyVecVal y = max_i |y_i|` for the supremum valuation
and `‖y‖ = TauCeti.inftyNegVecVal y = max_i |negPart (y_i)|` for the fractional-part valuation
(the distance from `y` to `k[T]^n`, i.e., the supremum over the strictly negative Laurent parts).

Building on the orthogonal factorization, strict-ball point counts, and adjoint minima reciprocity
from `TauCeti.FieldTheory.RatFunc.CompletionAtInfty.PolynomialLattice.SuccessiveMinima`, this
file defines for any `n × n` matrix `γ` over `K_∞` and integers `a, c` the lattice count

`N_{γ, a, c} = #{x ∈ 𝔽_q[T]^n : |x| < exp a, ‖γ x‖ < exp (-c)}`
(`TauCeti.polyLatticeCount`),

and proves the symmetric shrinking inequality: whenever `γ` is symmetric, `c ≥ 0`, and `s : ℕ`,
`N_{γ, a, c} ≤ q ^ (n * s + n * ⌊(a - c) / 2⌋₊) * N_{γ, a - s, c + s}`
(`TauCeti.polyLatticeCount_le_mul_of_isSymm`).

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. (2) 191
  (2020), 893–948, §6, Lemma 6.4 and its proof (pp. 937–938), and Lemma 3.3.5 of Lee's thesis
  cited therein.
-/

public section

open Matrix Matrix.GeneralLinearGroup RatFunc.CompletionAtInfty
open scoped Polynomial WithZero

namespace TauCeti

section SymmetricLatticeShrinking

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)] {n : ℕ}

/-- For a matrix `γ` over `RatFunc.CompletionAtInfty k` and integers `a, c`,
`polyLatticeCount γ a c` is `#{x ∈ k[T]^n : |x| < exp a, ‖γ x‖ < exp (-c)}`, where
`|x| = TauCeti.inftyVecVal x` and `‖y‖ = TauCeti.inftyNegVecVal y = max_i |negPart (y_i)|`
is the distance from `y` to `k[T]^n`. -/
noncomputable def polyLatticeCount (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k))
    (a c : ℤ) : ℕ :=
  Nat.card {x : Fin n → k[X] //
    inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp a ∧
    inftyNegVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x)) < WithZero.exp (-c)}

/-- Defining formula for `TauCeti.polyLatticeCount`. -/
theorem polyLatticeCount_def (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c : ℤ) :
    polyLatticeCount γ a c =
      Nat.card {x : Fin n → k[X] //
        inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp a ∧
        inftyNegVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x)) <
          WithZero.exp (-c)} := by
  rfl

/-- When `a ≤ 0`, only `x = 0` satisfies `|x| < exp a`, so `polyLatticeCount γ a c = 1`. -/
theorem polyLatticeCount_eq_one_of_nonpos
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) {a : ℤ} (ha : a ≤ 0) (c : ℤ) :
    polyLatticeCount γ a c = 1 := by
  have huniv : Subsingleton {x : Fin n → k[X] //
      inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp a ∧
      inftyNegVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x)) <
        WithZero.exp (-c)} := by
    refine ⟨fun x y => Subtype.ext (funext fun i => ?_)⟩
    have hx := eq_zero_of_valuation_algebraMap_polynomial_lt_exp ha
      ((Valuation.supVec_lt_iff (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)
        WithZero.exp_pos).mp x.property.1 i)
    have hy := eq_zero_of_valuation_algebraMap_polynomial_lt_exp ha
      ((Valuation.supVec_lt_iff (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)
        WithZero.exp_pos).mp y.property.1 i)
    rw [hx, hy]
  have h0_mem : (0 : Fin n → k[X]) ∈ {x : Fin n → k[X] |
      inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp a ∧
      inftyNegVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x)) <
        WithZero.exp (-c)} := by
    have hcomp0 : (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ (0 : Fin n → k[X])) = 0 := by
      funext i; simp
    refine ⟨?_, ?_⟩
    · rw [hcomp0, inftyVecVal, Valuation.supVec_zero]; exact WithZero.exp_pos
    · rw [hcomp0, Matrix.mulVec_zero, inftyNegVecVal_zero]; exact WithZero.exp_pos
  exact @Nat.card_unique _ ⟨⟨0, h0_mem⟩⟩ huniv

@[instance_reducible]
private noncomputable def invertibleUnitXSmulOne (x : ℤ) :
    Invertible (((unitX k ^ x : (RatFunc.CompletionAtInfty k)ˣ) :
      RatFunc.CompletionAtInfty k) •
      (1 : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k))) where
  invOf := ((unitX k ^ (-x) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1
  invOf_mul_self := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Units.val_mul,
      ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  mul_invOf_self := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Units.val_mul,
      ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]

private noncomputable def blockMatrix
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c : ℤ) :
    GL (Fin (n + n)) (RatFunc.CompletionAtInfty k) :=
  let _ := invertibleUnitXSmulOne (k := k) (n := n) (-a)
  let _ := invertibleUnitXSmulOne (k := k) (n := n) c
  let _ := Matrix.fromBlocksZero₁₂Invertible
    (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
      (1 : Matrix (Fin n) (Fin n) _))
    (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • γ)
    (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
      (1 : Matrix (Fin n) (Fin n) _))
  finSumFinEquiv.reindexGL (RatFunc.CompletionAtInfty k)
    (unitOfInvertible (Matrix.fromBlocks
      (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1)
      0
      (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • γ)
      (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1)))

private theorem symJ_fromBlocks_mul
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c : ℤ) :
    Matrix.J (Fin n) (RatFunc.CompletionAtInfty k) *
      Matrix.fromBlocks
        (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1)
        0
        (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • γ)
        (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1) *
      Matrix.J (Fin n) (RatFunc.CompletionAtInfty k) =
    -(Matrix.fromBlocks
      (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1)
      (-(((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • γ))
      0
      (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1)) := by
  simp only [Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, neg_zero, neg_neg]
  simp

private theorem coe_blockMatrix
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c : ℤ) :
    ((blockMatrix γ a c : GL (Fin (n + n)) (RatFunc.CompletionAtInfty k)) :
      Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
            (1 : Matrix (Fin n) (Fin n) _))
          0
          (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • γ)
          (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
            (1 : Matrix (Fin n) (Fin n) _))) := by
  rw [blockMatrix, Equiv.coe_reindexGL, val_unitOfInvertible, ← Matrix.reindex_apply]

private theorem coe_blockMatrix_inv
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c : ℤ) :
    (((blockMatrix γ a c)⁻¹ : GL (Fin (n + n)) (RatFunc.CompletionAtInfty k)) :
      Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
            (1 : Matrix (Fin n) (Fin n) _))
          0
          ((-((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k)) • γ)
          (((unitX k ^ (-c) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
            (1 : Matrix (Fin n) (Fin n) _))) := by
  rw [blockMatrix, ← map_inv, Equiv.coe_reindexGL, ← Matrix.reindex_apply]
  congr 1
  let _ := invertibleUnitXSmulOne (k := k) (n := n) (-a)
  let _ := invertibleUnitXSmulOne (k := k) (n := n) c
  let _ := Matrix.fromBlocksZero₁₂Invertible
    (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
      (1 : Matrix (Fin n) (Fin n) _))
    (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • γ)
    (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
      (1 : Matrix (Fin n) (Fin n) _))
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [val_unitOfInvertible]
  have hinv : ⅟(Matrix.fromBlocks
      (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
        (1 : Matrix (Fin n) (Fin n) _))
      0
      (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • γ)
      (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
        (1 : Matrix (Fin n) (Fin n) _))) =
    Matrix.fromBlocks
      (((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
        (1 : Matrix (Fin n) (Fin n) _))
      0
      ((-((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k)) • γ)
      (((unitX k ^ (-c) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
        (1 : Matrix (Fin n) (Fin n) _)) := by
    rw [Matrix.invOf_fromBlocks_zero₁₂_eq]
    have hinvA : ⅟(((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) :
        RatFunc.CompletionAtInfty k) •
        (1 : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k))) =
        ((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1 := by
      rw [show ⅟(((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) :
          RatFunc.CompletionAtInfty k) •
          (1 : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k))) =
          ((unitX k ^ (-(-a)) : (RatFunc.CompletionAtInfty k)ˣ) :
            RatFunc.CompletionAtInfty k) • 1 from rfl, neg_neg]
    have hinvC : ⅟(((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) :
        RatFunc.CompletionAtInfty k) •
        (1 : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k))) =
        ((unitX k ^ (-c) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • 1 :=
      rfl
    rw [hinvA, hinvC]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      neg_smul, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      one_mul, mul_one]
  rw [← hinv, mul_invOf_self]

private theorem coe_blockMatrix_inverseTranspose
    {γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)} (hγ : γ.IsSymm) (a c : ℤ) :
    (((blockMatrix γ a c).inverseTranspose : GL (Fin (n + n)) (RatFunc.CompletionAtInfty k)) :
      Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
            (1 : Matrix (Fin n) (Fin n) _))
          ((-((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k)) • γ)
          0
          (((unitX k ^ (-c) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
            (1 : Matrix (Fin n) (Fin n) _))) := by
  rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, coe_blockMatrix_inv,
    Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero,
    hγ.eq]

private theorem smul_symJ_fromBlocks_mul_neg_symJ
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c : ℤ) :
    ((unitX k ^ (a - c) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
        (Matrix.J (Fin n) (RatFunc.CompletionAtInfty k) *
          Matrix.fromBlocks
            (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
              1)
            0
            (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) • γ)
            (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
              1) *
          -Matrix.J (Fin n) (RatFunc.CompletionAtInfty k)) =
      Matrix.fromBlocks
        (((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
          (1 : Matrix (Fin n) (Fin n) _))
        ((-((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k)) • γ)
        0
        (((unitX k ^ (-c) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
          (1 : Matrix (Fin n) (Fin n) _)) := by
  have hx1 : ((unitX k ^ (a - c) : (RatFunc.CompletionAtInfty k)ˣ) :
      RatFunc.CompletionAtInfty k) *
      ((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) =
      ((unitX k ^ a : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) := by
    rw [← Units.val_mul, ← _root_.zpow_add, sub_add_cancel]
  have hx2 : ((unitX k ^ (a - c) : (RatFunc.CompletionAtInfty k)ˣ) :
      RatFunc.CompletionAtInfty k) *
      ((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) =
      ((unitX k ^ (-c) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) := by
    rw [← Units.val_mul, ← _root_.zpow_add]
    congr 2; omega
  rw [Matrix.mul_neg, symJ_fromBlocks_mul, neg_neg, Matrix.fromBlocks_smul, smul_zero,
    smul_neg, smul_smul, smul_smul, smul_smul, hx1, hx2, ← neg_smul]

/-- For symmetric `γ`, the block lattice matrix `M = blockMatrix γ a c` satisfies
`M⁻ᵀ = T^(a - c) · J · M · J⁻¹` (with `J⁻¹ = -J`). -/
private theorem inverseTranspose_blockMatrix
    {γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)} (hγ : γ.IsSymm) (a c : ℤ) :
    (blockMatrix γ a c).inverseTranspose =
      GeneralLinearGroup.scalar (Fin (n + n)) (unitX k ^ (a - c)) *
        GeneralLinearGroup.map
          (algebraMap (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
            (RatFunc.CompletionAtInfty k))
          (GLSymplecticFin.symJ n
            (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring :
            GL (Fin (n + n)) _) *
        blockMatrix γ a c *
        GeneralLinearGroup.map (algebraMap k[X] _)
          (↑(GLSymplecticFin.symJ n k[X]))⁻¹ := by
  apply Units.ext
  have hJ_O : ((GeneralLinearGroup.map
      (algebraMap (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
        (RatFunc.CompletionAtInfty k))
      (GLSymplecticFin.symJ n
        (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring :
        GL (Fin (n + n)) _) : GL (Fin (n + n)) (RatFunc.CompletionAtInfty k)) :
      Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.J (Fin n) (RatFunc.CompletionAtInfty k)) := by
    rw [← GLSymplecticFin.coe_map, GLSymplecticFin.map_symJ, GLSymplecticFin.coe_symJ,
      JFin_eq_submatrix, ← Matrix.reindex_apply]
  have hJ_A : ((GeneralLinearGroup.map (algebraMap k[X] (RatFunc.CompletionAtInfty k))
      (↑(GLSymplecticFin.symJ n k[X]))⁻¹ : GL (Fin (n + n)) (RatFunc.CompletionAtInfty k)) :
      Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (-Matrix.J (Fin n) (RatFunc.CompletionAtInfty k)) := by
    rw [map_inv, ← GLSymplecticFin.coe_map, GLSymplecticFin.map_symJ,
      GLSymplecticFin.coe_symJ_inv, JFin_eq_submatrix, ← Matrix.reindex_apply,
      Matrix.reindex_apply]
    exact (congr_fun₂ (Matrix.submatrix_neg _) _ _).symm
  rw [coe_blockMatrix_inverseTranspose hγ a c, Units.val_mul, Units.val_mul, Units.val_mul,
    hJ_O, hJ_A, coe_blockMatrix, GeneralLinearGroup.coe_scalar, scalar_apply,
    ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.reindex_apply, Matrix.smul_mul, Matrix.submatrix_mul_equiv]
  rw [← smul_symJ_fromBlocks_mul_neg_symJ γ a c]
  ext i j
  simp

private theorem blockMatrix_exponent_add_rev
    {γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)} (hγ : γ.IsSymm) (a c : ℤ)
    {U : GL (Fin (n + n)) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin (n + n) → ℤ} {δ : GL (Fin (n + n)) k[X]} (he : Monotone e)
    (hM : blockMatrix γ a c = GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) δ)
    (i : Fin (n + n)) :
    e i + e (Fin.rev i) = c - a := by
  let M := blockMatrix γ a c
  have h1 : successiveMinimum (adjointCoefficientLattice (R := k[X]) M) i =
      WithZero.exp (-e (Fin.rev i)) := by
    rw [successiveMinimum_adjointCoefficientLattice,
      successiveMinimum_eq_exp_of_factorization he hM (Fin.rev i), WithZero.exp_neg]
  let M₁ := GeneralLinearGroup.scalar (Fin (n + n)) (unitX k ^ (a - c)) *
    GeneralLinearGroup.map
      (algebraMap (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
        (RatFunc.CompletionAtInfty k))
      (GLSymplecticFin.symJ n
        (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring :
        GL (Fin (n + n)) _) *
    blockMatrix γ a c
  have hcoeff : (coefficientLattice (R := k[X])
      (M₁ * GeneralLinearGroup.map (algebraMap k[X] _)
        ((GLSymplecticFin.symJ n k[X] : GL (Fin (n + n)) k[X])⁻¹)) : Submodule k[X] _) =
      coefficientLattice (R := k[X]) M₁ :=
    coefficientLattice_mul M₁ _
  have h2 : successiveMinimum (adjointCoefficientLattice (R := k[X]) M) i =
      WithZero.exp (a - c + e i) := by
    rw [← coefficientLattice_inverseTranspose, inverseTranspose_blockMatrix hγ a c, hcoeff]
    dsimp only [M₁]
    rw [mul_assoc, successiveMinimum_scalar_unitX_zpow_mul,
      successiveMinimum_map_valuationSubring_mul,
      successiveMinimum_eq_exp_of_factorization he hM i, WithZero.exp_add]
  have heq := WithZero.exp_injective (h1.symm.trans h2)
  omega

private theorem blockMatrix_mulVec_ball_iff
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c t : ℤ)
    (x y : Fin n → k[X]) :
    inftyVecVal ((blockMatrix γ a c :
        Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘ Fin.append x y)) < WithZero.exp (-t) ↔
      inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp (a - t) ∧
      inftyVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) +
        algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ y) < WithZero.exp (-(c + t)) := by
  have hcomp_append : (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ Fin.append x y) =
      Fin.append (algebraMap k[X] _ ∘ x) (algebraMap k[X] _ ∘ y) := by
    funext j
    cases j using Fin.addCases <;>
      simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
  have hmv : (blockMatrix γ a c :
      Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘ Fin.append x y) =
      Fin.append
        (((unitX k ^ (-a) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
          (algebraMap k[X] _ ∘ x))
        (((unitX k ^ c : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) •
          (γ *ᵥ (algebraMap k[X] _ ∘ x) + algebraMap k[X] _ ∘ y)) := by
    rw [coe_blockMatrix, hcomp_append, Matrix.reindex_fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, ← smul_add,
      Function.comp_def, Fin.append_left, Fin.append_right]
  rw [hmv, inftyVecVal,
    Valuation.supVec_lt_iff (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)
      WithZero.exp_pos,
    Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  rw [inftyVecVal,
    Valuation.supVec_lt_iff (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)
      WithZero.exp_pos,
    Valuation.supVec_lt_iff (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)
      WithZero.exp_pos]
  simp only [Pi.add_apply]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · rw [map_mul, valuation_unitX_zpow, show a - t = -t - (-a) by omega, WithZero.exp_sub,
      lt_div_iff₀' (WithZero.exp_pos (a := -a))]
  · rw [map_mul, valuation_unitX_zpow, show -(c + t) = -t - c by omega, WithZero.exp_sub,
      lt_div_iff₀' (WithZero.exp_pos (a := c))]

private theorem blockMatrix_mulVec_elim_lt
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) {a c t : ℤ} (hct : 0 ≤ c + t)
    {x : Fin n → k[X]}
    (hx1 : inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp (a - t))
    (hx2 : inftyNegVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x)) <
      WithZero.exp (-(c + t))) :
    inftyVecVal ((blockMatrix γ a c :
        Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘
          Fin.append x (fun i => -polyPart ((γ *ᵥ (algebraMap k[X] _ ∘ x)) i)))) <
      WithZero.exp (-t) := by
  rw [blockMatrix_mulVec_ball_iff]
  refine ⟨hx1, ?_⟩
  obtain ⟨y, hy⟩ := (inftyNegVecVal_lt_exp_iff hct).mp hx2
  rwa [← eq_neg_polyPart_of_inftyVecVal_add_lt hct hy]

private theorem blockMatrix_decomp_spec
    {γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)} {a c t : ℤ}
    {v : Fin (n + n) → RatFunc.CompletionAtInfty k}
    (hv : v ∈ (coefficientLattice (R := k[X]) (blockMatrix γ a c) : Submodule k[X] _) ∧
      inftyVecVal v < WithZero.exp (-t)) :
    let c₀ := ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp hv.1).choose
    let x := c₀ ∘ Fin.castAdd n
    let y := c₀ ∘ Fin.natAdd n
    inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp (a - t) ∧
      inftyVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) +
        algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ y) < WithZero.exp (-(c + t)) := by
  let c₀ := ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp hv.1).choose
  have hv' : inftyVecVal ((blockMatrix γ a c :
      Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
      (algebraMap k[X] _ ∘ Fin.append (c₀ ∘ Fin.castAdd n) (c₀ ∘ Fin.natAdd n))) <
      WithZero.exp (-t) := by
    simp only [Function.comp_def]
    rw [Fin.append_castAdd_natAdd]
    exact ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp hv.1).choose_spec.symm ▸ hv.2
  exact (blockMatrix_mulVec_ball_iff γ a c t _ _).mp hv'

private noncomputable def polyLatticeEquivBall
    (γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)) (a c t : ℤ) (hct : 0 ≤ c + t) :
    {x : Fin n → k[X] //
        inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp (a - t) ∧
        inftyNegVecVal (γ *ᵥ (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x)) <
          WithZero.exp (-(c + t))} ≃
      {v : Fin (n + n) → RatFunc.CompletionAtInfty k //
        v ∈ (coefficientLattice (R := k[X]) (blockMatrix γ a c) : Submodule k[X] _) ∧
        inftyVecVal v < WithZero.exp (-t)} where
  toFun x :=
    ⟨(blockMatrix γ a c :
        Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘
          Fin.append x.val (fun i => -polyPart ((γ *ᵥ (algebraMap k[X] _ ∘ x.val)) i))),
      ⟨(mem_coefficientLattice_iff (blockMatrix γ a c)).mpr ⟨_, rfl⟩,
        blockMatrix_mulVec_elim_lt γ hct x.property.1 x.property.2⟩⟩
  invFun v :=
    let c₀ := ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp v.property.1).choose
    ⟨c₀ ∘ Fin.castAdd n,
      ⟨(blockMatrix_decomp_spec v.property).1,
        (inftyNegVecVal_lt_exp_iff hct).mpr ⟨_, (blockMatrix_decomp_spec v.property).2⟩⟩⟩
  left_inv x := Subtype.ext <| funext fun i => by
    have hmem : ((blockMatrix γ a c :
        Matrix (Fin (n + n)) (Fin (n + n)) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘
          Fin.append x.val (fun i => -polyPart ((γ *ᵥ (algebraMap k[X] _ ∘ x.val)) i)))) ∈
        (coefficientLattice (R := k[X]) (blockMatrix γ a c) : Submodule k[X] _) :=
      (mem_coefficientLattice_iff (blockMatrix γ a c)).mpr ⟨_, rfl⟩
    have hinj := (blockMatrix γ a c).mulVec_algebraMap_injective algebraMap_polynomial_injective
      ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp hmem).choose_spec
    simpa [Function.comp_apply, Fin.append_left] using congrFun hinj (Fin.castAdd n i)
  right_inv v := Subtype.ext <| by
    let c₀ := ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp v.property.1).choose
    have hy_eq : c₀ ∘ Fin.natAdd n =
        fun i => -polyPart ((γ *ᵥ (algebraMap k[X] _ ∘ (c₀ ∘ Fin.castAdd n))) i) :=
      eq_neg_polyPart_of_inftyVecVal_add_lt hct (blockMatrix_decomp_spec v.property).2
    have hc₀ : Fin.append (c₀ ∘ Fin.castAdd n)
        (fun i => -polyPart ((γ *ᵥ (algebraMap k[X] _ ∘ (c₀ ∘ Fin.castAdd n))) i)) = c₀ := by
      rw [← hy_eq]
      simp only [Function.comp_def]
      exact Fin.append_castAdd_natAdd
    dsimp only
    rw [hc₀, ((mem_coefficientLattice_iff (blockMatrix γ a c)).mp v.property.1).choose_spec]

private theorem sum_toNat_shrinking_bound
    (e : Fin (n + n) → ℤ) (he : Monotone e) (a c : ℤ)
    (hrev : ∀ i : Fin (n + n), e i + e (Fin.rev i) = c - a) (s : ℕ) :
    ∑ i : Fin (n + n), (-e i).toNat ≤
      (n * s + n * ((a - c) / 2).toNat) + ∑ i : Fin (n + n), (-(s : ℤ) - e i).toNat := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hleft : ∑ j : Fin n, (-e (Fin.castAdd n j)).toNat ≤
      n * s + ∑ j : Fin n, (-(s : ℤ) - e (Fin.castAdd n j)).toNat := by
    calc ∑ j : Fin n, (-e (Fin.castAdd n j)).toNat
        ≤ ∑ j : Fin n, (s + (-(s : ℤ) - e (Fin.castAdd n j)).toNat) :=
          Finset.sum_le_sum fun j _ => by omega
      _ = n * s + ∑ j : Fin n, (-(s : ℤ) - e (Fin.castAdd n j)).toNat := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hright : ∑ j : Fin n, (-e (Fin.natAdd n j)).toNat ≤
      n * ((a - c) / 2).toNat + ∑ j : Fin n, (-(s : ℤ) - e (Fin.natAdd n j)).toNat := by
    have hterm (j : Fin n) : (-e (Fin.natAdd n j)).toNat ≤
        ((a - c) / 2).toNat + (-(s : ℤ) - e (Fin.natAdd n j)).toNat := by
      have hle_rev : Fin.rev (Fin.natAdd n j) ≤ Fin.natAdd n j := by
        rw [Fin.le_def, Fin.val_rev, Fin.val_natAdd]
        omega
      have he_le := he hle_rev
      have hsum := hrev (Fin.natAdd n j)
      have hbound : -e (Fin.natAdd n j) ≤ (a - c) / 2 := by omega
      omega
    calc ∑ j : Fin n, (-e (Fin.natAdd n j)).toNat
        ≤ ∑ j : Fin n, (((a - c) / 2).toNat + (-(s : ℤ) - e (Fin.natAdd n j)).toNat) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = n * ((a - c) / 2).toNat + ∑ j : Fin n, (-(s : ℤ) - e (Fin.natAdd n j)).toNat := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  omega

private theorem polyLatticeCount_sub_add_eq
    {γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)} {a c t : ℤ} (hct : 0 ≤ c + t)
    {U : GL (Fin (n + n)) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin (n + n) → ℤ} {δ : GL (Fin (n + n)) k[X]}
    (hM : blockMatrix γ a c = GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) δ) :
    polyLatticeCount γ (a - t) (c + t) =
      Nat.card k ^ ∑ i : Fin (n + n), (-t - e i).toNat := by
  rw [polyLatticeCount_def, Nat.card_congr (polyLatticeEquivBall γ a c t hct),
    card_coefficientLattice_inftyVecVal_lt_exp_neg_of_factorization hM t,
    Finset.prod_pow_eq_pow_sum]

/-- **Shrinking inequality for symmetric polynomial lattices (Browning–Sawin, Lemma 6.4).**
Its proof uses Lee's thesis, Lemma 3.3.5 via the strict-ball point count. Over a finite field
`𝔽_q`, for a symmetric `n × n` matrix `γ` over `RatFunc.CompletionAtInfty k`, integers `a, c` with
`0 ≤ c`, and `s : ℕ`, `N_{γ, a, c} ≤ q ^ (n * s + n * ⌊(a - c) / 2⌋₊) * N_{γ, a - s, c + s}`,
where `N_{γ, a, c} = polyLatticeCount γ a c` counts `x ∈ 𝔽_q[T]^n` with `|x| < exp a` and
`‖γ x‖ = inftyNegVecVal (γ *ᵥ x) < exp (-c)`. -/
theorem polyLatticeCount_le_mul_of_isSymm [Finite k]
    {γ : Matrix (Fin n) (Fin n) (RatFunc.CompletionAtInfty k)} (hγ : γ.IsSymm)
    (a c : ℤ) (hc : 0 ≤ c) (s : ℕ) :
    polyLatticeCount γ a c ≤
      Nat.card k ^ (n * s + n * ((a - c) / 2).toNat) *
        polyLatticeCount γ (a - s) (c + s) := by
  obtain ⟨U, e, δ, he, hM⟩ := exists_orthogonal_factorization (blockMatrix γ a c)
  have hrev : ∀ i, e i + e (Fin.rev i) = c - a :=
    fun i => blockMatrix_exponent_add_rev hγ a c he hM i
  have hL : polyLatticeCount γ a c = Nat.card k ^ ∑ i : Fin (n + n), (-e i).toNat := by
    have h := polyLatticeCount_sub_add_eq (t := 0) (by omega) hM
    rwa [sub_zero, add_zero, neg_zero] at h |> fun h' => by
      simpa only [zero_sub] using h'
  have hR : polyLatticeCount γ (a - s) (c + s) =
      Nat.card k ^ ∑ i : Fin (n + n), (-(s : ℤ) - e i).toNat :=
    polyLatticeCount_sub_add_eq (t := s) (by omega) hM
  rw [hL, hR, ← pow_add]
  exact Nat.pow_le_pow_right Nat.card_pos (sum_toNat_shrinking_bound e he a c hrev s)

end SymmetricLatticeShrinking

section Checks

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)]

example [Finite k] :
    polyLatticeCount (0 : Matrix (Fin 1) (Fin 1) (RatFunc.CompletionAtInfty k)) 1 1 =
      Nat.card k ∧
    polyLatticeCount (0 : Matrix (Fin 1) (Fin 1) (RatFunc.CompletionAtInfty k)) 0 2 = 1 := by
  classical
  refine ⟨?_, polyLatticeCount_eq_one_of_nonpos _ le_rfl 2⟩
  have heq : {x : Fin 1 → k[X] //
      inftyVecVal (algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ x) < WithZero.exp 1 ∧
      inftyNegVecVal ((0 : Matrix (Fin 1) (Fin 1) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘ x)) < WithZero.exp (-1)} ≃
      Polynomial.degreeLT k 1 :=
    { toFun := fun x => ⟨x.val 0, by
        rw [Polynomial.mem_degreeLT, ← valuation_algebraMap_polynomial_lt_exp_iff]
        simpa only [Function.comp_apply, Nat.cast_one] using
          (Valuation.supVec_lt_iff (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)
            WithZero.exp_pos).mp x.property.1 0⟩
      invFun := fun p => ⟨fun _ => p.val,
        ⟨(Valuation.supVec_lt_iff (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)
            WithZero.exp_pos).mpr fun _ => by
          simpa only [Function.comp_apply, Nat.cast_one] using
            valuation_algebraMap_polynomial_lt_exp_iff.mpr (Polynomial.mem_degreeLT.mp p.property),
          by simp [WithZero.exp_pos]⟩⟩
      left_inv := fun x => Subtype.ext (funext fun i => by fin_cases i; rfl)
      right_inv := fun p => Subtype.ext rfl }
  rw [polyLatticeCount, Nat.card_congr heq, Nat.card_congr (Polynomial.degreeLTEquiv k 1).toEquiv,
    Nat.card_fun, Nat.card_fin, pow_one]

end Checks

end TauCeti
