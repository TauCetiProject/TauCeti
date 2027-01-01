/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Unitary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import Mathlib.Tactic.LinearCombination

/-!
# The unitary Lie algebra of a Hermitian form

Let `J` be a complex matrix, the Gram matrix of a Hermitian form. Its unitary Lie algebra
`𝔲(J)` is the real Lie subalgebra of `𝔤𝔩_n(ℂ)` of the matrices `X` with `Xᴴ * J = -(J * X)`,
the Lie algebra of the unitary group `Matrix.unitaryGroupOf J`. For `J = 1` it is the compact
unitary Lie algebra `TauCeti.unitaryLieAlgebra n`; the indefinite unitary Lie algebra
`TauCeti.indefiniteUnitaryLieAlgebra p q` is defined as the case of the indefinite diagonal
matrix.

For a Hermitian involution `J` (that is, `Jᴴ = J` and `J * J = 1`), the map
`X ↦ (X - J * Xᴴ * J) / 2` projects `𝔤𝔩_n(ℂ)` onto `𝔲(J)` along `i • 𝔲(J)`, and
`𝔤𝔩_n(ℂ) = 𝔲(J) ⊕ i • 𝔲(J)` is the complexification of `𝔲(J)`. Writing `X = Y₁ + i • Y₂` and
`Y = Z₁ + i • Z₂` along this splitting, the bracket `⁅X, Y⁆` splits as
`(⁅Y₁, Z₁⁆ - ⁅Y₂, Z₂⁆) + i • (⁅Y₁, Z₂⁆ + ⁅Y₂, Z₁⁆)`.

## Main definitions

* `Matrix.unitaryLieAlgebraOf J`: the real Lie algebra `𝔲(J)`.
* `TauCeti.unitaryLiePart`: the projection of a complex matrix onto `𝔲(J)`, for a Hermitian
  involution `J`.

## Main results

* `Matrix.unitaryGroupOf.innerAut_mem_unitaryLieAlgebraOf`: conjugation by `U(J)` preserves
  `𝔲(J)`.
* `Matrix.unitaryLieAlgebraOf_one`: `𝔲(1)` is the compact unitary Lie algebra.
* `Matrix.mem_unitaryLieAlgebraOf_iff'`: for `J * J = 1`, membership as `J * Xᴴ * J = -X`.
* `Matrix.mul_mem_skewAdjoint_iff_mem_unitaryLieAlgebraOf`: for Hermitian `J`, `X ∈ 𝔲(J)`
  exactly when `J * X` is skew-Hermitian.
* `Matrix.sub_mul_conjTranspose_mul_mem_unitaryLieAlgebraOf`: for a Hermitian involution `J`,
  `X - J * Xᴴ * J ∈ 𝔲(J)`.
* `TauCeti.eq_unitaryLiePart_add_I_smul`: the complexification splitting
  `X = Y₁ + i • Y₂`, with `Y₁ = unitaryLiePart X` and `Y₂ = unitaryLiePart (-i • X)`.
* `TauCeti.commute_unitaryLiePart`: the unitary part of a matrix commuting with `J` commutes with
  `J`.
* `TauCeti.lie_eq_unitaryLiePart`, `TauCeti.coe_unitaryLiePart_lie`,
  `TauCeti.coe_unitaryLiePart_neg_I_smul_lie`: the bracket along the splitting.

## Provenance

Adapted from `New.unitaryLie` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) and
`New.unitaryLiePart`, `New.eq_unitaryLiePart_add_I_smul`
(`src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), for a general
Gram matrix `J` in place of the source's sign matrices.
-/

public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

namespace Matrix

/-! ### The unitary Lie algebra of a Hermitian form -/

variable (J) in
/-- The **unitary Lie algebra** `𝔲(J)` of a Hermitian form with Gram matrix `J`: the real
Lie subalgebra of `𝔤𝔩_n(ℂ)` consisting of the matrices `X` with `Xᴴ * J = -(J * X)`. It is
the Lie algebra of the unitary group `Matrix.unitaryGroupOf J`. -/
def unitaryLieAlgebraOf : LieSubalgebra ℝ (Matrix n n ℂ) where
  carrier := {X | Xᴴ * J = -(J * X)}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, neg_add] at *
    rw [hX, hY]
  zero_mem' := by simp
  smul_mem' r X hX := by
    simp only [Set.mem_ofPred_eq, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul] at *
    rw [hX, smul_neg]
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    -- `hX` and `hY` with a right factor, to rewrite right-associated products.
    have hX' (A : Matrix n n ℂ) : Xᴴ * (J * A) = -(J * (X * A)) := by
      rw [← Matrix.mul_assoc, hX, Matrix.neg_mul, Matrix.mul_assoc]
    have hY' (A : Matrix n n ℂ) : Yᴴ * (J * A) = -(J * (Y * A)) := by
      rw [← Matrix.mul_assoc, hY, Matrix.neg_mul, Matrix.mul_assoc]
    simp only [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc, hX, hY, hX', hY', Matrix.mul_neg, neg_neg]
    abel

/-- Membership in `𝔲(J)` as the equation `Xᴴ * J = -(J * X)`. -/
@[simp]
theorem mem_unitaryLieAlgebraOf_iff {X : Matrix n n ℂ} :
    X ∈ unitaryLieAlgebraOf J ↔ Xᴴ * J = -(J * X) :=
  Iff.rfl

/-- For Hermitian `J`, a matrix `X` lies in `𝔲(J)` exactly when `J * X` is skew-Hermitian. -/
theorem mul_mem_skewAdjoint_iff_mem_unitaryLieAlgebraOf (hJ : Jᴴ = J) {X : Matrix n n ℂ} :
    J * X ∈ skewAdjoint (Matrix n n ℂ) ↔ X ∈ unitaryLieAlgebraOf J := by
  rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_mul, hJ,
    mem_unitaryLieAlgebraOf_iff]

/-- An element `X` of `𝔲(J)` satisfies `Xᴴ * J = -(J * X)`. -/
theorem conjTranspose_coe_unitaryLieAlgebraOf (X : unitaryLieAlgebraOf J) :
    (X : Matrix n n ℂ)ᴴ * J = -(J * (X : Matrix n n ℂ)) :=
  X.property

/-- For `J = 1`, the unitary Lie algebra `𝔲(1)` is the compact unitary Lie algebra. -/
theorem unitaryLieAlgebraOf_one :
    unitaryLieAlgebraOf (1 : Matrix n n ℂ) = TauCeti.unitaryLieAlgebra n := by
  ext X
  simp

/-- Membership in `𝔲(J)`, for `J * J = 1`, as the equation `J * Xᴴ * J = -X`. -/
theorem mem_unitaryLieAlgebraOf_iff' (hJJ : J * J = 1) {X : Matrix n n ℂ} :
    X ∈ unitaryLieAlgebraOf J ↔ J * Xᴴ * J = -X := by
  rw [mem_unitaryLieAlgebraOf_iff]
  constructor
  · intro h
    rw [Matrix.mul_assoc, h, Matrix.mul_neg, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  · intro h
    calc Xᴴ * J = J * (J * Xᴴ * J) := by
          rw [Matrix.mul_assoc J Xᴴ J, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
      _ = -(J * X) := by rw [h, Matrix.mul_neg]

/-- For a Hermitian involution `J`, the matrix `X - J * Xᴴ * J` lies in `𝔲(J)`. -/
theorem sub_mul_conjTranspose_mul_mem_unitaryLieAlgebraOf (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (X : Matrix n n ℂ) : X - J * Xᴴ * J ∈ unitaryLieAlgebraOf J := by
  rw [mem_unitaryLieAlgebraOf_iff' hJJ]
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hJ,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hJJ, Matrix.mul_one]
  simp only [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  abel

end Matrix

namespace TauCeti

/-! ### The unitary part of a matrix -/

/-- The **unitary part** of a complex matrix `X`: its projection
`(X - J * Xᴴ * J) / 2` onto `𝔲(J)` along `i • 𝔲(J)`, for a Hermitian involution `J`. -/
noncomputable def unitaryLiePart (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ) :
    unitaryLieAlgebraOf J :=
  ⟨(2⁻¹ : ℝ) • (X - J * Xᴴ * J),
    (unitaryLieAlgebraOf J).smul_mem _ (sub_mul_conjTranspose_mul_mem_unitaryLieAlgebraOf hJ hJJ X)⟩

/-- The matrix underlying the unitary part of `X` is `(X - J * Xᴴ * J) / 2`. -/
@[simp]
theorem coe_unitaryLiePart (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ) :
    (unitaryLiePart hJ hJJ X : Matrix n n ℂ) = (2⁻¹ : ℝ) • (X - J * Xᴴ * J) :=
  (rfl)

/-- The complexification splitting: every complex matrix is the sum of its unitary part
and `i` times the unitary part of `-i • X`. -/
theorem eq_unitaryLiePart_add_I_smul (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ) :
    X = unitaryLiePart hJ hJJ X +
      Complex.I • (unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ) := by
  rw [coe_unitaryLiePart, coe_unitaryLiePart, conjTranspose_smul]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, Matrix.mul_smul,
    Matrix.smul_mul]
  linear_combination (norm := module) Complex.I_mul_I • ((2⁻¹ : ℂ) • (X + J * Xᴴ * J))

/-- For a Hermitian involution `J`, the unitary part of a matrix commuting with `J` commutes
with `J`. -/
theorem commute_unitaryLiePart (hJ : Jᴴ = J) (hJJ : J * J = 1) {x : Matrix n n ℂ}
    (hx : Commute x J) : Commute (unitaryLiePart hJ hJJ x : Matrix n n ℂ) J := by
  have hxh : Commute xᴴ J := Commute.star_left (by rwa [star_eq_conjTranspose, hJ])
  rw [coe_unitaryLiePart]
  refine (hx.sub_left ?_).smul_left _
  -- `J * xᴴ * J = xᴴ * (J * J) = xᴴ`, which commutes with `J`.
  rwa [hxh.eq.symm, Matrix.mul_assoc, hJJ, Matrix.mul_one]

/-- The unitary part of an element of `𝔲(J)` is the element itself. -/
theorem coe_unitaryLiePart_of_mem (hJ : Jᴴ = J) (hJJ : J * J = 1) {X : Matrix n n ℂ}
    (hX : X ∈ unitaryLieAlgebraOf J) :
    (unitaryLiePart hJ hJJ X : Matrix n n ℂ) = X := by
  rw [coe_unitaryLiePart, (mem_unitaryLieAlgebraOf_iff' hJJ).1 hX]
  module

/-- The unitary part of `-i` times an element of `𝔲(J)` is zero. -/
theorem unitaryLiePart_neg_I_smul_of_mem (hJ : Jᴴ = J) (hJJ : J * J = 1) {X : Matrix n n ℂ}
    (hX : X ∈ unitaryLieAlgebraOf J) : unitaryLiePart hJ hJJ (-Complex.I • X) = 0 := by
  ext1
  rw [coe_unitaryLiePart, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    (mem_unitaryLieAlgebraOf_iff' hJJ).1 hX, Complex.star_def]
  simp

/-- The unitary part of a sum of matrices is the sum of the unitary parts. -/
theorem coe_unitaryLiePart_add (hJ : Jᴴ = J) (hJJ : J * J = 1) (X Y : Matrix n n ℂ) :
    (unitaryLiePart hJ hJJ (X + Y) : Matrix n n ℂ)
      = (unitaryLiePart hJ hJJ X : Matrix n n ℂ) + (unitaryLiePart hJ hJJ Y : Matrix n n ℂ) := by
  simp only [coe_unitaryLiePart, conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
  module

/-- The unitary part of `A + i • B` with `A, B ∈ 𝔲(J)` is `A`. -/
theorem coe_unitaryLiePart_add_I_smul_of_mem (hJ : Jᴴ = J) (hJJ : J * J = 1)
    {A B : Matrix n n ℂ} (hA : A ∈ unitaryLieAlgebraOf J) (hB : B ∈ unitaryLieAlgebraOf J) :
    (unitaryLiePart hJ hJJ (A + Complex.I • B) : Matrix n n ℂ) = A := by
  have h := unitaryLiePart_neg_I_smul_of_mem hJ hJJ ((unitaryLieAlgebraOf J).neg_mem hB)
  rw [smul_neg, neg_smul, neg_neg] at h
  rw [coe_unitaryLiePart_add, coe_unitaryLiePart_of_mem hJ hJJ hA, h,
    ZeroMemClass.coe_zero, add_zero]

/-- For an involution `J`, conjugating the conjugate transpose by `J` conjugates the trace. -/
theorem trace_mul_conjTranspose_mul {R : Type*} [CommSemiring R] [StarRing R]
    {J : Matrix n n R} (hJJ : J * J = 1) (X : Matrix n n R) :
    (J * Xᴴ * J).trace = star X.trace := by
  rw [Matrix.trace_mul_cycle, hJJ, Matrix.one_mul, Matrix.trace_conjTranspose]

/-- The Lie bracket of two matrices along the complexification splitting. With
`X = Y₁ + i • Y₂` and `Y = Z₁ + i • Z₂`, where `Y₁ = unitaryLiePart X`,
`Y₂ = unitaryLiePart (-i • X)`, `Z₁ = unitaryLiePart Y` and `Z₂ = unitaryLiePart (-i • Y)`, the
bracket `⁅X, Y⁆` is `⁅Y₁, Z₁⁆ - ⁅Y₂, Z₂⁆` plus `i` times `⁅Y₁, Z₂⁆ + ⁅Y₂, Z₁⁆`. -/
theorem lie_eq_unitaryLiePart (hJ : Jᴴ = J) (hJJ : J * J = 1) (X Y : Matrix n n ℂ) :
    ⁅X, Y⁆
      = (⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆
          - ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
              (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆)
        + Complex.I • (⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
              (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆
            + ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
                (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆) := by
  conv_lhs => rw [eq_unitaryLiePart_add_I_smul hJ hJJ X,
    eq_unitaryLiePart_add_I_smul hJ hJJ Y]
  simp only [add_lie, lie_add, smul_lie, lie_smul, smul_add, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul]
  abel

/-- The unitary part of a Lie bracket. With `Y₁ = unitaryLiePart X`,
`Y₂ = unitaryLiePart (-i • X)`, `Z₁ = unitaryLiePart Y` and `Z₂ = unitaryLiePart (-i • Y)`, so
that `X = Y₁ + i • Y₂` and `Y = Z₁ + i • Z₂`, the unitary part of `⁅X, Y⁆` is
`⁅Y₁, Z₁⁆ - ⁅Y₂, Z₂⁆`. -/
theorem coe_unitaryLiePart_lie (hJ : Jᴴ = J) (hJJ : J * J = 1) (X Y : Matrix n n ℂ) :
    (unitaryLiePart hJ hJJ ⁅X, Y⁆ : Matrix n n ℂ)
      = ⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
          (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆
        - ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆ := by
  rw [lie_eq_unitaryLiePart hJ hJJ X Y]
  generalize unitaryLiePart hJ hJJ X = Y₁, unitaryLiePart hJ hJJ (-Complex.I • X) = Y₂,
    unitaryLiePart hJ hJJ Y = Z₁, unitaryLiePart hJ hJJ (-Complex.I • Y) = Z₂
  exact_mod_cast coe_unitaryLiePart_add_I_smul_of_mem hJ hJJ (⁅Y₁, Z₁⁆ - ⁅Y₂, Z₂⁆).property
    (⁅Y₁, Z₂⁆ + ⁅Y₂, Z₁⁆).property

/-- The unitary part of `-i` times a Lie bracket. With `Y₁ = unitaryLiePart X`,
`Y₂ = unitaryLiePart (-i • X)`, `Z₁ = unitaryLiePart Y` and `Z₂ = unitaryLiePart (-i • Y)`, so
that `X = Y₁ + i • Y₂` and `Y = Z₁ + i • Z₂`, the unitary part of `-i • ⁅X, Y⁆` is
`⁅Y₁, Z₂⁆ + ⁅Y₂, Z₁⁆`. -/
theorem coe_unitaryLiePart_neg_I_smul_lie (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (X Y : Matrix n n ℂ) :
    (unitaryLiePart hJ hJJ (-Complex.I • ⁅X, Y⁆) : Matrix n n ℂ)
      = ⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
          (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆
        + ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆ := by
  rw [lie_eq_unitaryLiePart hJ hJJ X Y]
  generalize unitaryLiePart hJ hJJ X = Y₁, unitaryLiePart hJ hJJ (-Complex.I • X) = Y₂,
    unitaryLiePart hJ hJJ Y = Z₁, unitaryLiePart hJ hJJ (-Complex.I • Y) = Z₂
  rw [smul_add, Complex.neg_I_smul_I_smul, neg_smul, ← smul_neg, add_comm]
  exact_mod_cast coe_unitaryLiePart_add_I_smul_of_mem hJ hJJ (⁅Y₁, Z₂⁆ + ⁅Y₂, Z₁⁆).property
    (-(⁅Y₁, Z₁⁆ - ⁅Y₂, Z₂⁆)).property

end TauCeti

namespace Matrix

/-- Conjugation by the unitary group of a complex Gram matrix `J` preserves the unitary Lie
algebra `𝔲(J)`. -/
theorem unitaryGroupOf.innerAut_mem_unitaryLieAlgebraOf {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℂ} (g : Matrix.unitaryGroupOf J) {X : Matrix n n ℂ}
    (hX : X ∈ Matrix.unitaryLieAlgebraOf J) :
    GeneralLinearGroup.innerAut (g : GL n ℂ) X ∈ Matrix.unitaryLieAlgebraOf J := by
  let G : Matrix n n ℂ := ((g : GL n ℂ) : Matrix n n ℂ)
  let H : Matrix n n ℂ := (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ)
  have h1 : Gᴴ * J = J * H := by
    simpa only [star_eq_conjTranspose] using
      (mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf g.property).symm
  have h2 : Hᴴ * J = J * G := by
    simpa only [star_eq_conjTranspose, inv_inv] using
      (mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf
        ((Matrix.unitaryGroupOf J).inv_mem g.property)).symm
  rw [GeneralLinearGroup.innerAut_apply, Matrix.mem_unitaryLieAlgebraOf_iff]
  -- Express the goal through the abbreviations `G` and `H` for `g` and its inverse.
  change (G * X * H)ᴴ * J = -(J * (G * X * H))
  calc (G * X * H)ᴴ * J = Hᴴ * Xᴴ * (Gᴴ * J) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Hᴴ * (Xᴴ * J) * H := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = -(Hᴴ * J * X * H) := by
        rw [Matrix.mem_unitaryLieAlgebraOf_iff.mp hX]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(J * (G * X * H)) := by rw [h2]; simp only [Matrix.mul_assoc]

end Matrix
