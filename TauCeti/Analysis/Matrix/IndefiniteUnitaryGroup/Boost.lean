/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.Normed.Algebra.Exponential.Tripotent

/-!
# Boosts and the Cartan decomposition of `U(1, q)`

Over `ℝ` or `ℂ` (any `RCLike` field `𝕜`), the **boost** of parameter `u : EuclideanSpace 𝕜 q` is
the positive definite element

`boost u = [[c, uᴴ], [u, 1 + (1 + c)⁻¹ u uᴴ]]`, `c = √(1 + ‖u‖²)`,

of `U(1, q)`. It moves the centre of the unit ball to `c⁻¹ • u`, so
`w ↦ boost ((1 - ‖w‖²)^(-1/2) • w)` is a continuous section of the orbit map `g ↦ g · 0` on the
open ball. With
`γ = (1 - ‖w‖²)^(-1/2)` this is the matrix `[[γ, γ wᴴ], [γ w, 1 + (γ - 1) w wᴴ / ‖w‖²]]`; the
coefficient `(1 + γ)⁻¹ γ² = (γ - 1) / ‖w‖²` used here makes sense at `w = 0` too.

For a unit vector `v`, the boosts of parameters `sinh t • v` are the one-parameter group
`exp (t Y_v)`, `Y_v = [[0, vᴴ], [v, 0]]`, with matrices
`[[cosh t, sinh t vᴴ], [sinh t v, 1 + (cosh t - 1) v vᴴ]]`, and they move the origin to
`tanh t • v`. Since `U(1) × U(q)` is the stabilizer of the origin and permutes the unit vectors
transitively, every element of `U(1, q)` is a product `k₁ * exp (t Y_v) * k₂` with
`k₁, k₂ ∈ U(1) × U(q)` and `t ≥ 0`.

## Main definitions

* `TauCeti.Matrix.indefiniteUnitaryGroup.boost`: the boost of parameter `u`.
* `TauCeti.Matrix.indefiniteUnitaryGroup.boostGenerator`: the matrix `Y_v`.

## Main results

* `TauCeti.Matrix.indefiniteUnitaryGroup.ballMap_boost_smul_zero`: the section of the orbit map.
* `TauCeti.Matrix.indefiniteUnitaryGroup.val_boost_sinh_smul`: the boost of parameter
  `sinh t • v` is `exp (t Y_v)`.
* `TauCeti.Matrix.indefiniteUnitaryGroup.fromBlocksHom_mul_boost_mul_inv`: conjugation of boosts
  by `U(1) × U(q)`.
* `TauCeti.Matrix.indefiniteUnitaryGroup.exists_eq_fromBlocksHom_mul_boost_mul`: the Cartan
  decomposition.
* `TauCeti.Matrix.indefiniteUnitaryGroup.norm_ballMap_zero_eq_tanh_abs`: its parameter satisfies
  `tanh |t| = ‖g · 0‖`.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open LieAlgebra.Orthogonal Matrix Metric Set
open Matrix.GeneralLinearGroup

namespace TauCeti.Matrix.indefiniteUnitaryGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]

/-! ### The matrix of a boost -/

omit [DecidableEq q] in
/-- The product of a row `uᴴ` and a column `w` is the inner product. -/
private theorem conjTranspose_replicateCol_mul (u w : EuclideanSpace 𝕜 q) :
    (replicateCol (Fin 1) u.ofLp)ᴴ * replicateCol (Fin 1) w.ofLp =
      (inner 𝕜 u w : 𝕜) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
  ext i j
  rw [Subsingleton.elim i j]
  simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- The matrix `[[c, uᴴ], [u, 1 + (1 + c)⁻¹ u uᴴ]]`, where `c = √(1 + ‖u‖²)`. -/
private noncomputable def boostMatrix (u : EuclideanSpace 𝕜 q) :
    Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜 :=
  fromBlocks ((√(1 + ‖u‖ ^ 2) : 𝕜) • 1) (replicateCol (Fin 1) u.ofLp)ᴴ
    (replicateCol (Fin 1) u.ofLp)
    (1 + ((1 + √(1 + ‖u‖ ^ 2) : ℝ)⁻¹ : 𝕜) •
      (replicateCol (Fin 1) u.ofLp * (replicateCol (Fin 1) u.ofLp)ᴴ))

private theorem star_boostMatrix (u : EuclideanSpace 𝕜 q) :
    star (boostMatrix u) = boostMatrix u := by
  simp [boostMatrix, star_eq_conjTranspose, fromBlocks_conjTranspose]

private theorem boostMatrix_mul_boostMatrix_neg (u : EuclideanSpace 𝕜 q) :
    boostMatrix u * boostMatrix (-u) = 1 := by
  set c : ℝ := √(1 + ‖u‖ ^ 2) with hc
  have hc1 : 0 < 1 + c := by positivity
  have hc2 : c ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  set U : Matrix q (Fin 1) 𝕜 := replicateCol (Fin 1) u.ofLp with hU
  have hneg : replicateCol (Fin 1) (-u).ofLp = -U := by ext; simp [hU]
  have hUU : Uᴴ * U = ((c ^ 2 - 1 : ℝ) : 𝕜) • 1 := by
    rw [hU, conjTranspose_replicateCol_mul, inner_self_eq_norm_sq_to_K, hc2]
    simp
  have hUUU : U * Uᴴ * U = ((c ^ 2 - 1 : ℝ) : 𝕜) • U := by
    rw [Matrix.mul_assoc, hUU, Matrix.mul_smul, Matrix.mul_one]
  have hUUU' : Uᴴ * (U * Uᴴ) = ((c ^ 2 - 1 : ℝ) : 𝕜) • Uᴴ := by
    rw [← Matrix.mul_assoc, hUU, Matrix.smul_mul, Matrix.one_mul]
  have hk : ((1 + c : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hc1.ne'
  rw [boostMatrix, boostMatrix, norm_neg, ← hc, hneg, ← hU, fromBlocks_multiply, ← fromBlocks_one]
  simp only [conjTranspose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hUU, hUUU,
    hUUU', smul_smul]
  have hcr : ((c ^ 2 - 1 : ℝ) : 𝕜) = ((1 + c : ℝ) : 𝕜) * ((c - 1 : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_mul]
    ring_nf
  congr 1
  · push_cast
    module
  · rw [hcr, inv_mul_cancel_left₀ hk]
    push_cast
    module
  · rw [hcr, inv_mul_cancel_left₀ hk]
    push_cast
    module
  · rw [← Matrix.mul_assoc, hUUU, Matrix.smul_mul, smul_smul, hcr]
    have hk' : (1 : 𝕜) + (c : 𝕜) ≠ 0 := by exact_mod_cast hk
    push_cast
    match_scalars <;> field_simp; ring

private theorem indefiniteDiagonal_mul_boostMatrix_mul (u : EuclideanSpace 𝕜 q) :
    indefiniteDiagonal (Fin 1) q 𝕜 * boostMatrix u * indefiniteDiagonal (Fin 1) q 𝕜 =
      boostMatrix (-u) := by
  have hneg : replicateCol (Fin 1) (-u).ofLp = -replicateCol (Fin 1) u.ofLp := by ext; simp
  rw [boostMatrix, boostMatrix, norm_neg, hneg, indefiniteDiagonal_eq_fromBlocks,
    fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- **The boost** of parameter `u`: the element
`[[c, uᴴ], [u, 1 + (1 + c)⁻¹ u uᴴ]]`, `c = √(1 + ‖u‖²)`, of `U(1, q)`. -/
noncomputable def boost (u : EuclideanSpace 𝕜 q) : indefiniteUnitaryGroup (Fin 1) q 𝕜 :=
  ⟨⟨boostMatrix u, boostMatrix (-u), boostMatrix_mul_boostMatrix_neg u, by
      simpa using boostMatrix_mul_boostMatrix_neg (-u)⟩, by
    have hJ : indefiniteDiagonal (Fin 1) q 𝕜 * indefiniteDiagonal (Fin 1) q 𝕜 = 1 := by
      rw [indefiniteDiagonal_eq_fromBlocks, fromBlocks_multiply]
      simp
    have h : boostMatrix u * indefiniteDiagonal (Fin 1) q 𝕜 =
        indefiniteDiagonal (Fin 1) q 𝕜 * boostMatrix (-u) := by
      rw [← indefiniteDiagonal_mul_boostMatrix_mul u, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ,
        Matrix.one_mul]
    have h' := boostMatrix_mul_boostMatrix_neg (-u)
    rw [neg_neg] at h'
    rw [mem_unitaryGroupOf_iff, Units.val_mk, star_boostMatrix, h, Matrix.mul_assoc, h',
      Matrix.mul_one]⟩

/-- The matrix of a boost. -/
theorem val_boost (u : EuclideanSpace 𝕜 q) :
    ((boost u : GL (Fin 1 ⊕ q) 𝕜) : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) =
      fromBlocks ((√(1 + ‖u‖ ^ 2) : 𝕜) • 1) (replicateCol (Fin 1) u.ofLp)ᴴ
        (replicateCol (Fin 1) u.ofLp)
        (1 + ((1 + √(1 + ‖u‖ ^ 2) : ℝ)⁻¹ : 𝕜) •
          (replicateCol (Fin 1) u.ofLp * (replicateCol (Fin 1) u.ofLp)ᴴ)) :=
  (rfl)

/-- The boost of parameter `-u` is the inverse of the boost of parameter `u`. -/
@[simp]
theorem boost_neg (u : EuclideanSpace 𝕜 q) : boost (-u) = (boost u)⁻¹ := by
  refine unitaryGroupOf.ext ?_
  rw [Subgroup.coe_inv]
  rfl

/-- The boost of parameter `0` is the identity. -/
@[simp]
theorem boost_zero : boost (0 : EuclideanSpace 𝕜 q) = 1 := by
  refine unitaryGroupOf.ext ?_
  have h : replicateCol (Fin 1) (0 : EuclideanSpace 𝕜 q).ofLp = 0 := by ext; simp
  rw [val_boost, h]
  simp

/-- A boost depends continuously on its parameter. -/
@[fun_prop, continuity]
theorem continuous_boost : Continuous (boost : EuclideanSpace 𝕜 q → _) := by
  rw [(unitaryGroupOf.isClosedEmbedding_val isUnit_indefiniteDiagonal).isEmbedding.continuous_iff]
  have h : Continuous fun u : EuclideanSpace 𝕜 q ↦ replicateCol (Fin 1) u.ofLp :=
    (PiLp.continuous_ofLp 2 _).matrix_replicateCol
  have hc : Continuous fun u : EuclideanSpace 𝕜 q ↦ √(1 + ‖u‖ ^ 2) := by fun_prop
  refine Continuous.congr (f := boostMatrix) ?_ fun u ↦ rfl
  have hk : Continuous fun u : EuclideanSpace 𝕜 q ↦ (((1 + √(1 + ‖u‖ ^ 2) : ℝ) : 𝕜))⁻¹ :=
    (RCLike.continuous_ofReal.comp (continuous_const.add hc)).inv₀ fun u ↦
      RCLike.ofReal_ne_zero.2 (show 1 + √(1 + ‖u‖ ^ 2) ≠ 0 by positivity)
  have hc' : Continuous fun u : EuclideanSpace 𝕜 q ↦ ((√(1 + ‖u‖ ^ 2) : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp hc
  exact Continuous.matrix_fromBlocks (hc'.smul continuous_const)
    h.matrix_conjTranspose h
    (continuous_const.add (hk.smul (h.matrix_mul h.matrix_conjTranspose)))

/-- The denominator of a boost at the origin. -/
private theorem ballMapDenom_boost_zero (u : EuclideanSpace 𝕜 q) :
    ballMapDenom (boost u : GL (Fin 1 ⊕ q) 𝕜) 0 = (√(1 + ‖u‖ ^ 2) : 𝕜) := by
  rw [ballMapDenom_zero, val_boost, fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]

/-- **The boost of parameter `u` moves the origin** to `(1 + ‖u‖²)^(-1/2) • u`. -/
@[simp]
theorem ballMap_boost_zero (u : EuclideanSpace 𝕜 q) :
    ballMap (boost u : GL (Fin 1 ⊕ q) 𝕜) 0 = ((√(1 + ‖u‖ ^ 2))⁻¹ : 𝕜) • u := by
  ext i
  rw [ballMap_zero_apply, ← ballMapDenom_zero, ballMapDenom_boost_zero, val_boost,
    fromBlocks_apply₂₁, replicateCol_apply, div_eq_inv_mul, PiLp.smul_apply, smul_eq_mul]

/-- **The section of the orbit map** `g ↦ g · 0` of `U(1, q)` on the open unit ball: the boost of
parameter `(1 - ‖w‖²)^(-1/2) • w` moves the origin to `w`. -/
theorem ballMap_boost_smul_zero {w : EuclideanSpace 𝕜 q} (hw : ‖w‖ < 1) :
    ballMap (boost (((√(1 - ‖w‖ ^ 2))⁻¹ : 𝕜) • w) : GL (Fin 1 ⊕ q) 𝕜) 0 = w := by
  have h : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h1 : 1 + ‖((√(1 - ‖w‖ ^ 2))⁻¹ : 𝕜) • w‖ ^ 2 = (1 - ‖w‖ ^ 2)⁻¹ := by
    rw [norm_smul, mul_pow, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  have h2 : (√(1 - ‖w‖ ^ 2) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (Real.sqrt_pos.2 h).ne'
  rw [ballMap_boost_zero, h1, smul_smul, Real.sqrt_inv, RCLike.ofReal_inv, inv_inv,
    mul_inv_cancel₀ h2, one_smul]

/-! ### Conjugation by the stabilizer of the origin -/

/-- The stabilizer of the origin acts by norm-preserving maps. -/
private theorem norm_ballMap_fromBlocksHom (x : unitaryGroup (Fin 1) 𝕜 × unitaryGroup q 𝕜)
    (w : EuclideanSpace 𝕜 q) :
    ‖ballMap (fromBlocksHom (Fin 1) q 𝕜 x : GL (Fin 1 ⊕ q) 𝕜) w‖ = ‖w‖ := by
  have hd : ‖ballMapDenom (fromBlocksHom (Fin 1) q 𝕜 x : GL (Fin 1 ⊕ q) 𝕜) w‖ = 1 := by
    have h : star ((x.1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0) *
        (x.1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun (UnitaryGroup.star_mul_self x.1) 0) 0
    have h' : ‖(x.1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0‖ = 1 := by
      have h2 := congrArg norm h
      rw [norm_mul, norm_star, norm_one, ← sq] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    simpa [ballMapDenom_def, mulVec, dotProduct, Fintype.sum_sum_type] using h'
  have h := one_sub_norm_ballMap_sq (fromBlocksHom (Fin 1) q 𝕜 x).property
    (norm_ne_zero_iff.1 (hd.trans_ne one_ne_zero))
  rw [hd, one_pow, div_one, sub_right_inj] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- **Conjugation by `diag(a, A)`** carries the boost of parameter `u` to the boost of parameter
`a⁻¹ A u`. -/
theorem fromBlocksHom_mul_boost_mul_inv (x : unitaryGroup (Fin 1) 𝕜 × unitaryGroup q 𝕜)
    (u : EuclideanSpace 𝕜 q) :
    fromBlocksHom (Fin 1) q 𝕜 x * boost u * (fromBlocksHom (Fin 1) q 𝕜 x)⁻¹ =
      boost (ballMap (fromBlocksHom (Fin 1) q 𝕜 x : GL (Fin 1 ⊕ q) 𝕜) u) := by
  obtain ⟨a, A⟩ := x
  have hA : (A : Matrix q q 𝕜)ᴴ * (A : Matrix q q 𝕜) = 1 := UnitaryGroup.star_mul_self A
  have ha : (a : Matrix (Fin 1) (Fin 1) 𝕜)ᴴ * (a : Matrix (Fin 1) (Fin 1) 𝕜) = 1 :=
    UnitaryGroup.star_mul_self a
  have hU : replicateCol (Fin 1) (ballMap (fromBlocksHom (Fin 1) q 𝕜 (a, A) :
      GL (Fin 1 ⊕ q) 𝕜) u).ofLp = (A : Matrix q q 𝕜) * replicateCol (Fin 1) u.ofLp *
        (a : Matrix (Fin 1) (Fin 1) 𝕜)ᴴ := by
    have ha' : ((a : Matrix (Fin 1) (Fin 1) 𝕜) 0 0)⁻¹ =
        star ((a : Matrix (Fin 1) (Fin 1) 𝕜) 0 0) := by
      refine inv_eq_of_mul_eq_one_left ?_
      simpa [Matrix.mul_apply] using congrFun (congrFun ha 0) 0
    ext i j
    rw [Fin.fin_one_eq_zero j, ballMap_fromBlocksHom, ha']
    simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [mul_inv_eq_iff_eq_mul]
  refine unitaryGroupOf.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, val_boost, val_boost,
    norm_ballMap_fromBlocksHom, hU, val_fromBlocksHom, fromBlocks_multiply, fromBlocks_multiply]
  generalize replicateCol (Fin 1) u.ofLp = U
  have ha₂ (X : Matrix (Fin 1) q 𝕜) :
      (a : Matrix (Fin 1) (Fin 1) 𝕜)ᴴ * ((a : Matrix (Fin 1) (Fin 1) 𝕜) * X) = X := by
    rw [← Matrix.mul_assoc, ha, Matrix.one_mul]
  simp [Matrix.mul_assoc, hA, ha, ha₂, Matrix.mul_add, Matrix.add_mul]

/-- **An element of the stabilizer of the origin reverses all boosts**: `diag(1, -1)` conjugates
the boost of parameter `u` to its inverse. -/
theorem fromBlocksHom_one_neg_one_mul_boost_mul_inv (u : EuclideanSpace 𝕜 q) :
    fromBlocksHom (Fin 1) q 𝕜 (1, -1) * boost u * (fromBlocksHom (Fin 1) q 𝕜 (1, -1))⁻¹ =
      (boost u)⁻¹ := by
  rw [fromBlocksHom_mul_boost_mul_inv, ← boost_neg, ballMap_fromBlocksHom]
  congr 1
  ext i
  simp [Unitary.coe_neg, neg_mulVec]

/-! ### One-parameter groups -/

/-- The matrix `Y_v = [[0, vᴴ], [v, 0]]`. -/
def boostGenerator (v : EuclideanSpace 𝕜 q) : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜 :=
  fromBlocks 0 (replicateCol (Fin 1) v.ofLp)ᴴ (replicateCol (Fin 1) v.ofLp) 0

omit [Fintype q] [DecidableEq q] in
/-- The matrix `Y_v` in block form. -/
theorem boostGenerator_def (v : EuclideanSpace 𝕜 q) :
    boostGenerator v =
      fromBlocks 0 (replicateCol (Fin 1) v.ofLp)ᴴ (replicateCol (Fin 1) v.ofLp) 0 :=
  (rfl)

omit [DecidableEq q] in
private theorem sqrt_one_add_norm_sinh_smul_sq {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1) (t : ℝ) :
    √(1 + ‖(Real.sinh t : 𝕜) • v‖ ^ 2) = Real.cosh t := by
  rw [norm_smul, hv, mul_one, RCLike.norm_ofReal, sq_abs, add_comm, ← Real.cosh_sq,
    Real.sqrt_sq (Real.cosh_pos t).le]

/-- The matrix of the boost of parameter `sinh t • v`, for a unit vector `v`. -/
theorem val_boost_sinh_smul_eq_fromBlocks {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1) (t : ℝ) :
    ((boost ((Real.sinh t : 𝕜) • v) : GL (Fin 1 ⊕ q) 𝕜) : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) =
      fromBlocks ((Real.cosh t : 𝕜) • 1) ((Real.sinh t : 𝕜) • (replicateCol (Fin 1) v.ofLp)ᴴ)
        ((Real.sinh t : 𝕜) • replicateCol (Fin 1) v.ofLp)
        (1 + ((Real.cosh t : 𝕜) - 1) •
          (replicateCol (Fin 1) v.ofLp * (replicateCol (Fin 1) v.ofLp)ᴴ)) := by
  have hc : (1 : 𝕜) + (Real.cosh t : 𝕜) ≠ 0 := by
    exact_mod_cast (by positivity : 1 + Real.cosh t ≠ 0)
  have hs : (1 + (Real.cosh t : 𝕜))⁻¹ * ((Real.sinh t : 𝕜) * (Real.sinh t : 𝕜)) =
      (Real.cosh t : 𝕜) - 1 := by
    rw [inv_mul_eq_iff_eq_mul₀ hc]
    have := Real.cosh_sq t
    norm_cast
    linarith
  have hUt : replicateCol (Fin 1) ((Real.sinh t : 𝕜) • v).ofLp =
      (Real.sinh t : 𝕜) • replicateCol (Fin 1) v.ofLp := rfl
  rw [val_boost, sqrt_one_add_norm_sinh_smul_sq hv, hUt, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_add,
    RCLike.ofReal_one, mul_assoc, hs]

/-- **The boosts along a unit vector are a one-parameter group**: for `‖v‖ = 1`, the boost of
parameter `sinh t • v` is `exp (t Y_v)`, where `Y_v = [[0, vᴴ], [v, 0]]`. -/
theorem val_boost_sinh_smul {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1) (t : ℝ) :
    ((boost ((Real.sinh t : 𝕜) • v) : GL (Fin 1 ⊕ q) 𝕜) : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) =
      NormedSpace.exp ((t : 𝕜) • boostGenerator v) := by
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℝ (Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) := .restrictScalars ℝ 𝕜 _
  have hVV : (replicateCol (Fin 1) v.ofLp)ᴴ * replicateCol (Fin 1) v.ofLp = 1 := by
    rw [conjTranspose_replicateCol_mul, inner_self_eq_norm_sq_to_K, hv]
    simp
  have hY : boostGenerator v * boostGenerator v * boostGenerator v = boostGenerator v := by
    rw [boostGenerator, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc, hVV,
      Matrix.mul_one, Matrix.one_mul]
  have hexp : NormedSpace.exp ((t : 𝕜) • boostGenerator v) =
      1 + (Real.sinh t : 𝕜) • boostGenerator v +
        ((Real.cosh t - 1 : ℝ) : 𝕜) • (boostGenerator v * boostGenerator v) :=
    NormedSpace.exp_smul_of_mul_mul_self_eq_self hY t
  rw [hexp, val_boost_sinh_smul_eq_fromBlocks hv, boostGenerator, fromBlocks_multiply, hVV,
    ← fromBlocks_one, fromBlocks_smul, fromBlocks_smul, fromBlocks_add, fromBlocks_add]
  congr 1
  · push_cast
    simp only [Matrix.mul_zero, zero_add, smul_zero]
    module
  all_goals simp

/-- For a unit vector `v`, the boosts of parameters `sinh t • v` compose by addition of `t`. -/
theorem boost_sinh_add_smul {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1) (s t : ℝ) :
    boost ((Real.sinh (s + t) : 𝕜) • v) =
      boost ((Real.sinh s : 𝕜) • v) * boost ((Real.sinh t : 𝕜) • v) := by
  refine unitaryGroupOf.ext ?_
  rw [Subgroup.coe_mul, Units.val_mul, val_boost_sinh_smul hv, val_boost_sinh_smul hv,
    val_boost_sinh_smul hv, RCLike.ofReal_add, add_smul,
    Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)]

/-- For a unit vector `v`, the boost of parameter `sinh t • v` moves the origin to `tanh t • v`. -/
theorem ballMap_boost_sinh_smul_zero {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1) (t : ℝ) :
    ballMap (boost ((Real.sinh t : 𝕜) • v) : GL (Fin 1 ⊕ q) 𝕜) 0 = (Real.tanh t : 𝕜) • v := by
  rw [ballMap_boost_zero, sqrt_one_add_norm_sinh_smul_sq hv, smul_smul, Real.tanh_eq_sinh_div_cosh,
    RCLike.ofReal_div, div_eq_inv_mul]

/-! ### The Cartan decomposition -/

/-- **The Cartan decomposition of `U(1, q)` on the ball.** Let `v` be a unit vector. Every
`g ∈ U(1, q)` is a product `k₁ * exp (t Y_v) * k₂` with `k₁, k₂ ∈ U(1) × U(q)` and `t ≥ 0`, where
`exp (t Y_v)` is the boost of parameter `sinh t • v`. -/
theorem exists_eq_fromBlocksHom_mul_boost_mul {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1)
    (g : indefiniteUnitaryGroup (Fin 1) q 𝕜) :
    ∃ (k₁ k₂ : unitaryGroup (Fin 1) 𝕜 × unitaryGroup q 𝕜) (t : ℝ), 0 ≤ t ∧
      g = fromBlocksHom (Fin 1) q 𝕜 k₁ * boost ((Real.sinh t : 𝕜) • v) *
        fromBlocksHom (Fin 1) q 𝕜 k₂ := by
  set w := ballMap (g : GL (Fin 1 ⊕ q) 𝕜) 0 with hw
  have hw1 : ‖w‖ < 1 := (norm_ballMap_lt_one_iff g.property
    (ballMapDenom_ne_zero g.property (by simp))).2 (by simp)
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq 𝕜
    (v := (‖w‖ : 𝕜) • v) (w := w) (by simp [norm_smul, hv])
  obtain ⟨g₁, hg₁⟩ := exists_ballMap_eq_linearIsometryEquiv L
  obtain ⟨k₁, rfl⟩ := ballMap_zero_eq_zero_iff.1 ((congrFun hg₁ 0).trans (map_zero L))
  have htanh : Real.tanh (Real.artanh ‖w‖) = ‖w‖ :=
    Real.tanh_artanh ⟨by linarith [norm_nonneg w], hw1⟩
  set b := fromBlocksHom (Fin 1) q 𝕜 k₁ * boost ((Real.sinh (Real.artanh ‖w‖) : 𝕜) • v) with hb
  have hb0 : ballMap (b : GL (Fin 1 ⊕ q) 𝕜) 0 = w := by
    rw [hb, Subgroup.coe_mul, ballMap_mul_of_mem (boost _).property (by simp),
      ballMap_boost_sinh_smul_zero hv, htanh, hg₁, hL]
  obtain ⟨k₂, hk₂⟩ := (ballMap_zero_eq_zero_iff (g := b⁻¹ * g)).1 (by
    rw [Subgroup.coe_mul, ballMap_mul_of_mem g.property (by simp), ← hw, ← hb0, Subgroup.coe_inv,
      ballMap_inv_ballMap_of_mem b.property (by simp)])
  exact ⟨k₁, k₂, Real.artanh ‖w‖, Real.artanh_nonneg (norm_nonneg w), by
    rw [hk₂, ← hb, mul_inv_cancel_left]⟩

/-- **The parameter of the Cartan decomposition** is determined by the image of the origin: if
`g = k₁ * exp (t Y_v) * k₂` with `k₁, k₂ ∈ U(1) × U(q)`, then `tanh |t| = ‖g · 0‖`. -/
theorem norm_ballMap_zero_eq_tanh_abs {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1)
    {g : indefiniteUnitaryGroup (Fin 1) q 𝕜} {k₁ k₂ : unitaryGroup (Fin 1) 𝕜 × unitaryGroup q 𝕜}
    {t : ℝ} (hg : g = fromBlocksHom (Fin 1) q 𝕜 k₁ * boost ((Real.sinh t : 𝕜) • v) *
      fromBlocksHom (Fin 1) q 𝕜 k₂) :
    ‖ballMap (g : GL (Fin 1 ⊕ q) 𝕜) 0‖ = Real.tanh |t| := by
  have hk₂ : ballMap (fromBlocksHom (Fin 1) q 𝕜 k₂ : GL (Fin 1 ⊕ q) 𝕜) 0 = 0 :=
    ballMap_zero_eq_zero_iff.2 ⟨k₂, rfl⟩
  rw [hg, Subgroup.coe_mul, ballMap_mul_of_mem (fromBlocksHom (Fin 1) q 𝕜 k₂).property (by simp),
    hk₂, Subgroup.coe_mul, ballMap_mul_of_mem (boost _).property (by simp),
    norm_ballMap_fromBlocksHom, ballMap_boost_sinh_smul_zero hv, norm_smul, hv, mul_one,
    RCLike.norm_ofReal]
  rcases abs_cases t with ⟨h, h0⟩ | ⟨h, h0⟩
  · rw [h, abs_of_nonneg (Real.tanh_eq_sinh_div_cosh t ▸
      div_nonneg (Real.sinh_nonneg_iff.2 h0) (Real.cosh_pos t).le)]
  · rw [h, Real.tanh_neg, abs_of_nonpos (Real.tanh_eq_sinh_div_cosh t ▸
      div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.2 h0.le) (Real.cosh_pos t).le)]

end TauCeti.Matrix.indefiniteUnitaryGroup
