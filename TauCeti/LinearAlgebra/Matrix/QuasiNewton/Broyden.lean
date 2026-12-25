/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Broyden's class and exact line searches on a quadratic

Broyden's class of inverse quasi-Newton updates interpolates between DFP and BFGS: with a
parameter `φ`, `broydenInvUpdate φ H s y = (1 - φ) • dfpInvUpdate H s y + φ • bfgsInvUpdate H s y`,
so that `φ = 0` is DFP and `φ = 1` is BFGS. If `sᵀ y ≠ 0` and `yᵀ H y ≠ 0`, every member
satisfies the inverse secant equation `H₊ y = s`, and every member keeps `H` symmetric. Every
member also keeps the inverse secant equation `H y' = s'` of an earlier pair with `sᵀ y' = 0` and
`yᵀ s' = 0`. If `yᵀ H y ≠ 0`, the member with parameter `φ` is the inverse DFP update plus
`φ (yᵀ H y) v wᵀ`, where `v = (sᵀ y)⁻¹ s - (yᵀ H y)⁻¹ H y` and `w = (sᵀ y)⁻¹ s - (yᵀ H y)⁻¹ Hᵀ y`;
for symmetric `H` the two vectors agree.

`quadraticStep A b φ (x, H)` is one step of the quasi-Newton method with exact line searches on
the quadratic `q x = xᵀ A x / 2 - bᵀ x`: with `g = A x - b`, `d = H g` and
`s = -((gᵀ d) / (dᵀ A d)) d`, it returns `(x + s, broydenInvUpdate φ H s (A s))`.
`quadraticSeq A b φ x₀ H₀` iterates it from `(x₀, H₀)` with the parameter `φ k` at step `k`. The
definitions are stated over any field `𝕜`. For symmetric positive definite `A` over `ℝ`, `g` is
the gradient of `q` at `x`, `s` is the step along `d` that minimizes `q` on that line, `A s` is
the change of the gradient, and `A⁻¹ b` is the minimizer of `q`. When `H g = 0`, in particular at
`x = A⁻¹ b`, the step and the gradient change are `0` and the pair does not move, since all
reciprocals of zero are zero.

## Main definitions

* `Matrix.broydenInvUpdate φ H s y`: the inverse update of Broyden's class with parameter `φ`.
* `Matrix.quadraticStep A b φ`: one step of the method with exact line search on the quadratic
  `xᵀ A x / 2 - bᵀ x`.
* `Matrix.quadraticSeq A b φ x₀ H₀`: the sequence of pairs `(x_k, H_k)` from `(x₀, H₀)`.

## Main results

* `Matrix.broydenInvUpdate_zero_left`, `Matrix.broydenInvUpdate_one_left`: the parameters `0` and
  `1` give the DFP and the BFGS inverse updates.
* `Matrix.broydenInvUpdate_mulVec`: the inverse secant equation `H₊ y = s`, for `sᵀ y ≠ 0` and
  `yᵀ H y ≠ 0`.
* `Matrix.broydenInvUpdate_mulVec_of_dotProduct_eq_zero`: the update keeps the inverse secant
  equation of an earlier pair `(s', y')` with `sᵀ y' = 0` and `yᵀ s' = 0`.
* `Matrix.broydenInvUpdate_eq_dfpInvUpdate_add`: the update is the inverse DFP update plus a
  multiple `φ (yᵀ H y) v wᵀ` of a rank-one matrix, with `w = v` for symmetric `H`.
* `Matrix.IsSymm.broydenInvUpdate`: the update of a symmetric matrix is symmetric.
* `Matrix.quadraticStep_def`: the step through `g`, `d` and `s`.
* `Matrix.quadraticSeq_eq_of_le_of_mulVec_eq_zero`: if `H_j (A x_j - b) = 0`, in particular if
  `A x_j = b`, the sequence is constant from step `j` on.
* `Matrix.add_mulVec_exactStep_dotProduct_eq_zero`: the gradient after an exact line-search step
  is orthogonal to the step.
* `Matrix.quadraticSeq_eq_of_mulVec_eq_zero`: if `H₀ (A x₀ - b) = 0`, in particular if
  `A x₀ = b`, the sequence is constant.

## References

* J. E. Dennis and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Review 19
  (1977), 46-89: the exact step (8.4) and Broyden's class (8.6), in the form (7.26) with (8.6)
  of a rank-one correction of DFP.
-/

public section

namespace Matrix

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

/-! ### Broyden's class -/

/-- The inverse update of Broyden's class with parameter `φ`:
`(1 - φ) • dfpInvUpdate H s y + φ • bfgsInvUpdate H s y`. -/
def broydenInvUpdate (φ : 𝕜) (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) : Matrix ι ι 𝕜 :=
  (1 - φ) • dfpInvUpdate H s y + φ • bfgsInvUpdate H s y

/-- The defining formula of `broydenInvUpdate`. -/
theorem broydenInvUpdate_def (φ : 𝕜) (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    broydenInvUpdate φ H s y = (1 - φ) • dfpInvUpdate H s y + φ • bfgsInvUpdate H s y := (rfl)

/-- The parameter `0` gives the DFP inverse update. -/
@[simp]
theorem broydenInvUpdate_zero_left (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    broydenInvUpdate 0 H s y = dfpInvUpdate H s y := by
  simp [broydenInvUpdate_def]

/-- The parameter `1` gives the BFGS inverse update. -/
@[simp]
theorem broydenInvUpdate_one_left (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    broydenInvUpdate 1 H s y = bfgsInvUpdate H s y := by
  simp [broydenInvUpdate_def]

/-- With the gradient change `y = 0` every update of Broyden's class returns `H`. -/
@[simp]
theorem broydenInvUpdate_zero (φ : 𝕜) (H : Matrix ι ι 𝕜) (s : ι → 𝕜) :
    broydenInvUpdate φ H s 0 = H := by
  rw [broydenInvUpdate_def, dfpInvUpdate_zero, bfgsInvUpdate_zero]
  exact Convex.combo_self (sub_add_cancel 1 φ) H

/-- The inverse secant equation for Broyden's class: if `sᵀ y ≠ 0` and `yᵀ H y ≠ 0`, then
`broydenInvUpdate φ H s y` sends `y` to `s`. -/
@[simp]
theorem broydenInvUpdate_mulVec (φ : 𝕜) (H : Matrix ι ι 𝕜) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0)
    (hyHy : y ⬝ᵥ (H *ᵥ y) ≠ 0) : broydenInvUpdate φ H s y *ᵥ y = s := by
  rw [broydenInvUpdate_def, add_mulVec, smul_mulVec, smul_mulVec]
  rw [dfpInvUpdate_mulVec H hsy hyHy, bfgsInvUpdate_mulVec H hsy]
  exact Convex.combo_self (sub_add_cancel 1 φ) s

/-- Every update of Broyden's class keeps the inverse secant equation of an earlier pair: if
`H y' = s'`, `sᵀ y' = 0` and `yᵀ s' = 0`, then `broydenInvUpdate φ H s y` also sends `y'` to
`s'`. -/
theorem broydenInvUpdate_mulVec_of_dotProduct_eq_zero (φ : 𝕜) (H : Matrix ι ι 𝕜)
    {s y s' y' : ι → 𝕜} (h : H *ᵥ y' = s') (hs : s ⬝ᵥ y' = 0) (hy : y ⬝ᵥ s' = 0) :
    broydenInvUpdate φ H s y *ᵥ y' = s' := by
  rw [broydenInvUpdate_def, add_mulVec, smul_mulVec, smul_mulVec,
    dfpInvUpdate_mulVec_of_dotProduct_eq_zero H h hs hy,
    bfgsInvUpdate_mulVec_of_dotProduct_eq_zero H h hs hy]
  exact Convex.combo_self (sub_add_cancel 1 φ) s'

/-- **Broyden's class as a rank-one correction of DFP.** If `yᵀ H y ≠ 0`, the update
of Broyden's class with parameter `φ` is the inverse DFP update plus `φ (yᵀ H y) v wᵀ`, where
`v = (sᵀ y)⁻¹ s - (yᵀ H y)⁻¹ H y` and `w = (sᵀ y)⁻¹ s - (yᵀ H y)⁻¹ Hᵀ y`. For symmetric `H`,
`w = v`. -/
theorem broydenInvUpdate_eq_dfpInvUpdate_add (φ : 𝕜) (H : Matrix ι ι 𝕜) (s : ι → 𝕜)
    {y : ι → 𝕜} (hyHy : y ⬝ᵥ (H *ᵥ y) ≠ 0) :
    broydenInvUpdate φ H s y = dfpInvUpdate H s y + (φ * (y ⬝ᵥ (H *ᵥ y))) •
      vecMulVec ((s ⬝ᵥ y)⁻¹ • s - (y ⬝ᵥ (H *ᵥ y))⁻¹ • (H *ᵥ y))
        ((s ⬝ᵥ y)⁻¹ • s - (y ⬝ᵥ (H *ᵥ y))⁻¹ • (y ᵥ* H)) := by
  -- Expand both updates into `H` plus rank-one terms in `s`, `H y` and `Hᵀ y`, then compare
  -- entries.
  rw [broydenInvUpdate_def, bfgsInvUpdate_def, dfpInvUpdate_def]
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul,
    mul_vecMulVec, smul_mulVec, vecMulVec_mulVec]
  ext i j
  simp only [smul_add, op_smul_eq_smul, smul_vecMulVec, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply,
    dotProduct_comm y s, ← dotProduct_mulVec]
  -- A factor `(sᵀ y) (sᵀ y)⁻¹` remains, which is `1` unless `sᵀ y = 0`.
  rcases eq_or_ne (s ⬝ᵥ y) 0 with h0 | h0
  · simp only [h0]
    field_simp
    ring
  · field_simp
    ring

/-- An update of Broyden's class of a symmetric matrix is symmetric. -/
theorem IsSymm.broydenInvUpdate {H : Matrix ι ι 𝕜} (hH : H.IsSymm) (φ : 𝕜) (s y : ι → 𝕜) :
    (H.broydenInvUpdate φ s y).IsSymm := by
  rw [broydenInvUpdate_def]
  exact ((hH.dfpInvUpdate s y).smul _).add ((hH.bfgsInvUpdate s y).smul _)

/-! ### Exact line searches on a quadratic -/

/-- One step on the quadratic `x ↦ xᵀ A x / 2 - bᵀ x` from the pair `(x, H)`: with
`g = A x - b`, `d = H g` and `s = -((gᵀ d) / (dᵀ A d)) d`, the new pair is
`(x + s, broydenInvUpdate φ H s (A s))`. For symmetric positive definite `A` over `ℝ`, `g` is the
gradient at `x` and `s` is the exact line-search step along `d`. -/
def quadraticStep (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (φ : 𝕜) (p : (ι → 𝕜) × Matrix ι ι 𝕜) :
    (ι → 𝕜) × Matrix ι ι 𝕜 :=
  let g := A *ᵥ p.1 - b
  let d := p.2 *ᵥ g
  let s := -((g ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • d
  (p.1 + s, broydenInvUpdate φ p.2 s (A *ᵥ s))

/-- The step through `g = A x - b`, `d = H g` and `s = -((gᵀ d) / (dᵀ A d)) d`. -/
theorem quadraticStep_def (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (φ : 𝕜) (p : (ι → 𝕜) × Matrix ι ι 𝕜)
    {g d s : ι → 𝕜} (hg : g = A *ᵥ p.1 - b) (hd : d = p.2 *ᵥ g)
    (hs : s = -((g ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • d) :
    quadraticStep A b φ p = (p.1 + s, broydenInvUpdate φ p.2 s (A *ᵥ s)) := by
  subst hg hd hs
  rfl

omit [DecidableEq ι] in
/-- **Orthogonality of the exact step.** For any matrix `A`, the gradient `g + A s` after the
exact line-search step `s = -((gᵀ d) / (dᵀ A d)) d` along `d`, from a point with gradient `g`, is
orthogonal to the step. If `dᵀ A d = 0`, the step is `0`. -/
theorem add_mulVec_exactStep_dotProduct_eq_zero {A : Matrix ι ι 𝕜} {g d s : ι → 𝕜}
    (hs : s = -((g ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • d) : (g + A *ᵥ s) ⬝ᵥ s = 0 := by
  subst hs
  simp only [mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (A *ᵥ d) d]
  rcases eq_or_ne (d ⬝ᵥ (A *ᵥ d)) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- If `H (A x - b) = 0`, in particular if `A x = b`, the step does not move the pair
`p = (x, H)`. -/
theorem quadraticStep_eq_self_of_mulVec_eq_zero {A : Matrix ι ι 𝕜} {b : ι → 𝕜} (φ : 𝕜)
    {p : (ι → 𝕜) × Matrix ι ι 𝕜} (hp : p.2 *ᵥ (A *ᵥ p.1 - b) = 0) :
    quadraticStep A b φ p = p := by
  rw [quadraticStep_def A b φ p rfl hp.symm rfl]
  simp

/-- The sequence of pairs `(x_k, H_k)` started at `(x₀, H₀)`, with parameter `φ k` at step
`k`. -/
def quadraticSeq (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (φ : ℕ → 𝕜) (x₀ : ι → 𝕜) (H₀ : Matrix ι ι 𝕜) :
    ℕ → (ι → 𝕜) × Matrix ι ι 𝕜
  | 0 => (x₀, H₀)
  | k + 1 => quadraticStep A b (φ k) (quadraticSeq A b φ x₀ H₀ k)

/-- The sequence starts at `(x₀, H₀)`. -/
@[simp]
theorem quadraticSeq_zero (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (φ : ℕ → 𝕜) (x₀ : ι → 𝕜)
    (H₀ : Matrix ι ι 𝕜) : quadraticSeq A b φ x₀ H₀ 0 = (x₀, H₀) := (rfl)

/-- Step `k + 1` of the sequence is `quadraticStep` with the parameter `φ k`. -/
theorem quadraticSeq_succ (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (φ : ℕ → 𝕜) (x₀ : ι → 𝕜)
    (H₀ : Matrix ι ι 𝕜) (k : ℕ) :
    quadraticSeq A b φ x₀ H₀ (k + 1) = quadraticStep A b (φ k) (quadraticSeq A b φ x₀ H₀ k) :=
  (rfl)

/-- If `H_j (A x_j - b) = 0`, in particular if `A x_j = b`, the sequence is constant from step `j`
on. -/
theorem quadraticSeq_eq_of_le_of_mulVec_eq_zero {A : Matrix ι ι 𝕜} {b : ι → 𝕜} (φ : ℕ → 𝕜)
    {x₀ : ι → 𝕜} {H₀ : Matrix ι ι 𝕜} {j k : ℕ} (hjk : j ≤ k)
    (hj : (quadraticSeq A b φ x₀ H₀ j).2 *ᵥ (A *ᵥ (quadraticSeq A b φ x₀ H₀ j).1 - b) = 0) :
    quadraticSeq A b φ x₀ H₀ k = quadraticSeq A b φ x₀ H₀ j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [quadraticSeq_succ, ih, quadraticStep_eq_self_of_mulVec_eq_zero _ hj]

/-- If `H₀ (A x₀ - b) = 0`, in particular if `A x₀ = b`, the sequence is constant. -/
theorem quadraticSeq_eq_of_mulVec_eq_zero {A : Matrix ι ι 𝕜} {b : ι → 𝕜} (φ : ℕ → 𝕜)
    {x₀ : ι → 𝕜} {H₀ : Matrix ι ι 𝕜} (h₀ : H₀ *ᵥ (A *ᵥ x₀ - b) = 0) (k : ℕ) :
    quadraticSeq A b φ x₀ H₀ k = (x₀, H₀) := by
  rw [quadraticSeq_eq_of_le_of_mulVec_eq_zero φ k.zero_le (by simpa using h₀), quadraticSeq_zero]

end Matrix
