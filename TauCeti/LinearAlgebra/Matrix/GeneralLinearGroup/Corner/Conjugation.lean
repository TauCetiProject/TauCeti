/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Permutation
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Conjugation of the corner matrices

For a ring `A` and `n : ℕ`, the left corner matrix `L(a, y) = [[a, y], [0, 1]]` and the right
corner matrix `R(b, p) = [[1, p], [0, b]]` in `GL (n + 1) A` are the matrices whose last row,
respectively first column, is the standard one. This file computes their conjugates by two kinds
of monomial matrices.

* Conjugation `x ↦ σ⁻¹ x σ` by the elementary signed cyclic permutation matrix
  `σ = TauCeti.signedCycleGL n` moves the upper left `n × n` block to the lower right, so it
  carries `L(a, 0)` to `R(a, 0)` (`TauCeti.signedCycleGL_inv_mul_leftCornerGL_mul_signedCycleGL`).
  This is how Bass, Milnor and Serre exchange the two corners when they compare standard forms
  (§9).
* Conjugation `x ↦ d x d⁻¹` by a diagonal matrix `d = diag(u₀, …, uₙ)` preserves both families:
  `d L(a, y) d⁻¹ = L(d' a d'⁻¹, d' y uₙ⁻¹)` for `d' = diag(u₀, …, uₙ₋₁)`
  (`TauCeti.diagGL_mul_leftCornerGL_mul_inv`), and `d R(b, p) d⁻¹ = R(d'' b d''⁻¹, u₀ p d''⁻¹)` for
  `d'' = diag(u₁, …, uₙ)` (`TauCeti.diagGL_mul_rightCornerGL_mul_inv`). Bass, Milnor and Serre
  use these to show that diagonal matrices preserve the values of a standard-form value function
  (§9).

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §9.
-/

public section

open Matrix

namespace TauCeti

variable {A : Type*} [Ring A] {n : ℕ}

/-! ### Conjugation by the signed cyclic permutation matrix -/

/-- The conjugation `x ↦ σ⁻¹ x σ` by the signed cyclic permutation matrix `σ` moves the
stabilization `a ⊕ 1` to `1 ⊕ a`. -/
theorem signedCycleGL_inv_mul_leftCornerGL_mul_signedCycleGL (a : GL (Fin n) A) :
    (signedCycleGL n)⁻¹ * leftCornerGL a 0 * signedCycleGL n = rightCornerGL a 0 := by
  ext k l
  rw [coe_signedCycleGL_inv_mul_mul_signedCycleGL_apply]
  induction k using Fin.cases <;> induction l using Fin.cases <;>
    simp [Fin.succ_ne_zero, Fin.neg_one_eq_last, Fin.succ_sub_one_eq_castSucc]

/-! ### Conjugation by diagonal matrices -/

/-- Conjugation by the diagonal matrix `d = diag(u₀, …, uₙ)` carries the left corner matrix
`L(a, y)` to `L(d' a d'⁻¹, d' y uₙ⁻¹)`, for `d' = diag(u₀, …, uₙ₋₁)` the restriction of `d` to the
first `n` coordinates. -/
theorem diagGL_mul_leftCornerGL_mul_inv (u : Fin (n + 1) → Aˣ) (a : GL (Fin n) A)
    (y : Fin n → A) :
    GeneralLinearGroup.diagonal u * leftCornerGL a y * (GeneralLinearGroup.diagonal u)⁻¹ =
      leftCornerGL (GeneralLinearGroup.diagonal (u ∘ Fin.castSucc) * a *
          (GeneralLinearGroup.diagonal (u ∘ Fin.castSucc))⁻¹)
        (fun i ↦ (u i.castSucc : A) * y i * ((u (Fin.last n))⁻¹ : Aˣ)) := by
  ext k l
  rw [diagGL_mul_mul_inv_apply]
  induction k using Fin.lastCases <;> induction l using Fin.lastCases <;>
    simp [diagGL_mul_mul_inv_apply]

/-- Conjugation by the diagonal matrix `d = diag(u₀, …, uₙ)` carries the right corner matrix
`R(b, p)` to `R(d'' b d''⁻¹, u₀ p d''⁻¹)`, for `d'' = diag(u₁, …, uₙ)` the restriction of `d` to
the last `n` coordinates. -/
theorem diagGL_mul_rightCornerGL_mul_inv (u : Fin (n + 1) → Aˣ) (b : GL (Fin n) A)
    (p : Fin n → A) :
    GeneralLinearGroup.diagonal u * rightCornerGL b p * (GeneralLinearGroup.diagonal u)⁻¹ =
      rightCornerGL (GeneralLinearGroup.diagonal (u ∘ Fin.succ) * b *
          (GeneralLinearGroup.diagonal (u ∘ Fin.succ))⁻¹)
        (fun j ↦ (u 0 : A) * p j * ((u j.succ)⁻¹ : Aˣ)) := by
  ext k l
  rw [diagGL_mul_mul_inv_apply]
  induction k using Fin.cases <;> induction l using Fin.cases <;>
    simp [diagGL_mul_mul_inv_apply]

end TauCeti
