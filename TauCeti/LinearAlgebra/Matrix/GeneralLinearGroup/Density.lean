/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Algebra.Ring.QPochhammer.Order
import TauCeti.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The density of invertible matrices

The density `glDensity R g` is the order of `GL_g(R)` divided by the number of `g × g` matrices
over `R`. Both are counted by `Nat.card`, so it is a probability over a finite semiring and
vanishes in positive dimension over an infinite one. Over a finite field with `q` elements it is
`∏_{j=1}^{g} (1 - q⁻ʲ)`, which strictly decreases in `g` to the value
`eulerFunction q⁻¹ = ∏_{j ≥ 1} (1 - q⁻ʲ)` of the Euler function.

## Main results

* `glDensity_nonneg`, `glDensity_le_one`: the density lies between zero and one over every
  semiring.
* `ncard_isUnit_div_eq_glDensity`: for a permutation `e` of the matrix space, the number of
  matrices `F` with `e F` invertible divided by the number of all matrices is `glDensity R g`.
* `glDensity_eq_qPochhammer`, `strictAnti_glDensity`, `tendsto_glDensity`: the finite product,
  strict decrease and limit over a finite field.

## References

Michael Lipnowski and Jacob Tsimerman, *How large is A_g(F_q)?*, Duke Math. J. 167 (2018),
3403–3453, arXiv:1511.02212v1, Example 5.17, pp. 35–36 of the arXiv version, where the finite
product and its limit are used for prime fields.
-/

public noncomputable section

open Filter Matrix Topology

namespace TauCeti

/-- The number of invertible `g × g` matrices over a semiring divided by the number of all
`g × g` matrices, both counted by `Nat.card`: the proportion of invertible matrices when the
semiring is finite. -/
def glDensity (R : Type*) [Semiring R] (g : ℕ) : ℝ :=
  (Nat.card (GL (Fin g) R) : ℝ) / (Nat.card (Matrix (Fin g) (Fin g) R) : ℝ)

/-- `glDensity R g` is the order of `GL_g(R)` divided by the number of `g × g` matrices. -/
theorem glDensity_def (R : Type*) [Semiring R] (g : ℕ) :
    glDensity R g =
      (Nat.card (GL (Fin g) R) : ℝ) / (Nat.card (Matrix (Fin g) (Fin g) R) : ℝ) := (rfl)

/-- In dimension zero the density of invertible matrices is `1`. -/
@[simp]
theorem glDensity_zero (R : Type*) [Semiring R] : glDensity R 0 = 1 := by
  simp [glDensity_def]

/-- `glDensity R g` is nonnegative. -/
theorem glDensity_nonneg (R : Type*) [Semiring R] (g : ℕ) : 0 ≤ glDensity R g := by
  rw [glDensity_def]
  positivity

/-- `glDensity R g` is at most one. -/
theorem glDensity_le_one (R : Type*) [Semiring R] (g : ℕ) : glDensity R g ≤ 1 := by
  rw [glDensity_def]
  exact Nat.card_div_card_le_one_of_injective _ Units.val_injective

/-- For a permutation `e` of the `g × g` matrices, the number of `F` with `e F` invertible,
divided by the number of all matrices, is `glDensity R g`. -/
theorem ncard_isUnit_div_eq_glDensity (R : Type*) [Semiring R] (g : ℕ)
    (e : Equiv.Perm (Matrix (Fin g) (Fin g) R)) :
    ({F | IsUnit (e F)}.ncard : ℝ) / Nat.card (Matrix (Fin g) (Fin g) R) = glDensity R g := by
  rw [glDensity_def, Set.ncard_ofPred]
  let u : {F // IsUnit (e F)} ≃ GL (Fin g) R :=
    (e.subtypeEquiv fun F ↦ (IsUnit.mem_submonoid_iff (e F)).symm).trans
      Submonoid.unitsTypeEquivIsUnitSubmonoid.symm.toEquiv
  rw [Nat.card_congr u]

section Field

variable (K : Type*) [Field K] [Finite K]

/-- Over a finite field with `q` elements, `glDensity K g = (q⁻¹; q⁻¹)_g = ∏_{j=1}^{g} (1 - q⁻ʲ)`,
stated as a finite q-Pochhammer product. -/
theorem glDensity_eq_qPochhammer (g : ℕ) :
    glDensity K g = qPochhammer (Nat.card K : ℝ)⁻¹ (Nat.card K : ℝ)⁻¹ g := by
  have h : (Nat.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [glDensity_def, Matrix.card_matrix, Nat.card_fin, Nat.cast_pow,
    Matrix.natCast_natCard_GL_eq_pow_mul_qPochhammer h,
    Fintype.card_fin, mul_div_cancel_left₀ _ (pow_ne_zero _ h)]

/-- Over a finite field the density of invertible `g × g` matrices strictly decreases in `g`. -/
theorem strictAnti_glDensity : StrictAnti (glDensity K) := by
  have hq : 1 < (Nat.card K : ℝ) := by exact_mod_cast Finite.one_lt_card
  have hx := inv_lt_one_of_one_lt₀ hq
  rw [funext (glDensity_eq_qPochhammer K)]
  exact strictAnti_qPochhammer (by positivity) hx (by positivity) hx.le

/-- Over a finite field with `q` elements, the density of invertible `g × g` matrices tends to
`eulerFunction q⁻¹ = ∏_{j ≥ 1} (1 - q⁻ʲ)` as `g → ∞`. -/
theorem tendsto_glDensity :
    Tendsto (glDensity K) atTop (𝓝 (eulerFunction (Nat.card K : ℝ)⁻¹)) := by
  rw [funext (glDensity_eq_qPochhammer K)]
  exact tendsto_qPochhammer_self (RCLike.norm_natCast_inv_lt_one Finite.one_lt_card)

/-- Over a finite field with `q` elements, the density of invertible `g × g` matrices is at least
`eulerFunction q⁻¹ = ∏_{j ≥ 1} (1 - q⁻ʲ)` for every `g`. -/
theorem eulerFunction_le_glDensity (g : ℕ) :
    eulerFunction (Nat.card K : ℝ)⁻¹ ≤ glDensity K g :=
  (strictAnti_glDensity K).antitone.le_of_tendsto (tendsto_glDensity K) g

end Field

end TauCeti
