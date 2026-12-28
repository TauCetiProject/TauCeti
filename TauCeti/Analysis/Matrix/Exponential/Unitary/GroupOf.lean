/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Algebra.Lie.Unitary.Form
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Unitary.GroupOf

/-!
# The exponential and local logarithm of the unitary Lie algebra of a Hermitian form

Let `J` be a complex matrix, the Gram matrix of a Hermitian form, and let `𝔲(J)` be its unitary
Lie algebra `Matrix.unitaryLieAlgebraOf J`. The matrix exponential maps `𝔲(J)` into the unitary
group `Matrix.unitaryGroupOf J`. Conversely, on the open Frobenius ball `‖g - 1‖ < 1 / 2` about
the identity in `Matrix.unitaryGroupOf J`, the Banach-algebra logarithm `NormedSpace.log` lands in
`𝔲(J)` (`TauCeti.log_mem_unitaryLieAlgebraOf`), providing a local inverse `TauCeti.logU` to
`TauCeti.expU` with norm bound `‖logU g‖ ≤ -log (1 - ‖g - 1‖) ≤ 2 ‖g - 1‖`.

## Main definitions

* `TauCeti.expU`: the matrix exponential of an element of `𝔲(J)`, as an element of
  `Matrix.unitaryGroupOf J`.
* `TauCeti.logU`: the matrix logarithm of an element `g ∈ Matrix.unitaryGroupOf J` with
  Frobenius distance `‖g - 1‖ < 1 / 2` from the identity, as an element of `𝔲(J)`.

## Main results

* `TauCeti.continuous_expU`: `expU : 𝔲(J) → U(J)` is continuous.
* `TauCeti.exists_expU_diagonal_eq_of_mem_blockTriangularGroup`: for `J = Matrix.diagonal w`
  (with `w i ≠ 0`), an element of `Matrix.unitaryGroupOf J` that is upper triangular for an
  injective ranking equals `expU Y` for a purely imaginary diagonal `Y ∈ 𝔲(J)`.
* `TauCeti.expU_add_smul`: `t ↦ expU (t • Y)` is a one-parameter subgroup.
* `TauCeti.hasDerivAt_const_mul_expU_smul_const`: the derivative of the curve
  `s ↦ g * expU (s • Y)`.
* `TauCeti.mem_unitaryLieAlgebraOf_of_hasDerivAt`: the logarithmic derivative of a curve in
  `Matrix.unitaryGroupOf J` lies in `𝔲(J)`.
* `TauCeti.log_mem_unitaryLieAlgebraOf`: `NormedSpace.log g ∈ 𝔲(J)` when `‖g - 1‖ < 1 / 2`.
* `TauCeti.expU_logU` and `TauCeti.logU_expU`: `logU` and `expU` are mutually inverse near `1`
  and `0`.
* `TauCeti.norm_logU_le_neg_log_one_sub` and `TauCeti.norm_logU_le`: Frobenius norm bounds on
  `logU g`.
* `TauCeti.logU_inv`: `logU g⁻¹ = -logU g` when both `g` and `g⁻¹` lie in the radius-`1 / 2` ball.

## Provenance

Adapted from `New.expU` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) and
`New.DiscreteSeries.exp_logOneAdd`, `New.DiscreteSeries.logOneAdd_mem_unitaryLie`, and
`New.DiscreteSeries.norm_logOneAdd_le` (`src/Lib/General/LinearAlgebra/MatricesNearIdentity.lean`)
of `grh-lean` (<https://github.com/lsernau/grh-lean>, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from the sign-matrix group `U (signMatrix ε)` to
`Matrix.unitaryGroupOf J` for an arbitrary Gram matrix `J` and expressed via Mathlib's
`NormedSpace.log`.
The lemma `TauCeti.mem_unitaryLieAlgebraOf_of_hasDerivAt` is new.
-/

public section

section Operator

open Matrix
open scoped Matrix.Norms.Operator

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

/-- The exponential of an element of `𝔲(J)`, as an element of the unitary group
`U(J) = Matrix.unitaryGroupOf J`: the unit `TauCeti.expUnit X` of the matrix algebra. -/
noncomputable def expU (X : unitaryLieAlgebraOf J) : Matrix.unitaryGroupOf J :=
  ⟨expUnit (X : Matrix n n ℂ), by
    have h : SemiconjBy J (X : Matrix n n ℂ) (-(X : Matrix n n ℂ)ᴴ) := by
      -- `SemiconjBy` unfolds to this commutation relation.
      change J * (X : Matrix n n ℂ) = -(X : Matrix n n ℂ)ᴴ * J
      rw [neg_mul, conjTranspose_coe_unitaryLieAlgebraOf, neg_neg]
    have key := h.exp_neg_mul_mul_exp_eq_self
    rw [neg_neg] at key
    -- Restate `key` with the exponential of `Xᴴ`, so `Matrix.exp_conjTranspose` applies.
    have key2 : NormedSpace.exp ((X : Matrix n n ℂ)ᴴ) * J
        * NormedSpace.exp (X : Matrix n n ℂ) = J := key
    rw [Matrix.exp_conjTranspose] at key2
    rw [Matrix.mem_unitaryGroupOf_iff, expUnit_coe, star_eq_conjTranspose]
    exact key2⟩

/-- The matrix underlying `expU X` is the matrix exponential of `X`. -/
@[simp]
theorem coe_expU (X : unitaryLieAlgebraOf J) :
    (expU X).val.val = NormedSpace.exp (X : Matrix n n ℂ) :=
  expUnit_coe _

/-- The exponential map `TauCeti.expU` is continuous from `𝔲(J)` to `U(J)`. -/
theorem continuous_expU : Continuous (expU (J := J)) :=
  (continuous_expUnit.comp continuous_subtypeVal).subtype_mk _

/-- For an injective ranking `o : n → α` and `J = Matrix.diagonal w` with nonzero entries `w i`,
every element `t ∈ Matrix.unitaryGroupOf J` that is upper triangular for `o` equals
`TauCeti.expU Y` for a purely imaginary diagonal matrix `Y ∈ Matrix.unitaryLieAlgebraOf J` whose
diagonal entries exponentiate to those of `t`. -/
theorem exists_expU_diagonal_eq_of_mem_blockTriangularGroup {α : Type*} [LinearOrder α]
    {w : n → ℂ} {o : n → α} (hJ : J = Matrix.diagonal w) (hw : ∀ i, w i ≠ 0)
    (ho : Function.Injective o) {t : Matrix.unitaryGroupOf J}
    (ht : (t : GL n ℂ) ∈ TauCeti.blockTriangularGroup ℂ o) :
    ∃ (θ : n → ℝ) (Y : Matrix.unitaryLieAlgebraOf J),
      (Y : Matrix n n ℂ) = Matrix.diagonal (fun a ↦ (θ a : ℂ) * Complex.I) ∧
      ((t : GL n ℂ) : Matrix n n ℂ) =
        Matrix.diagonal (fun a ↦ Complex.exp ((θ a : ℂ) * Complex.I)) ∧
      expU Y = t := by
  subst hJ
  let θ : n → ℝ := fun i ↦ Complex.arg (((t : GL n ℂ) : Matrix n n ℂ) i i)
  have ht_diag :
      ((t : GL n ℂ) : Matrix n n ℂ) = Matrix.diagonal fun i ↦ Complex.exp (θ i * Complex.I) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.diagonal_apply_eq]
      have hnorm :=
        norm_apply_self_eq_one_of_mem_unitaryGroupOf_of_mem_blockTriangularGroup hw ho
          t.property ht i
      simpa [θ, hnorm] using
        (Complex.norm_mul_exp_arg_mul_I (((t : GL n ℂ) : Matrix n n ℂ) i i)).symm
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact apply_eq_zero_of_mem_unitaryGroupOf_of_mem_blockTriangularGroup hw ho t.property
        ht hij
  have hY_lie : Matrix.diagonal (fun a ↦ (θ a : ℂ) * Complex.I) ∈
      Matrix.unitaryLieAlgebraOf (Matrix.diagonal w) := by
    rw [Matrix.mem_unitaryLieAlgebraOf_iff]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [mul_comm]
    · simp [hij]
  refine ⟨θ, ⟨Matrix.diagonal fun a ↦ (θ a : ℂ) * Complex.I, hY_lie⟩, rfl, ht_diag, ?_⟩
  refine Subtype.ext (Units.ext ?_)
  rw [coe_expU, ht_diag]
  exact (Matrix.exp_diagonal (fun a ↦ (θ a : ℂ) * Complex.I)).trans
    (congrArg Matrix.diagonal (funext fun a ↦ by simp [Complex.exp_eq_exp_ℂ]))

/-- The exponential of `0 ∈ 𝔲(J)` is the identity of `U(J)`. -/
@[simp]
theorem expU_zero : expU (0 : unitaryLieAlgebraOf J) = 1 := by
  ext
  simp

/-- The exponential of a line in `𝔲(J)` is a one-parameter subgroup of `U(J)`:
`expU ((s + t) • Y) = expU (s • Y) * expU (t • Y)`. -/
theorem expU_add_smul (Y : unitaryLieAlgebraOf J) (s t : ℝ) :
    expU ((s + t) • Y) = expU (s • Y) * expU (t • Y) :=
  Subtype.ext <| Units.ext <| by
    -- Compare the underlying matrices. `expUnit_add_smul` uses the `ℚ`-algebra structure obtained
    -- from `ℝ`, which `rw` does not match with the one in the goal, so it is used through its
    -- matrix values, where the two structures are identified by unification.
    have h := congrArg Units.val (expUnit_add_smul (Y : Matrix n n ℂ) s t)
    simp only [Units.val_mul, expUnit_coe] at h
    rw [Subgroup.coe_mul, Units.val_mul, coe_expU, coe_expU, coe_expU, SetLike.val_smul,
      SetLike.val_smul, SetLike.val_smul]
    exact h

/-- The derivative of the curve `s ↦ g * expU (s • Y)` in `U(J)`: at time `t` it is the
value of the curve times `Y`. -/
theorem hasDerivAt_const_mul_expU_smul_const (Y : unitaryLieAlgebraOf J)
    (g : Matrix.unitaryGroupOf J) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (g * expU (s • Y)).val.val)
      ((g * expU (t • Y)).val.val * (Y : Matrix n n ℂ)) t := by
  have key : HasDerivAt (fun s : ℝ ↦ g.val.val * NormedSpace.exp (s • (Y : Matrix n n ℂ)))
      (g.val.val * (NormedSpace.exp (t • (Y : Matrix n n ℂ)) * (Y : Matrix n n ℂ))) t :=
    (hasDerivAt_exp_smul_const (Y : Matrix n n ℂ) t).const_mul _
  refine (key.congr_of_eventuallyEq (.of_forall fun s ↦ by simp)).congr_deriv ?_
  simp [Matrix.mul_assoc]

/-- If a curve `γ` in `U(J)` has matrix derivative `(γ t) * X` at `t`, then `X` lies in
the unitary Lie algebra `𝔲(J)`: differentiating `γ(s)ᴴ * J * γ(s) = J` at `t` gives
`Xᴴ * J + J * X = 0`. -/
theorem mem_unitaryLieAlgebraOf_of_hasDerivAt {γ : ℝ → Matrix.unitaryGroupOf J} {t : ℝ}
    {X : Matrix n n ℂ}
    (hγ : HasDerivAt (fun s : ℝ ↦ (γ s).val.val) ((γ t).val.val * X) t) :
    X ∈ unitaryLieAlgebraOf J := by
  have hmem : ∀ s : ℝ, (γ s).val.valᴴ * J * (γ s).val.val = J := fun s ↦
    Matrix.mem_unitaryGroupOf_iff.1 (γ s).property
  have hstar : HasDerivAt (fun s : ℝ ↦ (γ s).val.valᴴ) ((γ t).val.val * X)ᴴ t := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have hγij : HasDerivAt (fun s : ℝ ↦ (γ s).val.val j i) (((γ t).val.val * X) j i) t :=
      (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hγ) j)) i
    simpa only [Matrix.conjTranspose_apply] using hγij.star
  have hprod : HasDerivAt (fun s : ℝ ↦ (γ s).val.valᴴ * J * (γ s).val.val)
      (((γ t).val.val * X)ᴴ * J * (γ t).val.val
        + (γ t).val.valᴴ * J * ((γ t).val.val * X)) t :=
    (hstar.mul_const J).mul hγ
  have hzero := hprod.unique ((hasDerivAt_const t J).congr_of_eventuallyEq
    (.of_forall hmem))
  rw [mem_unitaryLieAlgebraOf_iff]
  have e1 : (γ t).val.valᴴ * J * (γ t).val.val = J := hmem t
  have e2 : ((γ t).val.val * X)ᴴ * J * (γ t).val.val = Xᴴ * J := by
    rw [conjTranspose_mul]
    calc Xᴴ * (γ t).val.valᴴ * J * (γ t).val.val
        = Xᴴ * ((γ t).val.valᴴ * J * (γ t).val.val) := by
          simp only [Matrix.mul_assoc]
      _ = Xᴴ * J := by rw [e1]
  have e3 : (γ t).val.valᴴ * J * ((γ t).val.val * X) = J * X := by
    calc (γ t).val.valᴴ * J * ((γ t).val.val * X)
        = ((γ t).val.valᴴ * J * (γ t).val.val) * X := by
          simp only [Matrix.mul_assoc]
      _ = J * X := by rw [e1]
  rw [e2, e3] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

end TauCeti

end Operator

namespace TauCeti

section FrobeniusLog

open Matrix
open scoped Matrix.Norms.Frobenius

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

omit [Fintype n] in
private local instance [Finite n] : CompleteSpace (Matrix n n ℂ) :=
  FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)

/-- If `g ∈ Matrix.unitaryGroupOf J` lies within Frobenius distance `1 / 2` of the identity, then
its Banach-algebra logarithm `NormedSpace.log g` lies in the unitary Lie algebra `𝔲(J)`. -/
theorem log_mem_unitaryLieAlgebraOf (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    NormedSpace.log (g.val.val : Matrix n n ℂ) ∈ Matrix.unitaryLieAlgebraOf J := by
  set M : Matrix n n ℂ := g.val.val
  have h1 : ‖M - 1‖ < 1 := hg.trans (by norm_num)
  have hinv_lt : ‖star (↑g.val⁻¹ : Matrix n n ℂ) - 1‖ < 1 := by
    rw [← star_one, ← star_sub, norm_star]
    exact NormedRing.norm_units_inv_sub_one_lt_one g.val hg
  have hform : star M * J * M = J := by
    simpa only [Matrix.mem_unitaryGroupOf_iff] using g.property
  have hsemi : SemiconjBy J M (star (↑g.val⁻¹ : Matrix n n ℂ)) := by
    rw [SemiconjBy]
    have hinv : star (↑g.val⁻¹ : Matrix n n ℂ) * star M = 1 := by
      rw [← star_mul, Units.mul_inv, star_one]
    calc J * M = star (↑g.val⁻¹ : Matrix n n ℂ) * (star M * J * M) := by
            simp only [← Matrix.mul_assoc, hinv, Matrix.one_mul]
      _ = star (↑g.val⁻¹ : Matrix n n ℂ) * J := by rw [hform]
  have hlog := hsemi.log_right h1 hinv_lt
  rw [← NormedSpace.star_log, NormedSpace.log_units_inv_of_norm_sub_one_lt_half g.val hg,
    star_neg, star_eq_conjTranspose] at hlog
  rw [Matrix.mem_unitaryLieAlgebraOf_iff]
  have hlog' : J * NormedSpace.log M = -(NormedSpace.log M)ᴴ * J := hlog.eq
  rw [neg_mul] at hlog'
  exact neg_eq_iff_eq_neg.mp hlog'.symm

/-- The local matrix logarithm `logU : U(J) → 𝔲(J)` on the open Frobenius ball `‖g - 1‖ < 1 / 2`
about the identity. -/
noncomputable def logU (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) : Matrix.unitaryLieAlgebraOf J :=
  ⟨NormedSpace.log (g.val.val : Matrix n n ℂ), log_mem_unitaryLieAlgebraOf g hg⟩

/-- The matrix underlying `logU g hg` is `NormedSpace.log g`. -/
@[simp]
theorem coe_logU (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    ((logU g hg : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ) =
      NormedSpace.log (g.val.val : Matrix n n ℂ) := by
  simp [logU]

/-- The logarithm of the identity in `Matrix.unitaryGroupOf J` is `0`. -/
@[simp]
theorem logU_one (h1 : ‖((1 : Matrix.unitaryGroupOf J).val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    logU (1 : Matrix.unitaryGroupOf J) h1 = 0 := by
  ext
  simp [NormedSpace.log_one]

/-- On the open Frobenius ball `‖g - 1‖ < 1 / 2`, `expU` inverts `logU`. -/
@[simp]
theorem expU_logU (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    expU (logU g hg) = g := by
  -- `coe_expU` is stated with the operator-norm topology on `Matrix n n ℂ`; it is used through
  -- `Eq.trans` so that its exponential unifies with the Frobenius one, which carries the same
  -- product topology.
  refine Subtype.ext (Units.ext ((coe_expU _).trans ?_))
  rw [coe_logU]
  exact NormedSpace.exp_log_of_norm_sub_one_lt_one (hg.trans (by norm_num))

/-- For `X ∈ 𝔲(J)` with Frobenius norm `‖X‖ < log 2` and `‖exp X - 1‖ < 1 / 2`, `logU` inverts
`expU`. -/
theorem logU_expU (X : Matrix.unitaryLieAlgebraOf J) (hX : ‖(X : Matrix n n ℂ)‖ < Real.log 2)
    (hX' : ‖((expU X).val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    logU (expU X) hX' = X := by
  refine Subtype.ext ?_
  rw [coe_logU]
  -- As in `expU_logU`, `coe_expU` is combined by unification rather than rewriting, because it
  -- is stated with the operator-norm topology on `Matrix n n ℂ`.
  exact (congrArg NormedSpace.log (coe_expU X)).trans (NormedSpace.log_exp_of_norm_lt_log_two hX)

/-- Sharp logarithmic bound on the Frobenius norm of `logU g`. -/
theorem norm_logU_le_neg_log_one_sub (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    ‖((logU g hg : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ)‖ ≤
      -Real.log (1 - ‖(g.val.val : Matrix n n ℂ) - 1‖) :=
  NormedSpace.norm_log_le_neg_log_one_sub (hg.trans (by norm_num))

/-- Linear bound on the Frobenius norm of `logU g`: for `‖g - 1‖ < 1 / 2`,
`‖logU g‖ ≤ 2 ‖g - 1‖`. -/
theorem norm_logU_le (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    ‖((logU g hg : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ)‖ ≤
      2 * ‖(g.val.val : Matrix n n ℂ) - 1‖ :=
  (norm_logU_le_neg_log_one_sub g hg).trans
    (Real.neg_log_one_sub_le_two_mul (norm_nonneg _) (by simpa [one_div] using hg.le))

/-- On the radius-`1 / 2` Frobenius ball, `logU` sends inverses to negatives. -/
theorem logU_inv (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹)
    (hg' : ‖((g⁻¹).val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    logU g⁻¹ hg' = -logU g hg := by
  refine Subtype.ext ?_
  rw [coe_logU, NegMemClass.coe_neg, coe_logU, Subgroup.coe_inv]
  exact NormedSpace.log_units_inv_of_norm_sub_one_lt_half g.val hg

end FrobeniusLog

end TauCeti
