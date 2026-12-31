/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Tomiyama
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Tactic.NormNum

/-!
# Tomiyama's theorem: examples

* The diagonal expectation on `M_n(ℂ)` (`TauCeti.TomiyamaExample.diagonalExpectation`), obtained
  from Tomiyama's theorem, with a numerical check of the bimodule property.
* The compression `x ↦ p x p` by a projection `p` of any C⋆-algebra is a contractive projection onto
  a subalgebra, hence completely positive, although it does not preserve the unit unless `p = 1`.
* The identity of a C⋆-algebra without a unit is a contractive projection onto everything.
* On the zero algebra every bounded linear map has norm `0`, so none has norm `1`.
* The hypothesis that the elements of the range are fixed cannot be dropped: the transpose of
  `M₂(ℂ)` does not fix `e₀₁`, and it is not completely positive.
* The map `x ↦ x₀₀ e₀₀ + x₁₁ e₁₁ + x₀₁ e₁₀` on `M₂(ℂ)` is not a projection onto a subalgebra, has
  norm greater than `1`, and is not positive.
-/

public noncomputable section

open scoped CStarAlgebra ComplexOrder
open CStarMatrix

namespace TauCeti.TomiyamaExample

/-! ### The diagonal expectation -/

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The conditional expectation of `M_n(ℂ)` onto its diagonal subalgebra: taking the diagonal does
not increase the norm. -/
def diagonalExpectation : CStarConditionalExpectation (diagonalStarAlgHom ℂ n ℂ) :=
  .ofLeftInverse (Matrix.diagLinearMap n ℂ ℂ ∘ₗ (ofMatrixₗ (R := ℂ)).symm.toLinearMap) _
    (fun x ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i ↦
      norm_entry_le_norm (M := x) (i := i) (j := i))
    fun d ↦ funext fun i ↦ (diagonalStarAlgHom_apply d i i).trans (by simp)

@[simp]
theorem diagonalExpectation_apply (x : CStarMatrix n n ℂ) (i : n) :
    diagonalExpectation n x i = x i i :=
  congrFun (congrFun (CStarConditionalExpectation.coe_ofLeftInverse ..) x) i

/-- For `a = diag(2, 3)`, `b = diag(5, 7)` and `x = [[1, 2], [3, 4]]`, the expectation of `a x b` is
`diag(10, 84)`. -/
example : diagonalExpectation (Fin 2) (diagonalStarAlgHom ℂ (Fin 2) ℂ ![2, 3] *
    ofMatrix !![1, 2; 3, 4] * diagonalStarAlgHom ℂ (Fin 2) ℂ ![5, 7]) = ![10, 84] := by
  ext i
  fin_cases i <;> simp [CStarMatrix.mul_apply] <;> norm_num

/-! ### Compression by a projection -/

section Compression

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The compression `x ↦ p x p` by a projection `p` is completely positive, as a contractive
projection onto the star subalgebra `{x | p x p = x}`. -/
example {p : A} (hp : IsStarProjection p) : ∃ Φ : A →CP A, ∀ x, Φ x = p * x * p := by
  have hpp (x : A) : x * p * p = x * p := by rw [mul_assoc, hp.isIdempotentElem.eq]
  let S : NonUnitalStarSubalgebra ℂ A :=
    { carrier := {x | p * x = x ∧ x * p = x}
      add_mem' := fun hx hy ↦ ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
      zero_mem' := ⟨mul_zero p, zero_mul p⟩
      mul_mem' := fun hx hy ↦ ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩
      smul_mem' := fun c x hx ↦ ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩
      star_mem' := fun {x} hx ↦
        ⟨by simpa [hp.isSelfAdjoint.star_eq] using congrArg star hx.2,
          by simpa [hp.isSelfAdjoint.star_eq] using congrArg star hx.1⟩ }
  let P : A →L[ℂ] A :=
    (ContinuousLinearMap.mul ℂ A).flip p ∘SL ContinuousLinearMap.mul ℂ A p
  have hP (x : A) : P x = p * x * p := rfl
  obtain ⟨-, -, Φ, hΦ⟩ := tomiyama S P (fun x ↦ by
      rw [hP]
      exact ⟨by rw [← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq], hpp _⟩)
    (fun x hx ↦ by rw [hP, hx.1, hx.2])
    (P.opNorm_le_bound zero_le_one fun x ↦ by
      rw [hP, one_mul]
      calc ‖p * x * p‖ ≤ ‖p‖ * ‖x‖ * ‖p‖ := norm_mul₃_le
        _ ≤ 1 * ‖x‖ * 1 := by gcongr <;> exact hp.norm_le
        _ = ‖x‖ := by ring)
  exact ⟨Φ, fun x ↦ congrArg (· x) hΦ⟩

/-- Compression of `M₂(ℂ)` by `e₀₀` does not preserve the unit. -/
example : (ofMatrix (Matrix.single 0 0 1) * 1 * ofMatrix (Matrix.single 0 0 1) :
    CStarMatrix (Fin 2) (Fin 2) ℂ) ≠ 1 := fun h ↦ by
  simpa [CStarMatrix.mul_apply] using congrArg (· 1 1) h

/-- The identity of a C⋆-algebra, with or without a unit, is completely positive by Tomiyama's
theorem for the improper subalgebra. -/
example : ∃ Φ : A →CP A, Φ.toLinearMap = LinearMap.id :=
  (tomiyama ⊤ (.id ℂ A) (fun _ ↦ trivial) (fun _ _ ↦ rfl) ContinuousLinearMap.norm_id_le).2.2

/-- No bounded linear map on the zero algebra has norm one. -/
example [Subsingleton A] (P : A →L[ℂ] A) : ‖P‖ ≠ 1 := by
  simp [Subsingleton.elim P 0]

end Compression

/-! ### Maps that are not projections onto a subalgebra -/

/-- The transpose of `M₂(ℂ)` has range `M₂(ℂ)` but does not fix `e₀₁`. It is not completely
positive, see `TauCeti.CompletelyPositiveMapExample.not_isNPositive_two_transpose`. -/
example : (transposeₗ ℂ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) (ofMatrix (Matrix.single 0 1 1)) ≠
    ofMatrix (Matrix.single 0 1 1) := fun h ↦ by
  simpa using congrArg (· 0 1) h

/-- The map `x ↦ x₀₀ e₀₀ + x₁₁ e₁₁ + x₀₁ e₁₀` on `M₂(ℂ)` sends the positive matrix with all entries
`1` to a matrix that is not self-adjoint, so it is not positive. It is not a projection, since it
sends `e₀₁` to `e₁₀` and `e₁₀` to `0`. Its norm is greater than `1`, since it preserves the unit and
unital contractions are positive (`LinearMap.map_nonneg_of_norm_map_le_of_map_one`). -/
example {T : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ}
    (hT : ∀ x, T x = ofMatrix !![x 0 0, 0; x 0 1, x 1 1]) : ¬ ∀ x, 0 ≤ x → 0 ≤ T x := by
  intro h
  have h1 : (ofMatrix !![1, 1; 1, 1] : CStarMatrix (Fin 2) (Fin 2) ℂ) =
      star (ofMatrix !![1, 1; 0, 0]) * ofMatrix !![1, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.mul_apply, star_apply]
  have h2 := h _ (h1 ▸ star_mul_self_nonneg _)
  rw [hT] at h2
  simpa [star_apply] using congrArg (· 0 1) (IsSelfAdjoint.of_nonneg h2).star_eq

end TauCeti.TomiyamaExample
