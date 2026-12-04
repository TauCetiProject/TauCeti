/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.Prod
public import TauCeti.Algebra.Lie.Killing.CompactIdeal
public import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Basic
public import TauCeti.Algebra.Lie.Unitary.Special
import TauCeti.Algebra.Lie.CartanInvolution.Ideal
import TauCeti.Algebra.Lie.Killing.Prod
import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Killing

/-!
# The Cartan involution of `𝔰𝔩₂(ℝ) × 𝔰𝔲(2)`

Worked example for the compact ideal of a product: on `𝔰𝔩₂(ℝ) × 𝔰𝔲(2)` the product
`θ = (X ↦ -Xᵀ) × 1` is a Cartan involution, its `-1`-eigenspace is `𝔭 = 𝔭_{𝔰𝔩₂} × 0` (symmetric
trace-zero matrices in the first factor), and the compact ideal is `0 × 𝔰𝔲(2)`.

That `0 × 𝔰𝔲(2)` lies in the compact ideal is
`LieAlgebra.le_compactIdeal_of_forall_killingForm_neg`, since the Killing form of the product
restricts to the negative definite Killing form of `𝔰𝔲(2)`. Conversely `θ` fixes the compact
ideal pointwise, so an element `(X, Y)` of it has `X` skew-symmetric; bracketing with
`(diag(1, -1), 0)` stays in the compact ideal, and the first component `⁅diag(1, -1), X⁆` of the
result is symmetric, so it is skew-symmetric only when `X = 0`.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Matrix

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The product Lie algebra `𝔰𝔩₂(ℝ) × 𝔰𝔲(2)`. -/
local notation "𝔤" => sl (Fin 2) ℝ × specialUnitaryLieAlgebra (Fin 2)

/-- The Cartan involution `θ = (X ↦ -Xᵀ) × 1` of `𝔰𝔩₂(ℝ) × 𝔰𝔲(2)`. -/
local notation "θ" => LieEquiv.prodCongr (cartanInvolution (Fin 2) ℝ)
  (1 : specialUnitaryLieAlgebra (Fin 2) ≃ₗ⁅ℝ⁆ specialUnitaryLieAlgebra (Fin 2))

/-- **`θ = (X ↦ -Xᵀ) × 1` is a Cartan involution** of `𝔰𝔩₂(ℝ) × 𝔰𝔲(2)`. -/
theorem isCartanInvolution_slTwoProdSuTwo : (θ).IsCartanInvolution :=
  isCartanInvolution_cartanInvolution.prodCongr
    (LieEquiv.IsCartanInvolution.one_iff_killingForm_neg.mpr
      fun _ hY ↦ killingForm_specialUnitaryLieAlgebra_self_neg hY)

/-- **`𝔭 = 𝔭_{𝔰𝔩₂} × 0`**: the `-1`-eigenspace of `θ` consists of the pairs `(X, 0)` with `X`
symmetric. -/
example {p : 𝔤} :
    p ∈ (θ).cartanP ↔ (p.1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = p.1 ∧ p.2 = 0 := by
  rw [LieEquiv.mem_cartanP_prodCongr, mem_cartanP_cartanInvolution_iff, LieEquiv.mem_cartanP,
    one_apply_eq_self]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_zero]⟩
  have h2 : (2 : ℝ) • p.2 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The element `diag(1, -1)` of `𝔰𝔩₂(ℝ)`. -/
private def diagOneNegOne : sl (Fin 2) ℝ :=
  ⟨!![1, 0; 0, -1], by simp [sl, Matrix.trace_fin_two]⟩

/-- A skew-symmetric matrix in `𝔰𝔩₂(ℝ)` whose bracket with `diag(1, -1)` is skew-symmetric is
zero. -/
private theorem eq_zero_of_transpose_eq_neg {X : sl (Fin 2) ℝ}
    (hX : (X : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -X)
    (hHX : ((⁅diagOneNegOne, X⁆ : sl (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      -(⁅diagOneNegOne, X⁆ : sl (Fin 2) ℝ)) : X = 0 := by
  have h := fun i j ↦ congrFun (congrFun hX i) j
  have h' := fun i j ↦ congrFun (congrFun hHX i) j
  have h00 := h 0 0
  have h01 := h 0 1
  have h11 := h 1 1
  have h'01 := h' 0 1
  simp only [transpose_apply, Matrix.neg_apply] at h00 h01 h11
  simp [diagOneNegOne, Ring.lie_def, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two] at h'01
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **The compact ideal of `𝔰𝔩₂(ℝ) × 𝔰𝔲(2)` is `0 × 𝔰𝔲(2)`.** -/
theorem mem_compactIdeal_slTwoProdSuTwo_iff {p : 𝔤} : p ∈ compactIdeal ℝ 𝔤 ↔ p.1 = 0 := by
  have hθ := isCartanInvolution_slTwoProdSuTwo
  have := hθ.isSemisimple
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · -- `θ` fixes `p` and `⁅(diag(1, -1), 0), p⁆`, both in the compact ideal.
    have hq : ⁅((diagOneNegOne, 0) : 𝔤), p⁆ ∈ compactIdeal ℝ 𝔤 := LieSubmodule.lie_mem _ hp
    have h₁ := congrArg Prod.fst (hθ.apply_eq_of_mem_compactIdeal hp)
    have h₂ := congrArg Prod.fst (hθ.apply_eq_of_mem_compactIdeal hq)
    simp only [LieEquiv.prodCongr_apply, cartanInvolution_eq_self_iff,
      LieAlgebra.Prod.bracket_apply] at h₁ h₂
    exact eq_zero_of_transpose_eq_neg h₁ h₂
  · -- `0 × 𝔰𝔲(2)` is the kernel of the first projection, with negative definite Killing form.
    refine le_compactIdeal_of_forall_killingForm_neg (I := (LieHom.fst ℝ _ _).ker)
      (fun x hx hx₀ ↦ ?_) (by simpa using hp)
    have hx₁ : x.1 = 0 := by simpa using hx
    have hx₂ : x.2 ≠ 0 := fun h ↦ hx₀ (Prod.ext hx₁ h)
    simpa [hx₁] using killingForm_specialUnitaryLieAlgebra_self_neg hx₂

end TauCeti
