/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PositivelyStable
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Control.Hautus
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Lyapunov

/-!
# Lyapunov inequalities for observable pairs

For an observable pair `(D, C)` over `ℝ` or `ℂ`, a positive semidefinite matrix `X` satisfying
`Dᴴ X + X D ≤ -Cᴴ C` forces every eigenvalue in the coefficient field to have negative real
part (`Matrix.IsObservable.re_neg_of_lyapunov`).

Complexification preserves and reflects observability of real pairs, even with infinitely many
outputs (`TauCeti.Matrix.isObservable_map_ofReal_iff`).

For real `A`, `C` and `P`, the conditions `P ≥ 0` and `Aᵀ P + P A ≤ -Cᵀ C` imply that `A` is
Hurwitz when `(A, C)` is observable (`Matrix.IsObservable.isHurwitz_of_lyapunov`). This
conclusion covers all complex eigenvalues. The inequalities use the positive semidefinite order.

## References

* E. D. Sontag, *Mathematical Control Theory*, 2nd ed., Exercise 5.7.9, p. 227.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n]

/-- A real pair is observable exactly when its complexification is observable. -/
@[simp]
theorem _root_.TauCeti.Matrix.isObservable_map_ofReal_iff
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsObservable (A.map ((↑) : ℝ → ℂ)) (C.map ((↑) : ℝ → ℂ)) ↔ IsObservable A C := by
  have hf : (Complex.ofRealHom : ℝ → ℂ) = ((↑) : ℝ → ℂ) := funext Complex.ofRealHom_eq_coe
  simpa only [hf] using Complex.ofRealHom.isObservable_map_iff (A := A) (C := C)

/-- For an observable pair over `ℝ` or `ℂ`, a positive semidefinite certificate for
`Dᴴ X + X D ≤ -Cᴴ C` forces every eigenvalue over the same field to have negative real part. -/
theorem IsObservable.re_neg_of_lyapunov {𝕜 : Type*} [RCLike 𝕜] [Fintype p]
    {D X : Matrix n n 𝕜} {C : Matrix p n 𝕜}
    (hC : IsObservable D C) (hX : X.PosSemidef)
    (h : (-(Dᴴ * X + X * D + Cᴴ * C)).PosSemidef) :
    ∀ μ ∈ spectrum 𝕜 D, RCLike.re μ < 0 := by
  intro μ hμ
  obtain ⟨v, hv, hDv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hCv : C *ᵥ v ≠ 0 := fun he => hv (hC.eq_zero_of_mulVec_eq_smul hDv he)
  apply hX.re_neg_of_lyapunov hDv
  have hle := (RCLike.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
  generalize Dᴴ * X + X * D = W at hle ⊢
  simp only [neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
    star_dotProduct_conjTranspose_mul_mulVec, map_neg, map_add] at hle
  have hpos := (RCLike.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hCv)).1
  linarith only [hle, hpos]

/-- If `(A, C)` is observable and `P` is positive semidefinite, the inequality
`Aᵀ P + P A ≤ -Cᵀ C` implies that the real matrix `A` is Hurwitz. -/
theorem IsObservable.isHurwitz_of_lyapunov [Fintype p] {A P : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hC : IsObservable A C) (hP : P.PosSemidef)
    (h : (-(Aᵀ * P + P * A + Cᵀ * C)).PosSemidef) : A.IsHurwitz := by
  rw [isHurwitz_iff, Complex.coe_algebraMap]
  intro μ hμ
  rw [← RCLike.re_eq_complex_re]
  have ho := TauCeti.Matrix.isObservable_map_ofReal_iff.mpr hC
  refine ho.re_neg_of_lyapunov hP.map_ofReal ?_ μ hμ
  simpa only [Matrix.map_neg _ Complex.ofReal_neg, Matrix.map_add _ Complex.ofReal_add,
    map_ofReal_mul, transpose_map, conjTranspose_map_ofReal] using h.map_ofReal

end Matrix
