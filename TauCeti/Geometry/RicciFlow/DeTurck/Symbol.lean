/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Geometry.RicciFlow.DeTurck.Principal
import Mathlib.Tactic.Ring

/-!
# Ellipticity of the Ricci–DeTurck principal symbol

The native second-jet expression evaluated on a rank-one derivative jet acts by a scalar
on symmetric metric variations. The scalar is the quadratic form of the inverse metric,
and its ellipticity constants give two-sided Frobenius norm estimates on the symbol.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open scoped BigOperators Matrix.Norms.Frobenius
open TauCeti.PDE

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The native principal symbol on a symmetric variation is scalar multiplication by the
inverse-metric quadratic form on the covector. -/
theorem ricciDeTurckSecondJet_mul_smul_eq_toQuadraticForm'_inv_smul
    (G H : Matrix ι ι ℝ) (hG : G.IsSymm) (hH : H.IsSymm) (ξ : EuclideanSpace ℝ ι) :
    Matrix.of (G.ricciDeTurckSecondJet (fun a b ↦ (ξ a * ξ b) • H)) =
      G⁻¹.toQuadraticForm' ξ • H := by
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [G.ricciDeTurckSecondJet_eq hG _
    (fun a b i j ↦ by simp only [Matrix.smul_apply, hH.apply i j])
    (fun a b i j ↦ by rw [mul_comm (ξ a) (ξ b)]) i j,
    TauCeti.RicciDeTurck.secondJetContraction_apply,
    ← matrixBilinearForm_self, matrixBilinearForm_apply_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

end Matrix

namespace TauCeti.PDE.UniformlyEllipticOn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Acting on a symmetric metric variation, the Ricci–DeTurck principal symbol has the
same lower and upper Frobenius norm bounds as the inverse-metric quadratic form. -/
theorem bounds_norm_ricciDeTurckSecondJet {X : Type*} {K : Set X}
    {G : X → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn K (fun x ↦ (G x)⁻¹) lam Lam) {x : X} (hx : x ∈ K)
    (hG : (G x).IsSymm) (H : Matrix ι ι ℝ) (hH : H.IsSymm) (ξ : EuclideanSpace ℝ ι) :
    lam * ‖ξ‖ ^ 2 * ‖H‖ ≤
      ‖Matrix.of ((G x).ricciDeTurckSecondJet (fun a b ↦ (ξ a * ξ b) • H))‖ ∧
      ‖Matrix.of ((G x).ricciDeTurckSecondJet (fun a b ↦ (ξ a * ξ b) • H))‖ ≤
        Lam * ‖ξ‖ ^ 2 * ‖H‖ := by
  rw [Matrix.ricciDeTurckSecondJet_mul_smul_eq_toQuadraticForm'_inv_smul _ _ hG hH,
    norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (h.quadraticForm_nonneg hx ξ)]
  exact ⟨mul_le_mul_of_nonneg_right (h.lower_bound hx ξ) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (h.toQuadraticForm'_le hx ξ) (norm_nonneg _)⟩

end TauCeti.PDE.UniformlyEllipticOn
