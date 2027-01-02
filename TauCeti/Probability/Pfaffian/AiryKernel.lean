/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Kernel
public import TauCeti.Probability.Pfaffian.TailKernel
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.Analysis.SpecialFunctions.Airy.Transform

/-!
# The matrix Airy kernel of the orthogonal ensembles

Let `K_Ai` be the Airy kernel (`TauCeti.airyKernel`) and
`S(x, y) = K_Ai(x, y) + ½ Ai(x) (1 - ∫_y^∞ Ai)`. The local eigenvalue statistics of the Gaussian
orthogonal ensembles of even size at the soft edge are described by the `2 × 2` matrix kernel

`K(x, y) = !![∂_y S(x, y), S(x, y); -S(y, x), ∫_y^x S(t, y) dt - sign(x - y) / 2]`,

(`TauCeti.goeAiryKernel`): along even sizes, the limiting correlation functions are the Pfaffians
`pf [K(xᵢ, xⱼ)]`, and the limiting gap probability of a bounded measurable set is the Fredholm
Pfaffian of `K` on this set. The kernel is the counterpart at the edge of the matrix sine kernel
`TauCeti.goeSineKernel`. This file defines the kernel, in the form of Anderson–Guionnet–Zeitouni,
and proves its elementary properties. The convergence of the kernels of the Gaussian orthogonal
ensembles of even size to it, with these two consequences, is in
`TauCeti.Probability.RandomMatrices.GaussianEnsemble.Orthogonal.EdgeLimit`.

## Main definitions

* `TauCeti.goeAiryKernel`: the matrix Airy kernel of the orthogonal ensembles.

## Main results

* `TauCeti.goeAiryKernel_eq_tailSkewKernel`: the kernel is the skew kernel
  `TauCeti.tailSkewKernel` of the pair `Ai`, `Ai` and the number `1`.
* `TauCeti.goeAiryKernel_transpose`: the kernel is skew, `K(y, x)ᵀ = -K(x, y)`.
* `TauCeti.goeAiryKernel_self`: the diagonal value.
* `TauCeti.hasDerivAt_goeAiryKernel_zero_one`: the upper left entry is the derivative of the upper
  right one in the second variable.
* `TauCeti.goeAiryKernel_apply_one_one_eq_integral`: the lower right entry is a primitive of the
  upper right one in the first variable, minus `sign(x - y) / 2`.
* `TauCeti.measurable_goeAiryKernel`, `TauCeti.exists_forall_norm_goeAiryKernel_le`: the entries are
  measurable, and bounded on compact sets.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.9.
* C. A. Tracy, H. Widom, *Matrix kernels for the Gaussian orthogonal and symplectic ensembles*,
  Ann. Inst. Fourier 55 (2005), 2197–2207.
-/

public section

noncomputable section

open Matrix MeasureTheory Set

namespace TauCeti

/-- The **matrix Airy kernel of the orthogonal ensembles**, the soft-edge scaling limit of the
matrix kernels of the Gaussian orthogonal ensembles of even size: with
`S(x, y) = K_Ai(x, y) + ½ Ai(x) (1 - ∫_y^∞ Ai)` its upper entries are `∂_y S(x, y)` and `S(x, y)`,
and its lower entries are `-S(y, x)` and
`-∫ₓ^∞ K_Ai(t, y) dt + ½ (∫_y^∞ Ai - ∫ₓ^∞ Ai + ∫ₓ^∞ Ai · ∫_y^∞ Ai) - ½ sign(x - y)`. -/
def goeAiryKernel (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (airyKernel x) y + Real.airyAi x * Real.airyAi y / 2,
      airyKernel x y + Real.airyAi x * (1 - ∫ t in Ioi y, Real.airyAi t) / 2;
    -(airyKernel y x + Real.airyAi y * (1 - ∫ t in Ioi x, Real.airyAi t) / 2),
      -(∫ t in Ioi x, airyKernel t y) + ((∫ t in Ioi y, Real.airyAi t) -
        (∫ t in Ioi x, Real.airyAi t) +
          (∫ t in Ioi x, Real.airyAi t) * ∫ t in Ioi y, Real.airyAi t) / 2 -
            (SignType.sign (x - y) : ℝ) / 2]

/-- The defining formula of `TauCeti.goeAiryKernel`. -/
theorem goeAiryKernel_def (x y : ℝ) : goeAiryKernel x y =
    !![deriv (airyKernel x) y + Real.airyAi x * Real.airyAi y / 2,
        airyKernel x y + Real.airyAi x * (1 - ∫ t in Ioi y, Real.airyAi t) / 2;
      -(airyKernel y x + Real.airyAi y * (1 - ∫ t in Ioi x, Real.airyAi t) / 2),
        -(∫ t in Ioi x, airyKernel t y) + ((∫ t in Ioi y, Real.airyAi t) -
          (∫ t in Ioi x, Real.airyAi t) +
            (∫ t in Ioi x, Real.airyAi t) * ∫ t in Ioi y, Real.airyAi t) / 2 -
              (SignType.sign (x - y) : ℝ) / 2] := (rfl)

/-- The upper left entry of the matrix Airy kernel. -/
theorem goeAiryKernel_apply_zero_zero (x y : ℝ) :
    goeAiryKernel x y 0 0 = deriv (airyKernel x) y + Real.airyAi x * Real.airyAi y / 2 := (rfl)

/-- The upper right entry of the matrix Airy kernel. -/
theorem goeAiryKernel_apply_zero_one (x y : ℝ) : goeAiryKernel x y 0 1 =
    airyKernel x y + Real.airyAi x * (1 - ∫ t in Ioi y, Real.airyAi t) / 2 := (rfl)

/-- The lower left entry of the matrix Airy kernel is the negative of the upper right one with the
variables exchanged. -/
@[simp]
theorem goeAiryKernel_apply_one_zero (x y : ℝ) :
    goeAiryKernel x y 1 0 = -goeAiryKernel y x 0 1 := (rfl)

/-- The lower right entry of the matrix Airy kernel. -/
theorem goeAiryKernel_apply_one_one (x y : ℝ) : goeAiryKernel x y 1 1 =
    -(∫ t in Ioi x, airyKernel t y) + ((∫ t in Ioi y, Real.airyAi t) -
      (∫ t in Ioi x, Real.airyAi t) +
        (∫ t in Ioi x, Real.airyAi t) * ∫ t in Ioi y, Real.airyAi t) / 2 -
          (SignType.sign (x - y) : ℝ) / 2 := (rfl)

/-- The matrix Airy kernel is the skew kernel of the pair `Ai`, `Ai` and the number `1`. -/
theorem goeAiryKernel_eq_tailSkewKernel :
    goeAiryKernel = tailSkewKernel Real.airyAi Real.airyAi 1 := by
  have h01 (x y : ℝ) :
      goeAiryKernel x y 0 1 = tailSkewKernel Real.airyAi Real.airyAi 1 x y 0 1 := by
    rw [goeAiryKernel_apply_zero_one, tailSkewKernel_apply_zero_one,
      airyKernel_eq_inner_tailTranslate]
    ring
  ext x y σ τ
  fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [goeAiryKernel_apply_zero_zero, tailSkewKernel_apply_zero_zero,
      (hasDerivAt_airyKernel_right x y).deriv]
    ring
  · exact h01 x y
  · rw [goeAiryKernel_apply_one_zero, tailSkewKernel_apply_one_zero, h01]
  · rw [goeAiryKernel_apply_one_one, tailSkewKernel_apply_one_one, integral_Ioi_airyKernel_left]
    ring

/-- The upper left entry of the matrix Airy kernel is the derivative of the upper right one in the
second variable. -/
theorem hasDerivAt_goeAiryKernel_zero_one (x y : ℝ) :
    HasDerivAt (fun y ↦ goeAiryKernel x y 0 1) (goeAiryKernel x y 0 0) y := by
  rw [goeAiryKernel_eq_tailSkewKernel]
  exact hasDerivAt_tailSkewKernel_zero_one superexponentialDecay_airyAi superexponentialDecay_airyAi
    Real.differentiable_airyAi Real.differentiable_airyAi superexponentialDecay_deriv_airyAi
    superexponentialDecay_deriv_airyAi 1 x y

/-- **The lower right entry of the matrix Airy kernel is a primitive of the upper right one** in the
first variable, minus the jump `sign(x - y) / 2` on the diagonal. -/
theorem goeAiryKernel_apply_one_one_eq_integral (x y : ℝ) : goeAiryKernel x y 1 1 =
    (∫ t in y..x, goeAiryKernel t y 0 1) - (SignType.sign (x - y) : ℝ) / 2 := by
  rw [goeAiryKernel_eq_tailSkewKernel]
  exact tailSkewKernel_apply_one_one_eq_integral superexponentialDecay_airyAi
    superexponentialDecay_airyAi 1 x y

/-- The matrix Airy kernel is skew: `K(y, x)ᵀ = -K(x, y)`. -/
theorem goeAiryKernel_transpose (x y : ℝ) : (goeAiryKernel y x)ᵀ = -goeAiryKernel x y := by
  rw [goeAiryKernel_eq_tailSkewKernel]
  exact tailSkewKernel_transpose superexponentialDecay_airyAi superexponentialDecay_airyAi
    Real.differentiable_airyAi Real.differentiable_airyAi superexponentialDecay_deriv_airyAi
    superexponentialDecay_deriv_airyAi 1 x y

/-- On the diagonal the matrix Airy kernel is the standard skew matrix times
`K_Ai(x, x) + ½ Ai(x) (1 - ∫ₓ^∞ Ai)`, the density of the points. -/
theorem goeAiryKernel_self (x : ℝ) : goeAiryKernel x x =
    (airyKernel x x + Real.airyAi x * (1 - ∫ t in Ioi x, Real.airyAi t) / 2) •
      !![0, 1; -1, 0] := by
  have h := goeAiryKernel_transpose x x
  have h₀ := congrFun₂ h 0 0
  have h₁ := congrFun₂ h 1 1
  rw [transpose_apply, Matrix.neg_apply] at h₀ h₁
  ext σ τ
  fin_cases σ <;> fin_cases τ <;>
    simp [goeAiryKernel_apply_zero_one, self_eq_neg.1 h₀, self_eq_neg.1 h₁]

/-- The entries of the matrix Airy kernel are measurable. -/
theorem measurable_goeAiryKernel (σ τ : Fin 2) :
    Measurable fun p : ℝ × ℝ ↦ goeAiryKernel p.1 p.2 σ τ := by
  rw [goeAiryKernel_eq_tailSkewKernel]
  have h := Real.differentiable_airyAi.continuous.measurable
  exact h.tailSkewKernel h 1 σ τ

/-- The entries of the matrix Airy kernel have a common bound on `[-R, R]²`. -/
theorem exists_forall_norm_goeAiryKernel_le (R : ℝ) :
    ∃ C, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ σ τ, ‖goeAiryKernel x y σ τ‖ ≤ C := by
  rw [goeAiryKernel_eq_tailSkewKernel]
  exact exists_forall_norm_tailSkewKernel_le superexponentialDecay_airyAi
    superexponentialDecay_airyAi superexponentialDecay_deriv_airyAi
    superexponentialDecay_deriv_airyAi 1 R

end TauCeti
