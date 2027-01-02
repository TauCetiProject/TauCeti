/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Edge
public import TauCeti.Probability.Pfaffian.TailKernel
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Pfaffian
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Edge.Basic

/-!
# The matrix kernel of the Hermite ensemble at `β = 1` in the edge variables

The Hermite ensemble at `β = 1` with `N = 2m` particles, the law of the unordered eigenvalues of the
Gaussian orthogonal ensemble (GOE), is Pfaffian with the matrix kernel
`TauCeti.Probability.goeKernel m`. Its particles fill the interval `[-2, 2]`. This file computes the
kernel rescaled about the edge `2` with step `N^{-2/3}`, `TauCeti.Probability.goeRescaledKernel`, at
every finite size `N = 2m > 0`: in terms of the edge-rescaled Hermite functions `φ` and `χ` of
indices `N` and `N - 1` (`TauCeti.edgeHermiteFunction`), it is the kernel
`TauCeti.tailSkewKernel φ χ γ` with `γ = ½ ∫ φ`. The size `N = 0` is excluded: there the step is
`0`, and the jump of the lower right entry on the diagonal is lost.

For the upper right entry this is the formula for the Hermite kernel as an integral along the
diagonal (`TauCeti.Probability.rpow_mul_hermiteKernel_edge_eq_inner`), together with the rank-one
term `m φ₂ₘ₋₁(x) (ε φ₂ₘ)(y)` of the GOE kernel. The other entries are determined by this one,
`S(x, y)`: the upper left entry is its derivative `∂_y S(x, y)`, the lower left entry is `-S(y, x)`,
and the lower right entry is its primitive `∫_y^x S(t, y) dt` minus the jump `sign(x - y) / 2`.

## Main results

* `TauCeti.Probability.goeRescaledKernel_edge_eq_tailSkewKernel`: the matrix kernel of size
  `2m > 0` in the edge variables.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.9.
* C. A. Tracy, H. Widom, *Matrix kernels for the Gaussian orthogonal and symplectic ensembles*,
  Ann. Inst. Fourier 55 (2005), 2197–2207.
-/

public section

open MeasureTheory Set Matrix

namespace TauCeti.Probability

variable {m : ℕ}

/-- The upper right entry of the GOE kernel in the edge variables. -/
private theorem goeRescaledKernel_edge_zero_one (m : ℕ) (x y : ℝ) :
    goeRescaledKernel m 2 (((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) x y 0 1 =
      tailSkewKernel (edgeHermiteFunction (2 * m) (2 * m))
        (edgeHermiteFunction (2 * m - 1) (2 * m))
        ((∫ σ, edgeHermiteFunction (2 * m) (2 * m) σ) / 2) x y 0 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [tailSkewKernel_apply_zero_one, (superexponentialDecay_edgeHermiteFunction
      _ _).inner_tailTranslate_tailTranslate (superexponentialDecay_edgeHermiteFunction _ _)]
    simp [goeRescaledKernel_apply, edgeHermiteFunction_def]
  have hN0 : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hi : Integrable (edgeHermiteFunction (2 * m) (2 * m)) := by
    rw [funext (edgeHermiteFunction_eq_mul_dilatedHermiteFunction _ _)]
    exact ((integrable_dilatedHermiteFunction _ _).comp_add_right _).const_mul _
  -- the Hermite kernel
  have h1 := rpow_mul_hermiteKernel_edge_eq_inner (2 * m) x y
  rw [mul_comm x, mul_comm y] at h1
  -- the rank-one term
  have h2 : meanPrimitive (hermiteEnsembleFunction (2 * m) (2 * m))
      (2 + ((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * y) =
      ((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * (((2 * m : ℕ) : ℝ) ^ (1 / 6 : ℝ) *
        ((∫ σ, edgeHermiteFunction (2 * m) (2 * m) σ) / 2 -
          ∫ σ in Ioi y, edgeHermiteFunction (2 * m) (2 * m) σ)) := by
    have h0 := congrFun (meanPrimitive_const_smul (((2 * m : ℕ) : ℝ) ^ (1 / 6 : ℝ))
      (edgeHermiteFunction (2 * m) (2 * m))) y
    simp only [Pi.smul_def, smul_eq_mul] at h0
    simp only [meanPrimitive_add_mul _ _ (Real.rpow_pos_of_pos hN0 _).ne',
      hermiteEnsembleFunction_two_add_rpow_mul, h0]
    rw [hi.meanPrimitive_eq_setIntegral_Iic,
      ← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn (b := y)]
    ring
  -- the powers of the size cancel
  have h3 : ((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * m * ((2 * m : ℕ) : ℝ) ^ (1 / 6 : ℝ) *
      (((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * ((2 * m : ℕ) : ℝ) ^ (1 / 6 : ℝ)) = 1 / 2 := by
    have h4 : ((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * ((2 * m : ℕ) : ℝ) ^ (1 / 6 : ℝ) *
        (((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * ((2 * m : ℕ) : ℝ) ^ (1 / 6 : ℝ)) =
          ((2 * m : ℕ) : ℝ)⁻¹ := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_neg_one]
      norm_num
    have h5 : (m : ℝ) * ((2 * m : ℕ) : ℝ)⁻¹ = 1 / 2 := by
      push_cast
      field_simp
    linear_combination (m : ℝ) * h4 + h5
  simp only [goeRescaledKernel_apply, goeKernel_apply_zero_one, cons_val_zero, cons_val_one,
    mul_one]
  rw [mul_add, h1, hermiteEnsembleFunction_two_add_rpow_mul, h2, tailSkewKernel_apply_zero_one]
  linear_combination edgeHermiteFunction (2 * m - 1) (2 * m) x *
    ((∫ σ, edgeHermiteFunction (2 * m) (2 * m) σ) / 2 -
          ∫ σ in Ioi y, edgeHermiteFunction (2 * m) (2 * m) σ) * h3

/-- **The matrix kernel of the GOE in the edge variables.** For size `N = 2m > 0`, the matrix kernel
of the GOE, rescaled about the edge `2` with step `N^{-2/3}`, is the skew kernel
`TauCeti.tailSkewKernel φ χ γ` of the edge-rescaled Hermite functions `φ` and `χ` of indices `N` and
`N - 1`, with `γ = ½ ∫ φ`. -/
theorem goeRescaledKernel_edge_eq_tailSkewKernel (hm : m ≠ 0) :
    goeRescaledKernel m 2 (((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) =
      tailSkewKernel (edgeHermiteFunction (2 * m) (2 * m))
        (edgeHermiteFunction (2 * m - 1) (2 * m))
        ((∫ σ, edgeHermiteFunction (2 * m) (2 * m) σ) / 2) := by
  have h01 := goeRescaledKernel_edge_zero_one m
  have hφ := superexponentialDecay_edgeHermiteFunction (2 * m) (2 * m)
  have hχ := superexponentialDecay_edgeHermiteFunction (2 * m - 1) (2 * m)
  funext x y
  ext σ τ
  fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · refine (hasDerivAt_goeRescaledKernel_zero_one m _ _ x y).unique ?_
    simp only [h01]
    exact hasDerivAt_tailSkewKernel_zero_one hφ hχ (differentiable_edgeHermiteFunction _ _)
      (differentiable_edgeHermiteFunction _ _) (superexponentialDecay_deriv_edgeHermiteFunction _ _)
      (superexponentialDecay_deriv_edgeHermiteFunction _ _) _ x y
  · exact h01 x y
  · rw [goeRescaledKernel_apply_one_zero, h01, tailSkewKernel_apply_one_zero]
  · have hstep : 0 < ((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
    rw [goeRescaledKernel_apply_one_one_eq_integral, sign_mul, sign_pos hstep, one_mul,
      tailSkewKernel_apply_one_one_eq_integral hφ hχ]
    simp only [h01]

end TauCeti.Probability
