/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Edge
public import TauCeti.MeasureTheory.Function.L2Space.HalfLineTranslate
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Kernel

/-!
# The Hermite functions and the Hermite kernel of the ensembles in the edge variable

The Hermite ensembles of size `n` are built from the Hermite functions
`TauCeti.Probability.hermiteEnsembleFunction n k`, for which the particles fill the interval
`[-2, 2]`. At the edge `2` of this interval the natural variable is `σ`, with `x = 2 + n^{-2/3} σ`.
This file expresses the Hermite functions of the ensemble and the Hermite kernel
`TauCeti.Probability.hermiteKernel n` in this variable by the edge-rescaled Hermite functions
`TauCeti.edgeHermiteFunction k n`. The formulas are identities at every finite size `n`. The kernel
is an integral along the diagonal
(`TauCeti.sum_dilatedHermiteFunction_mul_eq_integral_Ioi`), that is a sum of inner products of
translates of two functions in `L²(0, ∞)`.

## Main results

* `TauCeti.Probability.hermiteEnsembleFunction_two_add_rpow_mul`: the Hermite functions of the
  ensemble in the edge variable.
* `TauCeti.Probability.rpow_mul_hermiteKernel_edge_eq_inner`: the rescaled kernel in terms of inner
  products of translates of Hermite functions in `L²(0, ∞)`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §3.7.
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- **The Hermite functions of the ensemble in the edge variable**: at the point `2 + N^{-2/3} σ`
the `k`-th Hermite function of the ensemble of size `N` is `N^{1/6}` times the edge-rescaled Hermite
function. -/
theorem hermiteEnsembleFunction_two_add_rpow_mul (N k : ℕ) (σ : ℝ) :
    hermiteEnsembleFunction N k (2 + (N : ℝ) ^ (-(2 / 3 : ℝ)) * σ) =
      (N : ℝ) ^ (1 / 6 : ℝ) * edgeHermiteFunction k N σ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [hermiteEnsembleFunction_def]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hb : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have h1 : (N : ℝ) ^ (1 / 6 : ℝ) * ((N : ℝ) ^ (1 / 6 : ℝ) * √((N : ℝ) ^ (2 / 3 : ℝ))⁻¹) = 1 := by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le,
      ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    norm_num
  have h2 : ((N : ℝ) ^ (2 / 3 : ℝ))⁻¹ * (σ + (N : ℝ) ^ (2 / 3 : ℝ) * 2) =
      2 + (N : ℝ) ^ (-(2 / 3 : ℝ)) * σ := by
    rw [Real.rpow_neg hN0.le]
    field_simp
    ring
  rw [edgeHermiteFunction_eq_mul_dilatedHermiteFunction, dilatedHermiteFunction_mul
    (inv_nonneg.2 hb.le), h2, hermiteEnsembleFunction_eq_dilatedHermiteFunction]
  linear_combination -(dilatedHermiteFunction √(N / 2) k (2 + (N : ℝ) ^ (-(2 / 3 : ℝ)) * σ)) * h1

/-- **The rescaled kernel along the diagonal**: with the edge-rescaled Hermite functions `φ` and `χ`
of indices `n` and `n - 1`, `n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3})` is half the sum of the
inner products `⟪χ(· + σ), φ(· + σ')⟫` and `⟪φ(· + σ), χ(· + σ')⟫` in `L²(0, ∞)`, that is
`½ ∫₀^∞ (χ(σ + ζ) φ(σ' + ζ) + φ(σ + ζ) χ(σ' + ζ)) dζ`. -/
theorem rpow_mul_hermiteKernel_edge_eq_inner (n : ℕ) (σ σ' : ℝ) :
    (n : ℝ) ^ (-(2 / 3 : ℝ)) * hermiteKernel n (2 + σ * (n : ℝ) ^ (-(2 / 3 : ℝ)))
      (2 + σ' * (n : ℝ) ^ (-(2 / 3 : ℝ))) =
      (⟪tailTranslate (edgeHermiteFunction (n - 1) n) σ,
          tailTranslate (edgeHermiteFunction n n) σ'⟫ +
        ⟪tailTranslate (edgeHermiteFunction n n) σ,
          tailTranslate (edgeHermiteFunction (n - 1) n) σ'⟫) / 2 := by
  have hφ := superexponentialDecay_edgeHermiteFunction n n
  have hχ := superexponentialDecay_edgeHermiteFunction (n - 1) n
  rw [hχ.inner_tailTranslate_tailTranslate hφ, hφ.inner_tailTranslate_tailTranslate hχ,
    ← integral_add (((hχ.comp_add_const σ).mul (hφ.comp_add_const σ')).integrableOn_Ioi 0)
      (((hφ.comp_add_const σ).mul (hχ.comp_add_const σ')).integrableOn_Ioi 0)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [edgeHermiteFunction_def]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
  rw [Real.rpow_neg hn0.le, mul_comm σ, mul_comm σ', inv_mul_hermiteKernel_add_inv_mul n hb,
    sum_dilatedHermiteFunction_mul_eq_integral_Ioi (by positivity), ← integral_div]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [edgeHermiteFunction_eq_mul_dilatedHermiteFunction, add_right_comm _ ζ, add_comm ζ,
    mul_mul_mul_comm ((n : ℝ) ^ ((1 : ℝ) / 6)), ← mul_add]
  rw [← sq, rpow_one_div_six_sq_eq, mul_assoc 2, mul_div_cancel_left₀ _ two_ne_zero]

end TauCeti.Probability
