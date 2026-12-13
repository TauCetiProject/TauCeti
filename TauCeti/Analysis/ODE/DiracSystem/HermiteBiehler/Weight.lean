/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Basic
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Argument
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Evolution of the real Dirac spectral weights

For each Dirac Hermite–Biehler function `E(t, ·)`, the inverse squared modulus
`|E(t, x)|⁻²` at a real spectral parameter `x` is the weight on the real line that defines
the norm of the de Branges space of `E(t, ·)`. We show that its change between two
nonnegative times `s` and `t` is `-2 ∫_s^t Re(q(r) / E(r, x)²) dr`, which gives the variation
of this weight in `t`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Interval InnerProductSpace Topology

namespace TauCeti

private theorem hasDerivAt_inv_norm_sq_of_dirac {E : ℝ → ℂ} {r x : ℝ} {q : ℂ}
    (hE : E r ≠ 0)
    (h : HasDerivAt E (-I * x * E r + q * conj (E r)) r) :
    HasDerivAt (fun s ↦ (‖E s‖ ^ 2)⁻¹) (-2 * (q / E r ^ 2).re) r := by
  -- Since `conj (E r) = ‖E r‖ ^ 2 / E r`, pairing the derivative with `E r` turns the
  -- `-I * x` term into a purely imaginary number and the potential term into
  -- `‖E r‖ ^ 4 * (q / E r ^ 2)`.
  have hc : conj (E r) = (‖E r‖ ^ 2 : ℝ) / E r := by
    rw [eq_div_iff hE, mul_comm, mul_conj', ofReal_pow]
  have hpair : (-I * x * E r + q * conj (E r)) * conj (E r) =
      (x * ‖E r‖ ^ 2 : ℝ) * -I + (‖E r‖ ^ 4 : ℝ) * (q / E r ^ 2) := by
    rw [hc]
    push_cast
    field_simp
  have key : ⟪E r, -I * x * E r + q * conj (E r)⟫_ℝ = ‖E r‖ ^ 4 * (q / E r ^ 2).re := by
    rw [real_inner_eq_re_inner, RCLike.inner_apply, hpair]
    simp [-ofReal_pow]
  convert h.norm_sq.inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hE)) using 1
  rw [key]
  field_simp

/-- For the (Neumann) Hermite–Biehler function `E = diracHermiteBiehler q` and a real spectral
parameter `x`, the change in `|E(·, x)|⁻²` between times `s` and `t` is the oriented integral
of its time derivative `-2 Re(q / E²)`. -/
theorem inv_norm_sq_diracHermiteBiehler_sub_eq_integral
    {q : ℝ → ℂ} {s t : ℝ} (hq : LocallyIntegrableOn q (Ici 0)) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : ℝ) :
    (‖diracHermiteBiehler q t x‖ ^ 2)⁻¹ - (‖diracHermiteBiehler q s x‖ ^ 2)⁻¹ =
      ∫ r in s..t, -2 * (q r / diracHermiteBiehler q r x ^ 2).re := by
  have hmax : 0 ≤ max s t := ht.trans (le_max_right _ _)
  have hmin : 0 ≤ min s t := le_min hs ht
  have hsub : uIcc s t ⊆ uIcc 0 (max s t) := by
    rw [uIcc_of_le hmax, uIcc]
    exact Icc_subset_Icc_left hmin
  have hac := (absolutelyContinuousOnInterval_diracHermiteBiehler hq x hmax).mono hsub
  have hw : AbsolutelyContinuousOnInterval
      (fun r ↦ (‖diracHermiteBiehler q r x‖ ^ 2)⁻¹) s t := by
    apply hac.comp_of_contDiffAt (φ := fun w ↦ (‖w‖ ^ 2)⁻¹)
    rintro _ ⟨r, hr, rfl⟩
    have hr₀ := (hsub hr : r ∈ uIcc 0 (max s t))
    have hne := diracHermiteBiehler_ne_zero
      (hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
      (uIcc_of_le hmax ▸ hr₀).1 (z := x) (by simp)
    have hC : ContDiff ℝ 1 (fun w : ℂ ↦ ‖w‖ ^ 2) := contDiff_norm_sq ℝ
    exact hC.contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  symm
  apply hw.integral_eq_sub_of_ae_hasDerivAt
  filter_upwards [ae_hasDerivAt_diracHermiteBiehler hq x hmax,
    Measure.ae_ne volume (max s t)] with r hr hrt hrI
  rw [uIoc] at hrI
  have hr' : r ∈ Ioo 0 (max s t) := ⟨hmin.trans_lt hrI.1, hrI.2.lt_of_ne hrt⟩
  exact hasDerivAt_inv_norm_sq_of_dirac
    (diracHermiteBiehler_ne_zero
      (hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc) hr'.1.le (by simp))
    (hr hr')

/-- For the Dirichlet Hermite–Biehler function `E~ = diracHermiteBiehlerDirichlet q` and a real
spectral parameter `x`, the change in `|E~(·, x)|⁻²` between times `s` and `t` is the oriented
integral of `-2 Re(q / E~²)`, the same law as for `diracHermiteBiehler`. -/
theorem inv_norm_sq_diracHermiteBiehlerDirichlet_sub_eq_integral
    {q : ℝ → ℂ} {s t : ℝ} (hq : LocallyIntegrableOn q (Ici 0)) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : ℝ) :
    (‖diracHermiteBiehlerDirichlet q t x‖ ^ 2)⁻¹ -
        (‖diracHermiteBiehlerDirichlet q s x‖ ^ 2)⁻¹ =
      ∫ r in s..t, -2 * (q r / diracHermiteBiehlerDirichlet q r x ^ 2).re := by
  have h := inv_norm_sq_diracHermiteBiehler_sub_eq_integral hq.neg hs ht x
  simp only [diracHermiteBiehler_neg_potential hq ht, diracHermiteBiehler_neg_potential hq hs,
    norm_mul, norm_I, one_mul] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro r hr
  have hr₀ : 0 ≤ r := (le_min hs ht).trans hr.1
  simp [diracHermiteBiehler_neg_potential hq hr₀, mul_pow]

end TauCeti
