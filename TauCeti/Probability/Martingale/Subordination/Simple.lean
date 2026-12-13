/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Subordination.Hilbert
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Differential subordination for finite-range Hilbert-valued martingales

For two Hilbert-valued martingales with finite ranges through time `n`, domination of the
initial norm and jump norms gives the terminal `Lᵖ` bound with coefficient
`max p (Real.conjExponent p) - 1`, for every real `p > 1`. The Hilbert spaces may differ.
The measure may be infinite, with no sigma-finiteness assumption on the conditioning levels.
No range or subordination hypothesis is imposed after the terminal time.

The one-step estimate is the general
`MeasureTheory.Martingale.integral_burkholderU_le_of_subordinate_increment`, applied using
finite-range integrability to obtain Lᵖ membership.
`MeasureTheory.Martingale.integral_burkholderU_le_initial_of_subordinate_increments`
compares the terminal expected Burkholder function with its initial expectation. Initial
norm domination makes this an integrable majorant with nonpositive integral for the terminal
norm bound. Finally,
`TauCeti.rpow_sub_mul_rpow_le_burkholderU` and
`MeasureTheory.MemLp.eLpNorm_le_mul_of_ae_le_majorant_of_integral_nonpos` give the norm bound.
The coefficient's optimality is not asserted here.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 344–353.
* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), pp. 75–94.
* The Tau Ceti contributors, [Earlier simple-martingale formalization][earlier], source of
  the integrated affine support argument, adapted here to ordinary paths and finite-horizon
  hypotheses.

[earlier]: https://github.com/TauCetiProject/TauCeti/pull/58935
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory.Martingale

open TauCeti

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Filtration ℕ m} {f : ℕ → Ω → H} {g : ℕ → Ω → K}

/-- Along finite-range Hilbert-valued martingales with subordinate jumps through `n`,
the expected radial Burkholder function at `n` is at most its initial expectation.
The exponent satisfies `p > 1`; only the ranges through `n` are constrained. No
sigma-finiteness assumption is needed on the ambient or conditioning measures. -/
theorem integral_burkholderU_le_initial_of_subordinate_increments
    (hf : Martingale f F μ) (hg : Martingale g F μ)
    {p : ℝ} (hp : 1 < p) {n : ℕ}
    (hfr : ∀ j ≤ n, (Set.range (f j)).Finite) (hgr : ∀ j ≤ n, (Set.range (g j)).Finite)
    (hsub : ∀ j < n, ∀ᵐ ω ∂μ, ‖g (j + 1) ω - g j ω‖ ≤ ‖f (j + 1) ω - f j ω‖) :
    ∫ ω, burkholderU p ‖f n ω‖ ‖g n ω‖ ∂μ ≤
      ∫ ω, burkholderU p ‖f 0 ω‖ ‖g 0 ω‖ ∂μ := by
  have hanti : AntitoneOn (fun j ↦ ∫ ω, burkholderU p ‖f j ω‖ ‖g j ω‖ ∂μ) (Set.Iic n) :=
    antitoneOn_of_succ_le Set.ordConnected_Iic fun j _ _ hj ↦ by
      have hjn : j + 1 ≤ n := hj
      have hfj : MemLp (f (j + 1)) (.ofReal p) μ :=
        (((hf.stronglyAdapted (j + 1)).mono (F.le (j + 1))).memLp_iff_eq_top_or_integrable
          (hfr (j + 1) hjn)).2 (Or.inr (hf.integrable (j + 1)))
      have hgj : MemLp (g (j + 1)) (.ofReal p) μ :=
        (((hg.stronglyAdapted (j + 1)).mono (F.le (j + 1))).memLp_iff_eq_top_or_integrable
          (hgr (j + 1) hjn)).2 (Or.inr (hg.integrable (j + 1)))
      exact hf.integral_burkholderU_le_of_subordinate_increment hg hp j.le_succ
        hfj hgj (hsub j (by omega))
  exact hanti (by simp) (by simp) (Nat.zero_le n)

/-- Domination of the initial norm and of jump norms through `n` implies the terminal
`Lᵖ` comparison with coefficient `max p (Real.conjExponent p) - 1`, for finite-range
Hilbert-valued martingales at every real `p > 1`. The measure may be infinite and the
Hilbert spaces may differ. The conditioning measures need not be sigma-finite.
Optimality of the coefficient is not part of this statement. -/
theorem eLpNorm_le_of_finite_range_differential_subordination
    (hf : Martingale f F μ) (hg : Martingale g F μ) {p : ℝ} (hp : 1 < p) {n : ℕ}
    (hfr : ∀ j ≤ n, (Set.range (f j)).Finite) (hgr : ∀ j ≤ n, (Set.range (g j)).Finite)
    (h₀ : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ ‖f 0 ω‖)
    (hsub : ∀ j < n, ∀ᵐ ω ∂μ, ‖g (j + 1) ω - g j ω‖ ≤ ‖f (j + 1) ω - f j ω‖) :
    eLpNorm (g n) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f n) (.ofReal p) μ := by
  have hb : 0 ≤ max p (Real.conjExponent p) - 1 :=
    sub_nonneg.mpr (le_max_of_le_left hp.le)
  let C : ℝ≥0 := .mk (max p (Real.conjExponent p) - 1) hb
  have hfm : MemLp (f n) (.ofReal p) μ :=
    (((hf.stronglyAdapted n).mono (F.le n)).memLp_iff_eq_top_or_integrable
      (hfr n le_rfl)).2 (Or.inr (hf.integrable n))
  have hUi := StronglyMeasurable.integrable_comp₂_of_finite_range
    (op := fun x y ↦ burkholderU p ‖x‖ ‖y‖)
    ((hf.stronglyAdapted n).mono (F.le n)) ((hg.stronglyAdapted n).mono (F.le n))
    (hfr n le_rfl) (hgr n le_rfl) (hf.integrable n) (hg.integrable n)
      (by simp : burkholderU p ‖(0 : H)‖ ‖(0 : K)‖ = 0)
  have hnorm := hfm.eLpNorm_le_mul_of_ae_le_majorant_of_integral_nonpos
    ((hg.stronglyAdapted n).mono (F.le n)).aestronglyMeasurable ENNReal.ofReal_ne_top (C := C) hUi
    (.of_forall fun ω ↦ by
      simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), C, NNReal.coe_mk] using
        rpow_sub_mul_rpow_le_burkholderU hp (norm_nonneg (f n ω)) (norm_nonneg (g n ω)))
    ((hf.integral_burkholderU_le_initial_of_subordinate_increments hg hp hfr hgr hsub).trans
      (integral_nonpos_of_ae (h₀.mono fun ω hω ↦
        burkholderU_nonpos hp (norm_nonneg _) (norm_nonneg _) hω)))
  simpa only [ENNReal.coe_nnreal_eq, C, NNReal.coe_mk] using hnorm

end MeasureTheory.Martingale
