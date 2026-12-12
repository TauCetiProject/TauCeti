/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Burkholder.Support
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Differential subordination for simple Hilbert-valued martingales

For simple martingales in two possibly different Hilbert spaces, domination of the initial
norm and of each jump norm gives the sharp terminal estimate with coefficient
`max p (Real.conjExponent p) - 1`, for every `1 < p < ∞`. The ambient measure may be infinite;
the filtration is sigma-finite at each conditioning level.

The expected radial Burkholder function decreases at each subordinate step. Its affine
support has predictable coefficients, so the two linear error terms have zero integral.
Integrable simple functions have finite-measure support; this makes all the radial and
supporting expressions integrable without growth or continuity assumptions on the support.
Real and complex Hilbert spaces are covered by their underlying real inner products.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 344–353.
* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), pp. 75–94.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [InnerProductSpace ℝ K] [CompleteSpace K] in
private theorem integrable_burkholderU_simple (p : ℝ) (f : SimpleFunc Ω H) (g : SimpleFunc Ω K)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ burkholderU p ‖f ω‖ ‖g ω‖) μ := by
  exact ((SimpleFunc.integrable_iff_finMeasSupp.1 hf).map₂
    (SimpleFunc.integrable_iff_finMeasSupp.1 hg) (by simp : burkholderU p ‖(0 : H)‖ ‖(0 : K)‖ = 0)
      (op := fun x y ↦ burkholderU p ‖x‖ ‖y‖)).integrable

omit [CompleteSpace H] [CompleteSpace K] in
private theorem stronglyMeasurable_burkholderSlope_simple {m₀ : MeasurableSpace Ω}
    (p : ℝ) (f : @SimpleFunc Ω m H) (g : @SimpleFunc Ω m K)
    (hf : StronglyMeasurable[m₀] f)
    (hg : StronglyMeasurable[m₀] g) :
    StronglyMeasurable[m₀] (fun ω ↦ burkholderSlope p (f ω) (g ω)) := by
  -- Represent the finite-range states using the conditioning sigma-algebra, so an arbitrary
  -- function of their joint values is strongly measurable without continuity of the slope.
  let F : @SimpleFunc Ω m₀ H := ⟨f, fun _ ↦
    hf.measurableSet_eq_fun stronglyMeasurable_const, @SimpleFunc.finite_range Ω H m f⟩
  let G : @SimpleFunc Ω m₀ K := ⟨g, fun _ ↦
    hg.measurableSet_eq_fun stronglyMeasurable_const, @SimpleFunc.finite_range Ω K m g⟩
  let S := (F.pair G).map (fun z : H × K ↦ burkholderSlope p z.1 z.2)
  have heq : ⇑S = (fun ω ↦ burkholderSlope p (f ω) (g ω)) := rfl
  rw [← heq]
  exact S.stronglyMeasurable

private theorem integral_burkholderU_simple_step {p : ℝ} (hp : 1 < p)
    {ℱ : Filtration ℕ m} [SigmaFiniteFiltration μ ℱ]
    {f : ℕ → SimpleFunc Ω H} {g : ℕ → SimpleFunc Ω K}
    (hf : Martingale (fun i ↦ ⇑(f i)) ℱ μ) (hg : Martingale (fun i ↦ ⇑(g i)) ℱ μ)
    {i j : ℕ} (hij : i ≤ j)
    (hsub : ∀ᵐ ω ∂μ, ‖g j ω - g i ω‖ ≤ ‖f j ω - f i ω‖) :
    ∫ ω, burkholderU p ‖f j ω‖ ‖g j ω‖ ∂μ ≤
      ∫ ω, burkholderU p ‖f i ω‖ ‖g i ω‖ ∂μ := by
  let S := ((f i).pair (g i)).map (fun z ↦ burkholderSlope p z.1 z.2)
  have hS : S.FinMeasSupp μ :=
    ((SimpleFunc.integrable_iff_finMeasSupp.1 (hf.integrable i)).pair
      (SimpleFunc.integrable_iff_finMeasSupp.1 (hg.integrable i))).map (by simp)
  have hF : (f j - f i).FinMeasSupp μ := SimpleFunc.integrable_iff_finMeasSupp.1 (by
    simpa only [FunLike.coe_sub] using (hf.integrable j).sub (hf.integrable i))
  have hG : (g j - g i).FinMeasSupp μ := SimpleFunc.integrable_iff_finMeasSupp.1 (by
    simpa only [FunLike.coe_sub] using (hg.integrable j).sub (hg.integrable i))
  have hleft : Integrable (fun ω ↦ ⟪(burkholderSlope p (f i ω) (g i ω)).1,
      f j ω - f i ω⟫) μ :=
    ((hS.map (g := Prod.fst) rfl).map₂ hF (op := fun x y ↦ ⟪x, y⟫) (by simp)).integrable
  have hright : Integrable (fun ω ↦ ⟪(burkholderSlope p (f i ω) (g i ω)).2,
      g j ω - g i ω⟫) μ :=
    ((hS.map (g := Prod.snd) rfl).map₂ hG (op := fun x y ↦ ⟪x, y⟫) (by simp)).integrable
  have hSm : StronglyMeasurable[ℱ i] (fun ω ↦ burkholderSlope p (f i ω) (g i ω)) :=
    stronglyMeasurable_burkholderSlope_simple (m₀ := ℱ i) p (f i) (g i)
      (hf.stronglyAdapted i) (hg.stronglyAdapted i)
  have hzeroF := (hf.martingaleOnCover.isRelativeCondExp hij).integral_inner_sub_eq_zero
    (𝕜 := ℝ) (hf.martingaleOnCover.sigmaIntegrable hij) hSm.fst.aestronglyMeasurable
  have hzeroG := (hg.martingaleOnCover.isRelativeCondExp hij).integral_inner_sub_eq_zero
    (𝕜 := ℝ) (hg.martingaleOnCover.sigmaIntegrable hij) hSm.snd.aestronglyMeasurable
  have hUi := integrable_burkholderU_simple p (f i) (g i) (hf.integrable i) (hg.integrable i)
  have hUj := integrable_burkholderU_simple p (f j) (g j) (hf.integrable j) (hg.integrable j)
  have hle := integral_mono_ae hUj ((hUi.add hleft).add hright) (hsub.mono fun ω hω ↦ by
    simpa only [add_sub_cancel, Pi.add_apply] using
      burkholderU_add_le hp (f i ω) (f j ω - f i ω) (g i ω) (g j ω - g i ω) hω)
  rw [integral_add' (hUi.add hleft) hright, integral_add' hUi hleft] at hle
  simpa only [hzeroF, hzeroG, add_zero] using hle

end TauCeti

namespace MeasureTheory.Martingale

open TauCeti

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {ℱ : Filtration ℕ m} [SigmaFiniteFiltration μ ℱ]
  {f : ℕ → SimpleFunc Ω H} {g : ℕ → SimpleFunc Ω K}

/-- Along two simple Hilbert-valued martingales with subordinate jumps through time `n`,
the expected radial Burkholder function at `n` is at most its initial expectation.
The Hilbert spaces may differ, and the ambient measure need not be finite. -/
theorem integral_burkholderU_le (hf : Martingale (fun i ↦ ⇑(f i)) ℱ μ)
    (hg : Martingale (fun i ↦ ⇑(g i)) ℱ μ) {p : ℝ} (hp : 1 < p) {n : ℕ}
    (hsub : ∀ j < n, ∀ᵐ ω ∂μ, ‖g (j + 1) ω - g j ω‖ ≤ ‖f (j + 1) ω - f j ω‖) :
    ∫ ω, burkholderU p ‖f n ω‖ ‖g n ω‖ ∂μ ≤
      ∫ ω, burkholderU p ‖f 0 ω‖ ‖g 0 ω‖ ∂μ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (integral_burkholderU_simple_step hp hf hg n.le_succ (hsub n (by omega))).trans
      (ih (fun j hj ↦ hsub j (by omega)))

/-- **Sharp differential subordination for simple martingales.** Domination of the initial
norm and of every jump norm through `n` implies the terminal `Lᵖ` bound with coefficient
`p★ - 1`, where `p★ = max p (Real.conjExponent p)`. This includes arbitrary atom masses,
zero measure, and infinite sigma-finite conditioning levels, in two possibly different
real or complex Hilbert spaces. -/
theorem eLpNorm_le_of_simple_differential_subordination
    (hf : Martingale (fun i ↦ ⇑(f i)) ℱ μ) (hg : Martingale (fun i ↦ ⇑(g i)) ℱ μ)
    {p : ℝ} (hp : 1 < p) {n : ℕ}
    (h₀ : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ ‖f 0 ω‖)
    (hsub : ∀ j < n, ∀ᵐ ω ∂μ, ‖g (j + 1) ω - g j ω‖ ≤ ‖f (j + 1) ω - f j ω‖) :
    eLpNorm (g n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (max p (Real.conjExponent p) - 1) *
        eLpNorm (f n) (ENNReal.ofReal p) μ := by
  have hp₀ : 0 < p := by linarith
  have hq₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hb : 0 ≤ max p (Real.conjExponent p) - 1 :=
    sub_nonneg.mpr (le_max_of_le_left hp.le)
  have hfm : MemLp (f n) (ENNReal.ofReal p) μ :=
    (SimpleFunc.memLp_iff_integrable ENNReal.ofReal_ne_top).2 (hf.integrable n)
  have hgm : MemLp (g n) (ENNReal.ofReal p) μ :=
    (SimpleFunc.memLp_iff_integrable ENNReal.ofReal_ne_top).2 (hg.integrable n)
  have hfi := hfm.integrable_norm_rpow hq₀ ENNReal.ofReal_ne_top
  have hgi := hgm.integrable_norm_rpow hq₀ ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hp₀.le] at hfi hgi
  have hUi := integrable_burkholderU_simple p (f n) (g n) (hf.integrable n) (hg.integrable n)
  have hmoment : (∫ ω, ‖g n ω‖ ^ p ∂μ) ≤
      (max p (Real.conjExponent p) - 1) ^ p * ∫ ω, ‖f n ω‖ ^ p ∂μ := by
    have hmajor := integral_mono (hgi.sub (hfi.const_mul _)) hUi
      (fun ω ↦ rpow_sub_mul_rpow_le_burkholderU hp (norm_nonneg _) (norm_nonneg _))
    simp only [Pi.sub_apply] at hmajor
    rw [integral_sub hgi (hfi.const_mul _), integral_const_mul] at hmajor
    have hzero := integral_nonpos_of_ae (h₀.mono fun ω hω ↦
      burkholderU_nonpos hp (norm_nonneg _) (norm_nonneg _) hω)
    exact sub_nonpos.mp (hmajor.trans ((hf.integral_burkholderU_le hg hp hsub).trans hzero))
  have hnormF := hfm.eLpNorm_rpow_toReal_eq_enorm_integral
    (𝕜 := ℝ) hq₀ ENNReal.ofReal_ne_top
  have hnormG := hgm.eLpNorm_rpow_toReal_eq_enorm_integral
    (𝕜 := ℝ) hq₀ ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hp₀.le] at hnormF hnormG
  apply (ENNReal.rpow_le_rpow_iff hp₀).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, hnormF, hnormG]
  simpa [ENNReal.toReal_ofReal hp₀.le,
    Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hb _), ENNReal.ofReal_rpow_of_nonneg hb hp₀.le] using
    ENNReal.ofReal_le_ofReal hmoment

end MeasureTheory.Martingale
