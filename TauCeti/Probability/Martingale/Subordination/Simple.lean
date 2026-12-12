/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Burkholder.Support
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Differential subordination for finite-range Hilbert-valued martingales

For two Hilbert-valued martingales with finite ranges through time `n`, domination of the
initial norm and jump norms gives the terminal `Lᵖ` bound with coefficient
`max p (Real.conjExponent p) - 1`, for every real `p > 1`. The Hilbert spaces may differ.
The measure may be infinite, with no sigma-finiteness assumption on the conditioning levels.
No range or subordination hypothesis is imposed after the terminal time.

The central analytic input is `TauCeti.burkholderU_add_le`. Its supporting vectors are
measurable functions of the preceding finite-range states. The two affine errors vanish by
`TauCeti.IsRelativeCondExp.integral_inner_sub_eq_zero`; finite-range integrability and
Hölder's inequality justify splitting their integrals.
`MeasureTheory.Martingale.integral_burkholderU_le_initial_of_subordinate_increments`
compares the terminal expected Burkholder function with its initial expectation. Initial
norm domination makes this a nonpositive integrable majorant for the terminal norm bound. Finally,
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

private theorem integrable_inner_increment_and_integral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : ℕ → Ω → E} (hu : Martingale u F μ) {i j : ℕ} (hij : i ≤ j)
    [SigmaFinite (μ.trim (F.le i))] {a : Ω → E}
    (ha : StronglyMeasurable[F i] a) (ha_top : MemLp a ∞ μ) :
    Integrable (fun ω ↦ inner ℝ (a ω) (u j ω - u i ω)) μ ∧
      ∫ ω, inner ℝ (a ω) (u j ω - u i ω) ∂μ = 0 := by
  have hint := ha_top.integrable_inner_of_holderConjugate (𝕜 := ℝ)
    (memLp_one_iff_integrable.2 ((hu.integrable j).sub (hu.integrable i)))
  have hce := ((hu.integrable j).isRelativeCondExp_condExp (hm := F.le i)).congr_right
    (hu.condExp_ae_eq hij)
  exact ⟨hint, hce.integral_inner_sub_eq_zero (𝕜 := ℝ)
    (hu.integrable j).sigmaIntegrable ha.aestronglyMeasurable⟩

private theorem integral_burkholderU_le_of_subordinate_increment_sigmaFinite
    (hf : Martingale f F μ) (hg : Martingale g F μ) {p : ℝ} (hp : 1 < p)
    {i j : ℕ} (hij : i ≤ j) [SigmaFinite (μ.trim (F.le i))]
    (hfi : (Set.range (f i)).Finite) (hfj : (Set.range (f j)).Finite)
    (hgi : (Set.range (g i)).Finite) (hgj : (Set.range (g j)).Finite)
    (hsub : ∀ᵐ ω ∂μ, ‖g j ω - g i ω‖ ≤ ‖f j ω - f i ω‖) :
    ∫ ω, burkholderU p ‖f j ω‖ ‖g j ω‖ ∂μ ≤
      ∫ ω, burkholderU p ‖f i ω‖ ‖g i ω‖ ∂μ := by
  let X := @StronglyMeasurable.toSimpleFunc Ω H (F i) _ _ _ (hf.stronglyAdapted i) hfi
  let Y := @StronglyMeasurable.toSimpleFunc Ω K (F i) _ _ _ (hg.stronglyAdapted i) hgi
  let S := @SimpleFunc.map Ω (H × K) (H × K) (F i)
    (fun z ↦ burkholderSlope p z.1 z.2) (@SimpleFunc.pair Ω H K (F i) X Y)
  have hS : (S : Ω → H × K) = fun ω ↦ burkholderSlope p (f i ω) (g i ω) := by
    simp only [S, SimpleFunc.coe_map, Function.comp_def, SimpleFunc.pair_apply,
      X, Y, StronglyMeasurable.coe_toSimpleFunc]
  have hSm : StronglyMeasurable[F i] (fun ω ↦ burkholderSlope p (f i ω) (g i ω)) :=
    hS ▸ S.stronglyMeasurable
  have hStop : MemLp (fun ω ↦ burkholderSlope p (f i ω) (g i ω)) ∞ μ := by
    have hm := ((S.toLargerSpace (F.le i)).stronglyMeasurable.memLp_iff_eq_top_or_integrable
      (S.toLargerSpace (F.le i)).finite_range (μ := μ)).2 (Or.inl rfl)
    simpa only [SimpleFunc.coe_toLargerSpace_eq, hS] using hm
  obtain ⟨hleft, hzeroF⟩ := hf.integrable_inner_increment_and_integral_eq_zero hij hSm.fst hStop.fst
  obtain ⟨hright, hzeroG⟩ :=
    hg.integrable_inner_increment_and_integral_eq_zero hij hSm.snd hStop.snd
  have hUi := StronglyMeasurable.integrable_comp₂_of_finite_range
    (op := fun x y ↦ burkholderU p ‖x‖ ‖y‖)
    ((hf.stronglyAdapted i).mono (F.le i)) ((hg.stronglyAdapted i).mono (F.le i))
    hfi hgi (hf.integrable i) (hg.integrable i) (by simp : burkholderU p ‖(0 : H)‖ ‖(0 : K)‖ = 0)
  have hUj := StronglyMeasurable.integrable_comp₂_of_finite_range
    (op := fun x y ↦ burkholderU p ‖x‖ ‖y‖)
    ((hf.stronglyAdapted j).mono (F.le j)) ((hg.stronglyAdapted j).mono (F.le j))
    hfj hgj (hf.integrable j) (hg.integrable j) (by simp : burkholderU p ‖(0 : H)‖ ‖(0 : K)‖ = 0)
  have hle := integral_mono_ae hUj ((hUi.add hleft).add hright) (hsub.mono fun ω hω ↦ by
    simpa only [add_sub_cancel, Pi.add_apply] using
      burkholderU_add_le hp (f i ω) (f j ω - f i ω) (g i ω) (g j ω - g i ω) hω)
  rw [integral_add' (hUi.add hleft) hright, integral_add' hUi hleft] at hle
  simpa only [hzeroF, hzeroG, add_zero] using hle

private theorem integral_burkholderU_le_of_subordinate_increment
    (hf : Martingale f F μ) (hg : Martingale g F μ) {p : ℝ} (hp : 1 < p)
    {i j : ℕ} (hij : i ≤ j)
    (hfi : (Set.range (f i)).Finite) (hfj : (Set.range (f j)).Finite)
    (hgi : (Set.range (g i)).Finite) (hgj : (Set.range (g j)).Finite)
    (hsub : ∀ᵐ ω ∂μ, ‖g j ω - g i ω‖ ≤ ‖f j ω - f i ω‖) :
    ∫ ω, burkholderU p ‖f j ω‖ ‖g j ω‖ ∂μ ≤
      ∫ ω, burkholderU p ‖f i ω‖ ‖g i ω‖ ∂μ := by
  by_cases hσ : SigmaFinite (μ.trim (F.le i))
  · exact hf.integral_burkholderU_le_of_subordinate_increment_sigmaFinite hg hp hij hfi hfj
      hgi hgj hsub
  · have hzeroF : f i =ᵐ[μ] 0 := by
      simpa only [condExp_of_not_sigmaFinite (F.le i) hσ] using
        (hf.condExp_ae_eq (le_refl i)).symm
    have hzeroG : g i =ᵐ[μ] 0 := by
      simpa only [condExp_of_not_sigmaFinite (F.le i) hσ] using
        (hg.condExp_ae_eq (le_refl i)).symm
    have hUi : (fun ω ↦ burkholderU p ‖f i ω‖ ‖g i ω‖) =ᵐ[μ] 0 := by
      filter_upwards [hzeroF, hzeroG] with ω hfω hgω
      simp [hfω, hgω]
    rw [integral_congr_ae hUi]
    simp only [Pi.zero_apply, integral_zero]
    apply integral_nonpos_of_ae
    filter_upwards [hsub, hzeroF, hzeroG] with ω hω hfω hgω
    simp only [hfω, hgω, Pi.zero_apply, sub_zero] at hω
    exact burkholderU_nonpos hp (norm_nonneg _) (norm_nonneg _) hω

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
      exact hf.integral_burkholderU_le_of_subordinate_increment hg hp j.le_succ
        (hfr j (by omega)) (hfr (j + 1) hjn) (hgr j (by omega)) (hgr (j + 1) hjn)
        (hsub j (by omega))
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
