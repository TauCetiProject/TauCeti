/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Burkholder.Support
public import TauCeti.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SimpleFunc
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Majorant

/-!
# Differential subordination for finite-range Hilbert-valued martingales

For two Hilbert-valued martingales with finite ranges through time `n`, domination of the
initial norm and jump norms gives the terminal `Lᵖ` bound with coefficient
`max p (Real.conjExponent p) - 1`, for every real `p > 1`. The Hilbert spaces may differ.
The measure may be infinite; only the conditioning levels before `n` must be sigma-finite.
No range or subordination hypothesis is imposed after the terminal time.

The central analytic input is `TauCeti.burkholderU_add_le`. Its supporting vectors are
measurable functions of the preceding finite-range states. The two affine errors vanish by
`TauCeti.IsRelativeCondExp.integral_inner_sub_eq_zero`; finite-range integrability and
Hölder's inequality justify splitting their integrals. Finally,
`TauCeti.rpow_sub_mul_rpow_le_burkholderU` and
`MeasureTheory.MemLp.eLpNorm_le_mul_of_integral_majorant` give the norm bound.
The coefficient's optimality is not asserted here.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 344–353.
* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), pp. 75–94.
* The Tau Ceti contributors, [Earlier simple-martingale formalization]
  (https://github.com/TauCetiProject/TauCeti/pull/58935), source of the integrated affine
  support argument, adapted here to ordinary paths and finite-horizon hypotheses.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

private theorem integrable_burkholderU_finite_range {Ω H K : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup H] [NormedAddCommGroup K]
    {f : Ω → H} {g : Ω → K} (p : ℝ)
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hfr : (Set.range f).Finite) (hgr : (Set.range g).Finite)
    (hfi : Integrable f μ) (hgi : Integrable g μ) :
    Integrable (fun ω ↦ burkholderU p ‖f ω‖ ‖g ω‖) μ := by
  obtain ⟨X, rfl⟩ := hf.exists_simpleFunc_eq hfr
  obtain ⟨Y, rfl⟩ := hg.exists_simpleFunc_eq hgr
  exact ((SimpleFunc.integrable_iff_finMeasSupp.1 hfi).map₂
    (SimpleFunc.integrable_iff_finMeasSupp.1 hgi)
      (by simp : burkholderU p ‖(0 : H)‖ ‖(0 : K)‖ = 0)
      (op := fun x y ↦ burkholderU p ‖x‖ ‖y‖)).integrable

end TauCeti

namespace MeasureTheory.Martingale

open TauCeti

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Filtration ℕ m} {f : ℕ → Ω → H} {g : ℕ → Ω → K}

private theorem integral_burkholderU_le_of_subordinate_increment
    (hf : Martingale f F μ) (hg : Martingale g F μ) {p : ℝ} (hp : 1 < p)
    {i j : ℕ} (hij : i ≤ j) [SigmaFinite (μ.trim (F.le i))]
    (hfi : (Set.range (f i)).Finite) (hfj : (Set.range (f j)).Finite)
    (hgi : (Set.range (g i)).Finite) (hgj : (Set.range (g j)).Finite)
    (hsub : ∀ᵐ ω ∂μ, ‖g j ω - g i ω‖ ≤ ‖f j ω - f i ω‖) :
    ∫ ω, burkholderU p ‖f j ω‖ ‖g j ω‖ ∂μ ≤
      ∫ ω, burkholderU p ‖f i ω‖ ‖g i ω‖ ∂μ := by
  obtain ⟨X, hX⟩ := (hf.stronglyAdapted i).exists_simpleFunc_eq hfi
  obtain ⟨Y, hY⟩ := (hg.stronglyAdapted i).exists_simpleFunc_eq hgi
  let S := @SimpleFunc.map Ω (H × K) (H × K) (F i)
    (fun z ↦ burkholderSlope p z.1 z.2) (@SimpleFunc.pair Ω H K (F i) X Y)
  have hSm : StronglyMeasurable[F i] (fun ω ↦ burkholderSlope p (f i ω) (g i ω)) := by
    simpa only [S, SimpleFunc.coe_map, Function.comp_def, SimpleFunc.pair_apply, hX, hY] using
      S.stronglyMeasurable
  let S' := @SimpleFunc.comp Ω Ω (H × K) m (F i) S id (measurable_id'' (F.le i))
  have hStop : MemLp (fun ω ↦ burkholderSlope p (f i ω) (g i ω)) ∞ μ := by
    simpa only [S', S, SimpleFunc.coe_comp, Function.comp_def, id_eq, SimpleFunc.coe_map,
      SimpleFunc.pair_apply, hX, hY] using S'.memLp_top μ
  have hleft :=
    ((ContinuousLinearMap.fst ℝ H K).comp_memLp' hStop).integrable_inner_of_holderConjugate
      (𝕜 := ℝ) (memLp_one_iff_integrable.2 ((hf.integrable j).sub (hf.integrable i)))
  have hright :=
    ((ContinuousLinearMap.snd ℝ H K).comp_memLp' hStop).integrable_inner_of_holderConjugate
      (𝕜 := ℝ) (memLp_one_iff_integrable.2 ((hg.integrable j).sub (hg.integrable i)))
  simp only [Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Pi.sub_apply] at hleft hright
  have hceF := ((hf.integrable j).isRelativeCondExp_condExp (hm := F.le i)).congr_right
    (hf.condExp_ae_eq hij)
  have hceG := ((hg.integrable j).isRelativeCondExp_condExp (hm := F.le i)).congr_right
    (hg.condExp_ae_eq hij)
  have hzeroF := hceF.integral_inner_sub_eq_zero (𝕜 := ℝ)
    (hf.integrable j).sigmaIntegrable hSm.fst.aestronglyMeasurable
  have hzeroG := hceG.integral_inner_sub_eq_zero (𝕜 := ℝ)
    (hg.integrable j).sigmaIntegrable hSm.snd.aestronglyMeasurable
  have hUi := integrable_burkholderU_finite_range p
    ((hf.stronglyAdapted i).mono (F.le i)) ((hg.stronglyAdapted i).mono (F.le i))
    hfi hgi (hf.integrable i) (hg.integrable i)
  have hUj := integrable_burkholderU_finite_range p
    ((hf.stronglyAdapted j).mono (F.le j)) ((hg.stronglyAdapted j).mono (F.le j))
    hfj hgj (hf.integrable j) (hg.integrable j)
  have hle := integral_mono_ae hUj ((hUi.add hleft).add hright) (hsub.mono fun ω hω ↦ by
    simpa only [add_sub_cancel, Pi.add_apply] using
      burkholderU_add_le hp (f i ω) (f j ω - f i ω) (g i ω) (g j ω - g i ω) hω)
  rw [integral_add' (hUi.add hleft) hright, integral_add' hUi hleft] at hle
  simpa only [hzeroF, hzeroG, add_zero] using hle

/-- Along finite-range Hilbert-valued martingales with subordinate jumps through `n`,
the expected radial Burkholder function at `n` is at most its initial expectation.
Only the ranges through `n` and the conditioning levels before `n` are constrained. -/
theorem integral_burkholderU_le (hf : Martingale f F μ) (hg : Martingale g F μ)
    {p : ℝ} (hp : 1 < p) {n : ℕ}
    (hσ : ∀ j < n, SigmaFinite (μ.trim (F.le j)))
    (hfr : ∀ j ≤ n, (Set.range (f j)).Finite) (hgr : ∀ j ≤ n, (Set.range (g j)).Finite)
    (hsub : ∀ j < n, ∀ᵐ ω ∂μ, ‖g (j + 1) ω - g j ω‖ ≤ ‖f (j + 1) ω - f j ω‖) :
    ∫ ω, burkholderU p ‖f n ω‖ ‖g n ω‖ ∂μ ≤
      ∫ ω, burkholderU p ‖f 0 ω‖ ‖g 0 ω‖ ∂μ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    let := hσ n (by omega)
    exact (hf.integral_burkholderU_le_of_subordinate_increment hg hp n.le_succ
      (hfr n (by omega)) (hfr (n + 1) le_rfl) (hgr n (by omega)) (hgr (n + 1) le_rfl)
      (hsub n (by omega))).trans
      (ih (fun j hj ↦ hσ j (by omega)) (fun j hj ↦ hfr j (by omega))
        (fun j hj ↦ hgr j (by omega)) (fun j hj ↦ hsub j (by omega)))

/-- Domination of the initial norm and of jump norms through `n` implies the terminal
`Lᵖ` comparison with coefficient `max p (Real.conjExponent p) - 1`, for finite-range
Hilbert-valued martingales at every real `p > 1`. The measure may be infinite and the
Hilbert spaces may differ. Optimality of the coefficient is not part of this statement. -/
theorem eLpNorm_le_of_finite_range_differential_subordination
    (hf : Martingale f F μ) (hg : Martingale g F μ) {p : ℝ} (hp : 1 < p) {n : ℕ}
    (hσ : ∀ j < n, SigmaFinite (μ.trim (F.le j)))
    (hfr : ∀ j ≤ n, (Set.range (f j)).Finite) (hgr : ∀ j ≤ n, (Set.range (g j)).Finite)
    (h₀ : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ ‖f 0 ω‖)
    (hsub : ∀ j < n, ∀ᵐ ω ∂μ, ‖g (j + 1) ω - g j ω‖ ≤ ‖f (j + 1) ω - f j ω‖) :
    eLpNorm (g n) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f n) (.ofReal p) μ := by
  have hb : 0 ≤ max p (Real.conjExponent p) - 1 :=
    sub_nonneg.mpr (le_max_of_le_left hp.le)
  let C : ℝ≥0 := .mk (max p (Real.conjExponent p) - 1) hb
  obtain ⟨X, hX⟩ := ((hf.stronglyAdapted n).mono (F.le n)).exists_simpleFunc_eq (hfr n le_rfl)
  obtain ⟨Y, hY⟩ := ((hg.stronglyAdapted n).mono (F.le n)).exists_simpleFunc_eq (hgr n le_rfl)
  have hfm : MemLp (f n) (.ofReal p) μ := by
    rw [← hX]
    exact (SimpleFunc.memLp_iff_integrable ENNReal.ofReal_ne_top).2 (hX.symm ▸ hf.integrable n)
  have hgm : MemLp (g n) (.ofReal p) μ := by
    rw [← hY]
    exact (SimpleFunc.memLp_iff_integrable ENNReal.ofReal_ne_top).2 (hY.symm ▸ hg.integrable n)
  have hUi := integrable_burkholderU_finite_range p
    ((hf.stronglyAdapted n).mono (F.le n)) ((hg.stronglyAdapted n).mono (F.le n))
    (hfr n le_rfl) (hgr n le_rfl) (hf.integrable n) (hg.integrable n)
  have hnorm := hfm.eLpNorm_le_mul_of_integral_majorant hgm ENNReal.ofReal_ne_top (C := C) hUi
    (.of_forall fun ω ↦ by
      simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), C, NNReal.coe_mk] using
        rpow_sub_mul_rpow_le_burkholderU hp (norm_nonneg (f n ω)) (norm_nonneg (g n ω)))
    ((hf.integral_burkholderU_le hg hp hσ hfr hgr hsub).trans
      (integral_nonpos_of_ae (h₀.mono fun ω hω ↦
        burkholderU_nonpos hp (norm_nonneg _) (norm_nonneg _) hω)))
  simpa only [ENNReal.coe_nnreal_eq, C, NNReal.coe_mk] using hnorm

end MeasureTheory.Martingale
