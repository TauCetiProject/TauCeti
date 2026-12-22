/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Burkholder.Slope
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.MeasureTheory.Integral.Burkholder
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Differential subordination in Hilbert spaces

For two Hilbert-valued martingales on a cover, domination of the initial norm and
the jump norms gives the terminal Lᵖ estimate with coefficient
`max p (Real.conjExponent p) - 1`, for every real `p > 1`.
The Hilbert spaces may differ and the measure may be infinite. No Lᵖ membership
or finite-range assumption is made.

The affine Burkholder support has conjugate-exponent integrability. Its pairings
with the two martingale increments are integrable and have integral zero. Thus the
expected Burkholder function decreases at each subordinate step. Its radial
majorization yields the terminal estimate. The finite interval may lie in either
natural or integer time.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 344–353, with the corrected jump comparison in the authors' errata.
* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), pp. 75–94.
* The Tau Ceti contributors, [Finite-range Hilbert subordination]
  (https://github.com/TauCetiProject/TauCeti/pull/59003), source of the integrated
  affine-support argument, extended here using `MeasureTheory.MemLp.burkholderSlope`
  and `MeasureTheory.MemLp.integrable_burkholderU`.
-/

public section

open MeasureTheory Order
open scoped ENNReal NNReal

namespace TauCeti.MartingaleOnCover

variable {Ω H K ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

section Preorder

variable [Preorder ι] {ℱ : Filtration ι m} {f : ι → Ω → H} {g : ι → Ω → K}

/-- The expected radial Burkholder function decreases over a subordinate increment
of two Hilbert-valued martingales on a cover. Only the later values need to be
assumed in Lᵖ, and only the earlier conditioning level must be sigma-finite. -/
theorem integral_burkholderU_le_of_subordinate_increment
    (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ)
    {i j : ι} (hij : i ≤ j) [SigmaFinite (μ.trim (ℱ.le i))]
    {p : ℝ} (hp : 1 < p) (hfj : MemLp (f j) (.ofReal p) μ)
    (hgj : MemLp (g j) (.ofReal p) μ)
    (hsub : ∀ᵐ ω ∂μ, ‖g j ω - g i ω‖ ≤ ‖f j ω - f i ω‖) :
    ∫ ω, burkholderU p ‖f j ω‖ ‖g j ω‖ ∂μ ≤
      ∫ ω, burkholderU p ‖f i ω‖ ‖g i ω‖ ∂μ := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hfi := hf.memLp_of_le hij hp1 hfj
  have hgi := hg.memLp_of_le hij hp1 hgj
  have : (ENNReal.ofReal (Real.conjExponent p)).HolderConjugate (.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  have hS := hfi.burkholderSlope hgi hp
  have hSm : StronglyMeasurable[ℱ i] (fun ω ↦ burkholderSlope p (f i ω) (g i ω)) := by
    let : MeasurableSpace Ω := ℱ i
    exact (hf.stronglyAdapted i).burkholderSlope (hg.stronglyAdapted i) hp
  have hleft := hS.fst.integrable_inner_of_holderConjugate (𝕜 := ℝ) (hfj.sub hfi)
  have hright := hS.snd.integrable_inner_of_holderConjugate (𝕜 := ℝ) (hgj.sub hgi)
  simp only [Pi.sub_apply] at hleft hright
  have hzeroF := (hf.isRelativeCondExp hij).integral_inner_sub_eq_zero (𝕜 := ℝ)
    (hf.sigmaIntegrable hij) hSm.fst.aestronglyMeasurable
  have hzeroG := (hg.isRelativeCondExp hij).integral_inner_sub_eq_zero (𝕜 := ℝ)
    (hg.sigmaIntegrable hij) hSm.snd.aestronglyMeasurable
  have hUi := hfi.integrable_burkholderU hgi hp.le
  have hUj := hfj.integrable_burkholderU hgj hp.le
  have hle := integral_mono_ae hUj ((hUi.add hleft).add hright) (hsub.mono fun ω hω ↦ by
    simpa only [add_sub_cancel, Pi.add_apply] using
      burkholderU_add_le hp (f i ω) (f j ω - f i ω) (g i ω) (g j ω - g i ω) hω)
  rw [integral_add' (hUi.add hleft) hright, integral_add' hUi hleft] at hle
  simpa only [hzeroF, hzeroG, add_zero] using hle

end Preorder

variable [LinearOrder ι] [SuccOrder ι] [IsSuccArchimedean ι]
  {ℱ : Filtration ι m} {f : ι → Ω → H} {g : ι → Ω → K}

/-- On a finite discrete interval, subordinate jumps make the expected radial
Burkholder function at the terminal time at most its expectation at the initial
time. Both terminal values are in Lᵖ; intermediate integrability follows. -/
theorem integral_burkholderU_le_initial_of_subordinate_increments
    [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ)
    {a b : ι} (hab : a ≤ b) {p : ℝ} (hp : 1 < p)
    (hfb : MemLp (f b) (.ofReal p) μ) (hgb : MemLp (g b) (.ofReal p) μ)
    (hsub : ∀ j, a ≤ j → succ j ≤ b →
      ∀ᵐ ω ∂μ, ‖g (succ j) ω - g j ω‖ ≤ ‖f (succ j) ω - f j ω‖) :
    ∫ ω, burkholderU p ‖f b ω‖ ‖g b ω‖ ∂μ ≤
      ∫ ω, burkholderU p ‖f a ω‖ ‖g a ω‖ ∂μ := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  refine Succ.rec (P := fun j _ ↦ j ≤ b →
    (∫ ω, burkholderU p ‖f j ω‖ ‖g j ω‖ ∂μ) ≤
      ∫ ω, burkholderU p ‖f a ω‖ ‖g a ω‖ ∂μ) (fun _ ↦ le_rfl) ?_ hab le_rfl
  intro j haj ih hjb
  exact (hf.integral_burkholderU_le_of_subordinate_increment hg (le_succ j) hp
    (hf.memLp_of_le hjb hp1 hfb) (hg.memLp_of_le hjb hp1 hgb)
    (hsub j haj hjb)).trans (ih ((le_succ j).trans hjb))

/-- **Hilbert-space differential subordination.** On a finite discrete time interval,
domination of the initial norm and every jump norm implies the terminal Lᵖ estimate
with coefficient `max p (Real.conjExponent p) - 1`. The martingales may take values
in different Hilbert spaces and need not be globally integrable or have terminal
values in Lᵖ. -/
theorem eLpNorm_le_of_differential_subordination [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ)
    {a b : ι} (hab : a ≤ b) {p : ℝ} (hp : 1 < p)
    (h₀ : ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ ‖f a ω‖)
    (hsub : ∀ j, a ≤ j → succ j ≤ b →
      ∀ᵐ ω ∂μ, ‖g (succ j) ω - g j ω‖ ≤ ‖f (succ j) ω - f j ω‖) :
    eLpNorm (g b) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f b) (.ofReal p) μ := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  by_cases htop : eLpNorm (f b) (.ofReal p) μ = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (lt_max_of_lt_left hp))).ne']
    exact le_top
  have hfb : MemLp (f b) (.ofReal p) μ :=
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one hp)).ne').2
      (lt_top_iff_ne_top.mpr htop)
  have hga := (hf.memLp_of_le hab hp1 hfb).of_le
    ((hg.stronglyAdapted a).mono (ℱ.le a)).aestronglyMeasurable h₀
  have hgb := hf.memLp_of_dominated_succ hg hab hp1 hfb hga hsub
  let C : ℝ≥0 := .mk (max p (Real.conjExponent p) - 1)
    (sub_nonneg.mpr (le_max_of_le_left hp.le))
  have hnorm := hfb.eLpNorm_le_mul_of_ae_le_majorant_of_integral_nonpos
    hgb.aestronglyMeasurable ENNReal.ofReal_ne_top (C := C)
    (hfb.integrable_burkholderU hgb hp.le) (.of_forall fun ω ↦ by
      simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), C, NNReal.coe_mk] using
        rpow_sub_mul_rpow_le_burkholderU hp (norm_nonneg (f b ω)) (norm_nonneg (g b ω)))
    ((hf.integral_burkholderU_le_initial_of_subordinate_increments hg hab hp hfb hgb hsub).trans
      (integral_nonpos_of_ae (h₀.mono fun ω hω ↦
        burkholderU_nonpos hp (norm_nonneg _) (norm_nonneg _) hω)))
  simpa only [ENNReal.coe_nnreal_eq, C, NNReal.coe_mk] using hnorm

end TauCeti.MartingaleOnCover
