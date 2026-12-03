/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
public import TauCeti.Analysis.Sobolev.Homogeneous
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.Analysis.PDE.HeatKernel.GradientEnergy
import TauCeti.Analysis.PDE.HeatKernel.HomogeneousSobolev
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Restrict

/-!
# The heat flow as a path in `H¹`

Let `E` be a finite-dimensional real inner product space, and let `u₀ ∈ L²(E; E)`. At every time
`t > 0` the heat flow `e^{tΔ} u₀` has a weak gradient in `L²`, so it is the field of an element of
the weak-derivative graph `H¹` (`TauCeti.WeakDerivStep`). This file records that element and the
size of its gradient in time.

The weak gradient of `e^{tΔ} u₀` is bounded in `L²` by the `\dot H^1` seminorm of the heat flow of
the complexified datum. Integrating the fourth power of that seminorm in time, the gradient of
`t ↦ e^{νtΔ} u₀` lies in `L⁴(0, ∞; L²)` with norm at most `(4ν)^(-1/4) |u₀|_{\dot H^{1/2}}` when
`|u₀|_{\dot H^{1/2}}` is finite. This is the linear estimate of the Fujita–Kato theorem.

## Main results

* `TauCeti.exists_topBaseL_eq_realOperator_heatSemigroup`: at a time `t > 0`, `e^{tΔ} u₀` is the
  field of an element of `H¹` whose weak gradient is bounded by the `\dot H^1` seminorm.
* `TauCeti.exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup`: the path `t ↦ e^{νtΔ} u₀`
  lies in `L⁴(0, T; H¹)` for every `T`, with the gradient bound `(4ν)^(-1/4) |u₀|_{\dot H^{1/2}}`.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace MeasureTheory Semigroups Set TopologicalSpace WeakDerivStep
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- At a positive time the heat flow of `u₀` is the field of an element of `H¹`, whose weak
derivative is bounded by the `\dot H^1` seminorm. -/
theorem exists_topBaseL_eq_realOperator_heatSemigroup {t : ℝ} (ht : 0 < t)
    (u₀ : Lp E 2 (volume : Measure E)) :
    ∃ w : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
      topBaseL _ w = (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator t u₀ ∧
        ‖weakFDeriv _ w‖ₑ ≤ Lp.eHomogeneousSobolevNorm
          (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t.toNNReal
            ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀)) 1 := by
  set f := heatSemigroup (p := 2) ENNReal.ofNat_ne_top t.toNNReal u₀
  obtain ⟨D, hD₂, hD⟩ :=
    exists_hasWeakFDerivOn_heatSemigroup ENNReal.ofNat_ne_top (Real.toNNReal_pos.2 ht).ne' u₀
  have h := compLpL_heatSemigroup (p := 2) ENNReal.ofNat_ne_top t.toNNReal
    (WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap u₀
  simp only [← LinearIsometry.toContinuousLinearMap_compLpₗᵢ,
    LinearIsometry.coe_toContinuousLinearMap] at h
  rw [← h, hD.eHomogeneousSobolevNorm_one_eq_eLpNorm_hilbertSchmidtNorm hD₂,
    StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  refine ⟨ofMemLp (memLp_restrict_coe_opens_top.2 (Lp.memLp f))
    (memLp_restrict_coe_opens_top.2 hD₂) hD, Lp.ext ?_, ?_⟩
  · rw [coeFn_topBaseL, prev_ofMemLp, ContinuousLinearMap.id_apply]
    exact (MemLp.coeFn_toLp _).filter_mono Measure.ae_le_ae_restrict_coe_opens_top
  · rw [weakFDeriv_ofMemLp, Lp.eNorm_toLp, eLpNorm_restrict_coe_opens_top]
    refine eLpNorm_mono_real hD₂.aestronglyMeasurable fun x ↦ ?_
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ E
    exact (D x).norm_le_hilbertSchmidtNorm b ((D x).hilbertSchmidtEnergy_ne_top b)

/-- **The heat flow in `L⁴(0, T; H¹)`.** Let `ν > 0`, and let `u₀ ∈ L²` be a
vector field for which `|u₀|_{\dot H^{1/2}}` is finite. Then the heat flow `e^{νtΔ} u₀` is given at
every time `t > 0` by a path `U` in `H¹`. This path belongs to `L⁴(0, T; H¹)` for every `T`, and the
norm of `∇U` in `L⁴(0, T; L²)` is at most `(4ν)^(-1/4) |u₀|_{\dot H^{1/2}}`, which does not depend
on `T`. This holds in every dimension. -/
theorem exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup {ν : ℝ} (hν : 0 < ν)
    {u₀ : Lp E 2 (volume : Measure E)}
    (hu₀ : Lp.eHomogeneousSobolevNorm
      ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) (1 / 2) ≠ ∞) :
    ∃ U : ℝ → WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
      (∀ t, 0 < t → topBaseL _ (U t) =
        (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) ∧
      ∀ T, MemLp U 4 (volume.restrict (Ioo 0 T)) ∧
        eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) ≤
          ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
            ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) (1 / 2) := by
  set g := (WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀
  have hex (t : ℝ) := fun ht : 0 < t ↦
    exists_topBaseL_eq_realOperator_heatSemigroup (mul_pos hν ht) u₀
  choose! U hU using hex
  refine ⟨U, fun t ht ↦ (hU t ht).1, fun T ↦ ?_⟩
  have hmem : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 < t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ht.1
  have hUm : AEStronglyMeasurable U (volume.restrict (Ioo 0 T)) :=
    (aestronglyMeasurable_topBaseL_comp_iff (p := 2) ENNReal.ofNat_ne_top).1 <|
      ((heatSemigroup (E := E) (F := E) (p := 2) ENNReal.ofNat_ne_top)
        |>.continuous_realOperator_apply u₀).comp (by fun_prop : Continuous (ν * ·))
        |>.aestronglyMeasurable.congr (hmem.mono fun t ht ↦ (hU t ht).1.symm)
  have hDm : AEStronglyMeasurable (fun t ↦ weakFDeriv _ (U t)) (volume.restrict (Ioo 0 T)) := by
    simpa only [weakFDerivL_apply] using (weakFDerivL _).continuous.comp_aestronglyMeasurable hUm
  have hD : eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm g (1 / 2) := by
    rw [← ENNReal.pow_le_pow_left_iff four_ne_zero, mul_pow,
      ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := 4) four_ne_zero hDm
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at hpow
    rw [hpow]
    refine (lintegral_mono_ae (hmem.mono fun t ht ↦ pow_le_pow_left' (hU t ht).2 4)).trans ?_
    refine (lintegral_mono_set Ioo_subset_Ioi_self).trans ?_
    have h := lintegral_eHomogeneousSobolevNorm_heatSemigroup_pow_four_le hν
      (by norm_num : (0 : ℝ) ≤ 1 / 2) g
    norm_num [Real.rpow_neg_one] at h ⊢
    exact h
  have hD' : MemLp (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) :=
    memLp_iff.2 (hD.trans_lt (by finiteness))
  refine ⟨((memLp_const ‖u₀‖).add hD'.norm).mono hUm ?_, hD⟩
  filter_upwards [hmem] with t ht
  have hp : ‖prev _ (U t)‖ ≤ ‖u₀‖ := by
    have hnorm := norm_topBaseL _ (U t)
    rw [ContinuousLinearMap.id_apply, (hU t ht).1] at hnorm
    rw [← hnorm]
    simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le _
      ((heatSemigroup (E := E) (F := E) (p := 2) ENNReal.ofNat_ne_top).contracting_real (ν * t)) u₀
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  exact (norm_le_norm_prev_add_norm_weakFDeriv _ (U t)).trans (add_le_add_left hp _)

end TauCeti
