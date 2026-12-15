/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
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
* `TauCeti.exists_forall_topBaseL_eq_realOperator_heatSemigroup`: the heat flow as a path in `H¹`.
* `TauCeti.exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup`: the path `t ↦ e^{νtΔ} u₀`
  lies in `L⁴(0, T; H¹)` for every `T`, with the gradient bound `(4ν)^(-1/4) |u₀|_{\dot H^{1/2}}`.
* `TauCeti.eLpNorm_weakFDeriv_le_of_topBaseL_eq_realOperator_heatSemigroup`,
  `TauCeti.eLpNorm_le_of_topBaseL_eq_realOperator_heatSemigroup`: the same gradient bound for every
  path in `H¹` that gives the heat flow at positive times, and the bound
  `T^(1/4) ‖u₀‖₂ + (4ν)^(-1/4) |u₀|_{\dot H^{1/2}}` in `L⁴(0, T; H¹)`.
* `TauCeti.eLpNorm_weakFDeriv_le_add_of_topBaseL_eq_realOperator_heatSemigroup`: the gradient of
  the heat flow in `L⁴(0, T; L²)` changes by at most `(4ν)^(-1/4) |v₀ - u₀|_{\dot H^{1/2}}` when
  the datum changes from `u₀` to `v₀`.
* `TauCeti.eLpNorm_weakFDeriv_le_rpow_mul_of_topBaseL_eq_realOperator_heatSemigroup`: for a datum
  in `H¹` the gradient of the heat flow has norm at most `T^(1/4) |u₀|_{\dot H^1}` in
  `L⁴(0, T; L²)`, and `TauCeti.memLp_four_of_eLpNorm_weakFDeriv_ne_top`: a path giving the heat flow
  lies in `L⁴(0, T; H¹)` as soon as its gradient lies in `L⁴(0, T; L²)`.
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

section Path

variable {ν : ℝ} {u₀ : Lp E 2 (volume : Measure E)} {U : ℝ → WeakDerivStep volume ⊤ 2
  (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- A path in `H¹` that gives the heat flow at positive times is almost everywhere strongly
measurable on every time interval `(0, T)`. -/
private theorem aestronglyMeasurable_of_topBaseL_eq
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) (T : ℝ) :
    AEStronglyMeasurable U (volume.restrict (Ioo 0 T)) :=
  (aestronglyMeasurable_topBaseL_comp_iff (p := 2) ENNReal.ofNat_ne_top).1 <|
    ((heatSemigroup (E := E) (F := E) (p := 2) ENNReal.ofNat_ne_top)
      |>.continuous_realOperator_apply u₀).comp (by fun_prop : Continuous (ν * ·))
      |>.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        (hU t ht.1).symm)

/-- The gradient of a path in `H¹` that gives the heat flow at positive times is almost everywhere
strongly measurable on every time interval `(0, T)`. -/
private theorem aestronglyMeasurable_weakFDeriv_of_topBaseL_eq
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) (T : ℝ) :
    AEStronglyMeasurable (fun t ↦ weakFDeriv _ (U t)) (volume.restrict (Ioo 0 T)) := by
  simpa only [weakFDerivL_apply] using (weakFDerivL _).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_of_topBaseL_eq hU T)

/-- The gradient of a path in `H¹` that gives the heat flow at a positive time `t` is bounded by
the `\dot H^1` seminorm of the heat flow at time `ν t`. -/
private theorem enorm_weakFDeriv_le_of_topBaseL_eq (hν : 0 < ν)
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) {t : ℝ}
    (ht : 0 < t) :
    ‖weakFDeriv _ (U t)‖ₑ ≤ Lp.eHomogeneousSobolevNorm
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top (ν * t).toNNReal
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀)) 1 := by
  obtain ⟨w, hw, hwb⟩ := exists_topBaseL_eq_realOperator_heatSemigroup (mul_pos hν ht) u₀
  rwa [topBaseL_injective Function.injective_id ((hU t ht).trans hw.symm)]

/-- The field of a path in `H¹` that gives the heat flow at a positive time `t` has `L²` norm at
most `‖u₀‖ + ‖∇U t‖`. -/
private theorem norm_le_norm_add_norm_weakFDeriv_of_topBaseL_eq
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) {t : ℝ}
    (ht : 0 < t) :
    ‖U t‖ ≤ ‖u₀‖ + ‖weakFDeriv _ (U t)‖ := by
  have hp : ‖prev _ (U t)‖ ≤ ‖u₀‖ := by
    have hnorm := norm_topBaseL _ (U t)
    rw [ContinuousLinearMap.id_apply, hU t ht] at hnorm
    rw [← hnorm]
    simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le _
      ((heatSemigroup (E := E) (F := E) (p := 2) ENNReal.ofNat_ne_top).contracting_real (ν * t)) u₀
  exact (norm_le_norm_prev_add_norm_weakFDeriv _ (U t)).trans (add_le_add_left hp _)

/-- **The gradient of the heat flow in `L⁴(0, T; L²)`.** Let `ν > 0`, and let `U` be a path in `H¹`
whose field at every time `t > 0` is the heat flow `e^{νtΔ} u₀` of a vector field `u₀ ∈ L²`. Then
for every `T` the norm of `∇U` in `L⁴(0, T; L²)` is at most `(4ν)^(-1/4) |u₀|_{\dot H^{1/2}}`. -/
theorem eLpNorm_weakFDeriv_le_of_topBaseL_eq_realOperator_heatSemigroup (hν : 0 < ν)
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) (T : ℝ) :
    eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) (1 / 2) := by
  have hDm := aestronglyMeasurable_weakFDeriv_of_topBaseL_eq hU T
  rw [← ENNReal.pow_le_pow_left_iff four_ne_zero, mul_pow,
    ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by positivity)]
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := 4) four_ne_zero hDm
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at hpow
  rw [hpow]
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
    pow_le_pow_left (enorm_weakFDeriv_le_of_topBaseL_eq hν hU ht.1) 4)).trans ?_
  refine (lintegral_mono_set Ioo_subset_Ioi_self).trans ?_
  have h := lintegral_eHomogeneousSobolevNorm_heatSemigroup_pow_four_le hν
    (by norm_num : (0 : ℝ) ≤ 1 / 2) ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀)
  norm_num [Real.rpow_neg_one] at h ⊢
  exact h

/-- The norm in `L⁴(0, T; H¹)` of a path in `H¹` that gives the heat flow at positive times is at
most `T^(1/4) ‖u₀‖₂` plus the norm of its gradient in `L⁴(0, T; L²)`. -/
private theorem eLpNorm_le_add_eLpNorm_weakFDeriv_of_topBaseL_eq
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) (T : ℝ) :
    eLpNorm U 4 (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal T ^ (1 / 4 : ℝ) * ‖u₀‖ₑ +
      eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) := by
  have hle : eLpNorm U 4 (volume.restrict (Ioo 0 T)) ≤
      eLpNorm (fun t ↦ ‖u₀‖ + ‖weakFDeriv _ (U t)‖) 4 (volume.restrict (Ioo 0 T)) :=
    eLpNorm_mono_ae_real (aestronglyMeasurable_of_topBaseL_eq hU T)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        norm_le_norm_add_norm_weakFDeriv_of_topBaseL_eq hU ht.1)
  have hDm := aestronglyMeasurable_weakFDeriv_of_topBaseL_eq hU T
  refine hle.trans ((eLpNorm_add_le (f := fun _ ↦ ‖u₀‖) (g := fun t ↦ ‖weakFDeriv _ (U t)‖)
    (by norm_num)).trans ?_)
  rw [eLpNorm_norm _ hDm]
  refine add_le_add (le_of_eq ?_) le_rfl
  simp [eLpNorm_const', Real.volume_Ioo, mul_comm]

/-- **The heat flow in `L⁴(0, T; H¹)`, with its norm.** Let `ν > 0`, and let `U` be a path in `H¹`
whose field at every time `t > 0` is the heat flow `e^{νtΔ} u₀` of a vector field `u₀ ∈ L²`. Then
for every `T` the norm of `U` in `L⁴(0, T; H¹)` is at most
`T^(1/4) ‖u₀‖₂ + (4ν)^(-1/4) |u₀|_{\dot H^{1/2}}`. -/
theorem eLpNorm_le_of_topBaseL_eq_realOperator_heatSemigroup (hν : 0 < ν)
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) (T : ℝ) :
    eLpNorm U 4 (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal T ^ (1 / 4 : ℝ) * ‖u₀‖ₑ +
      ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) (1 / 2) :=
  (eLpNorm_le_add_eLpNorm_weakFDeriv_of_topBaseL_eq hU T).trans <| add_le_add le_rfl
    (eLpNorm_weakFDeriv_le_of_topBaseL_eq_realOperator_heatSemigroup hν hU T)

/-- **The gradient of the heat flow of an `H¹` datum in `L⁴(0, T; L²)`.** Let `ν > 0`, and let `U`
be a path in `H¹` whose field at every time `t > 0` is the heat flow `e^{νtΔ} u₀` of a vector field
`u₀ ∈ L²`. Then for every `T` the norm of `∇U` in `L⁴(0, T; L²)` is at most
`T^(1/4) |u₀|_{\dot H^1}`. -/
theorem eLpNorm_weakFDeriv_le_rpow_mul_of_topBaseL_eq_realOperator_heatSemigroup (hν : 0 < ν)
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) (T : ℝ) :
    eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal T ^ (1 / 4 : ℝ) * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) 1 := by
  -- At each time the gradient is bounded by the `\dot H^1` seminorm of the heat flow, which the
  -- heat semigroup does not increase.
  refine (eLpNorm_le_of_ae_eNorm_bound (aestronglyMeasurable_weakFDeriv_of_topBaseL_eq hU T)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      (enorm_weakFDeriv_le_of_topBaseL_eq hν hU ht.1).trans
        (eHomogeneousSobolevNorm_heatSemigroup_le _ _ _))).trans_eq ?_
  simp [Real.volume_Ioo, smul_eq_mul, mul_comm]

/-- A path in `H¹` that gives the heat flow `e^{νtΔ} u₀` at every time `t > 0` lies in
`L⁴(0, T; H¹)` as soon as its gradient lies in `L⁴(0, T; L²)`. -/
theorem memLp_four_of_eLpNorm_weakFDeriv_ne_top
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) {T : ℝ}
    (hDU : eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) ≠ ∞) :
    MemLp U 4 (volume.restrict (Ioo 0 T)) :=
  (memLp_iff_eLpNorm_of_ne_zero four_ne_zero).2 <|
    (eLpNorm_le_add_eLpNorm_weakFDeriv_of_topBaseL_eq hU T).trans_lt (by finiteness)

/-- A path in `H¹` that gives the heat flow `e^{νtΔ} u₀` at every time `t > 0`, with
`|u₀|_{\dot H^{1/2}}` finite, lies in `L⁴(0, T; H¹)` for every `T`. -/
theorem memLp_four_of_topBaseL_eq_realOperator_heatSemigroup (hν : 0 < ν)
    (hu₀ : Lp.eHomogeneousSobolevNorm
      ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) (1 / 2) ≠ ∞)
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) (T : ℝ) :
    MemLp U 4 (volume.restrict (Ioo 0 T)) :=
  memLp_four_of_eLpNorm_weakFDeriv_ne_top hU <| ne_top_of_le_ne_top (by finiteness)
    (eLpNorm_weakFDeriv_le_of_topBaseL_eq_realOperator_heatSemigroup hν hU T)

/-- The difference of paths in `H¹` that give the heat flows of `u₀` and `v₀` at positive times
gives the heat flow of `u₀ - v₀`. -/
theorem topBaseL_sub_eq_realOperator_heatSemigroup {v₀ : Lp E 2 (volume : Measure E)}
    {V : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀)
    (hV : ∀ t, 0 < t → topBaseL _ (V t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) v₀) (t : ℝ)
    (ht : 0 < t) :
    topBaseL _ (U t - V t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) (u₀ - v₀) := by
  rw [map_sub, hU t ht, hV t ht, map_sub]

/-- **The gradient of the heat flow in `L⁴(0, T; L²)` depends Lipschitz continuously on the
datum.** Let `ν > 0`, and let `U` and `V` be paths in `H¹` that give the heat flows of `u₀` and
`v₀` at positive times. Then for every `T` the norm of `∇V` in `L⁴(0, T; L²)` is at most that of
`∇U` plus `(4ν)^(-1/4) |v₀ - u₀|_{\dot H^{1/2}}`. -/
theorem eLpNorm_weakFDeriv_le_add_of_topBaseL_eq_realOperator_heatSemigroup (hν : 0 < ν)
    {v₀ : Lp E 2 (volume : Measure E)} {V : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀)
    (hV : ∀ t, 0 < t → topBaseL _ (V t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) v₀) (T : ℝ) :
    eLpNorm (fun t ↦ weakFDeriv _ (V t)) 4 (volume.restrict (Ioo 0 T)) ≤
      eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) +
        ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
          ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (v₀ - u₀)) (1 / 2) := by
  -- `∇V = ∇U + ∇(V - U)`, and `V - U` gives the heat flow of `v₀ - u₀`.
  have hsplit : (fun t ↦ weakFDeriv _ (V t)) =
      (fun t ↦ weakFDeriv _ (U t)) + fun t ↦ weakFDeriv _ (V t - U t) := by
    funext t
    simp only [← weakFDerivL_apply, map_sub, Pi.add_apply, add_sub_cancel]
  have hVU := topBaseL_sub_eq_realOperator_heatSemigroup hV hU
  rw [hsplit]
  exact (eLpNorm_add_le (by norm_num)).trans
    (add_le_add le_rfl (eLpNorm_weakFDeriv_le_of_topBaseL_eq_realOperator_heatSemigroup hν hVU T))

end Path

/-- **The heat flow as a path in `H¹`.** For `ν > 0` and a vector field `u₀ ∈ L²` there is a path
`U` in `H¹` whose field at every time `t > 0` is the heat flow `e^{νtΔ} u₀`. -/
theorem exists_forall_topBaseL_eq_realOperator_heatSemigroup {ν : ℝ} (hν : 0 < ν)
    (u₀ : Lp E 2 (volume : Measure E)) :
    ∃ U : ℝ → WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
      ∀ t, 0 < t → topBaseL _ (U t) =
        (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀ := by
  have hex (t : ℝ) := fun ht : 0 < t ↦
    exists_topBaseL_eq_realOperator_heatSemigroup (mul_pos hν ht) u₀
  choose! U hU using hex
  exact ⟨U, fun t ht ↦ (hU t ht).1⟩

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
  obtain ⟨U, hU⟩ := exists_forall_topBaseL_eq_realOperator_heatSemigroup hν u₀
  exact ⟨U, hU, fun T ↦ ⟨memLp_four_of_topBaseL_eq_realOperator_heatSemigroup hν hu₀ hU T,
    eLpNorm_weakFDeriv_le_of_topBaseL_eq_realOperator_heatSemigroup hν hU T⟩⟩

end TauCeti
