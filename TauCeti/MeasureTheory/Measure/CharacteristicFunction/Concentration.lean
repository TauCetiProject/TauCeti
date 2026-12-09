/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Continuity

/-!
# Uniformly concentrated families of laws and their characteristic functions

Let `ν a i` be probability laws on a real inner product space, indexed by `a` along a filter `l`
and by `i` in a row `ι a` of any type. The tails are *uniformly small*,
`sup_i ν a i {‖x‖ > ε} → 0` for every `ε > 0`, iff the characteristic functions are *uniformly
close to `1`*, `sup_i ‖1 - φ_{a i}(t)‖ → 0` for every `t`; the converse needs a finite-dimensional
space and a countably generated filter. For a triangular array of real variables this is the
characteristic-function form of infinitesimality (Kallenberg, Lemma 6.6).

The forward direction is the bound `‖1 - φ(t)‖ ≤ ε ‖t‖ + 2 ν {‖x‖ > ε}`, Tau Ceti's modulus of
continuity `MeasureTheory.Measure.norm_charFun_sub_charFun_le` at the frequencies `0` and `t`.
For the converse along a direction `u`, Mathlib's tail bound
`MeasureTheory.measureReal_abs_inner_gt_le_integral_charFun`,
`ν {|⟪u, x⟫| > ε} ≤ (ε / 2) ‖∫_{-2/ε}^{2/ε} (1 - φ(s u)) ds‖`, is applied to every `ν a i`, and the
integrals of `sup_i ‖1 - φ_{a i}(s u)‖` tend to `0` by dominated convergence. In finite dimension,
`‖x‖ > ε` forces a coordinate in an orthonormal basis of the separation quotient with `d`
vectors to exceed `ε / (√d + 1)` in absolute value. A finite union bound combines the directions.

## Main results

* `TauCeti.tendsto_iSup_norm_one_sub_charFun_of_tendsto_iSup_measure_norm_gt`: uniformly small
  tails give characteristic functions uniformly close to `1`, on any real inner product space,
  along any filter.
* `TauCeti.tendsto_iSup_measure_abs_inner_gt_of_tendsto_iSup_norm_one_sub_charFun`: if
  `sup_i ‖1 - φ_{a i}(s u)‖ → 0` for every `s : ℝ` along a countably generated filter, then
  `sup_i ν a i {|⟪u, x⟫| > ε} → 0` for every `ε > 0`.
* `TauCeti.tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun`: the converse of the
  first result on a finite-dimensional real inner product space, along a countably generated
  filter.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Chapter IV, §1, (1.2),
  p. 63.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Lemma 6.6, p. 130.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace

namespace TauCeti

variable {α : Type*} {l : Filter α} {ι : α → Type*}

/-- If the probability laws `ν a i` on a real inner product space satisfy
`sup_i ν a i {‖x‖ > ε} → 0` along a filter for every `ε > 0`, then their characteristic functions
satisfy `sup_i ‖1 - φ_{a i}(t)‖ → 0` for every `t`. -/
theorem tendsto_iSup_norm_one_sub_charFun_of_tendsto_iSup_measure_norm_gt {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : ∀ a, ι a → Measure E} [∀ a i, IsProbabilityMeasure (ν a i)]
    (h : ∀ ε > 0, Tendsto (fun a ↦ ⨆ i, ν a i {x | ε < ‖x‖}) l (𝓝 0)) (t : E) :
    Tendsto (fun a ↦ ⨆ i, ‖1 - charFun (ν a i) t‖) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun a ↦
    hb.trans_le (Real.iSup_nonneg fun i ↦ norm_nonneg _), fun δ hδ ↦ ?_⟩
  -- with `ε = δ / (2 (‖t‖ + 1))`, eventually `ν a i {‖x‖ > ε} < δ / 4` for every `i`
  set ε := δ / (2 * (‖t‖ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεt : ε * ‖t‖ < δ / 2 := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg t]
  filter_upwards [(h ε hε0).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity :
    0 < δ / 4)))] with a ha
  refine lt_of_le_of_lt (Real.iSup_le (fun i ↦ ?_) (by positivity)) (by linarith :
    ε * ‖t‖ + 2 * (δ / 4) < δ)
  -- `‖1 - φ(t)‖ ≤ ε ‖t‖ + 2 ν {‖x‖ > ε}`, the modulus of continuity of `φ` at `0`
  have hb := (ν a i).norm_charFun_sub_charFun_le hε0.le 0 t
  simp only [charFun_zero, probReal_univ, Complex.ofReal_one, zero_sub, norm_neg,
    mul_one] at hb
  have hi : (ν a i).real {x | ε < ‖x‖} ≤ δ / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((le_iSup (fun i ↦ ν a i {x | ε < ‖x‖}) i).trans ha.le)
  linarith

/-- If the characteristic functions of the probability laws `ν a i` on a real inner product space
satisfy `sup_i ‖1 - φ_{a i}(s u)‖ → 0` along a countably generated filter for every `s : ℝ`, then
`sup_i ν a i {|⟪u, x⟫| > ε} → 0` for every `ε > 0`. -/
theorem tendsto_iSup_measure_abs_inner_gt_of_tendsto_iSup_norm_one_sub_charFun {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : ∀ a, ι a → Measure E} [∀ a i, IsProbabilityMeasure (ν a i)]
    [l.IsCountablyGenerated] {u : E}
    (h : ∀ s : ℝ, Tendsto (fun a ↦ ⨆ i, ‖1 - charFun (ν a i) (s • u)‖) l (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun a ↦ ⨆ i, ν a i {x | ε < |⟪u, x⟫|}) l (𝓝 0) := by
  set g : α → ℝ → ℝ := fun a s ↦ ⨆ i, ‖1 - charFun (ν a i) (s • u)‖
  have hbdd a (s : ℝ) : BddAbove (range fun i ↦ ‖1 - charFun (ν a i) (s • u)‖) :=
    ⟨2, forall_mem_range.2 fun i ↦ norm_one_sub_charFun_le_two⟩
  -- a pointwise supremum of continuous functions is lower semicontinuous, hence measurable
  have hgm a : Measurable (g a) := (lowerSemicontinuous_ciSup (hbdd a) fun i ↦
    (continuous_const.sub (continuous_charFun_of_opensMeasurableSpace.comp
      (by fun_prop : Continuous fun s : ℝ ↦ s • u))).norm.lowerSemicontinuous).measurable
  have hg2 a s : ‖g a s‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (Real.iSup_nonneg fun i ↦ norm_nonneg _)]
    exact Real.iSup_le (fun i ↦ norm_one_sub_charFun_le_two) (by norm_num)
  have hgi a : IntervalIntegrable (g a) volume (-2 * ε⁻¹) (2 * ε⁻¹) :=
    (intervalIntegrable_const (c := (2 : ℝ))).mono_fun' (hgm a).aestronglyMeasurable
      (ae_of_all _ (hg2 a))
  -- dominated convergence: `∫_{-2/ε}^{2/ε} sup_i ‖1 - φ_{a i}(s u)‖ ds → 0`
  have hI : Tendsto (fun a ↦ ∫ s in (-2 * ε⁻¹)..(2 * ε⁻¹), g a s) l (𝓝 0) := by
    simpa using intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2)
      (Eventually.of_forall fun a ↦ (hgm a).aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ ae_of_all _ fun s _ ↦ hg2 a s)
      intervalIntegrable_const (ae_of_all _ fun s _ ↦ h s)
  have hab : -2 * ε⁻¹ ≤ 2 * ε⁻¹ := by
    have : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
    linarith
  -- the tail bound `ν a i {|⟪u, x⟫| > ε} ≤ (ε / 2) ∫_{-2/ε}^{2/ε} sup_i ‖1 - φ_{a i}(s u)‖ ds`
  have hbound a i : ν a i {x | ε < |⟪u, x⟫|} ≤
      ENNReal.ofReal (2⁻¹ * ε * ∫ s in (-2 * ε⁻¹)..(2 * ε⁻¹), g a s) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal
      ((measureReal_abs_inner_gt_le_integral_charFun hε).trans ?_)
    gcongr
    exact intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all _ fun s _ ↦ le_ciSup (hbdd a s) i) (hgi a)
  have hlim : Tendsto (fun a ↦ ENNReal.ofReal (2⁻¹ * ε * ∫ s in (-2 * ε⁻¹)..(2 * ε⁻¹), g a s))
      l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hI.const_mul (2⁻¹ * ε))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) fun a ↦ iSup_le (hbound a)

/-- If the characteristic functions of the probability laws `ν a i` on a finite-dimensional real
inner product space satisfy `sup_i ‖1 - φ_{a i}(t)‖ → 0` along a countably generated filter for
every `t`, then `sup_i ν a i {‖x‖ > ε} → 0` for every `ε > 0`. -/
theorem tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : ∀ a, ι a → Measure E} [∀ a i, IsProbabilityMeasure (ν a i)]
    [l.IsCountablyGenerated]
    (h : ∀ t, Tendsto (fun a ↦ ⨆ i, ‖1 - charFun (ν a i) t‖) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun a ↦ ⨆ i, ν a i {x | ε < ‖x‖}) l (𝓝 0) := by
  set d := Module.finrank ℝ (SeparationQuotient E)
  set b := stdOrthonormalBasis ℝ (SeparationQuotient E)
  let u : Fin d → E := fun k ↦ Quotient.out (b k)
  have hu k : SeparationQuotient.mk (u k) = b k := Quotient.out_eq _
  set δ := ε / (Real.sqrt d + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  -- bound the norm in the separation quotient by the supremum of its coordinates
  have hsub : {x : E | ε < ‖x‖} ⊆ ⋃ k, {x | δ < |⟪u k, x⟫|} := by
    intro x hx
    by_contra hc
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hc
    have hle : ‖x‖ ≤ Real.sqrt d * δ := by
      calc ‖x‖ = ‖SeparationQuotient.mk x‖ := (SeparationQuotient.norm_mk x).symm
        _ ≤ Real.sqrt d * ⨆ k, ‖⟪b k, SeparationQuotient.mk x⟫‖ := by
          simpa using b.norm_le_card_mul_iSup_norm_inner (SeparationQuotient.mk x)
        _ ≤ Real.sqrt d * δ := by
          gcongr
          exact Real.iSup_le (fun k ↦ by simpa [← hu k, Real.norm_eq_abs] using hc k) hδ0.le
    have hlt : Real.sqrt d * δ < ε := by
      rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    exact (lt_irrefl ε) (hx.trans_le (hle.trans hlt.le))
  -- the coordinate tails tend to `0` uniformly in `i`, and so does their finite sum
  have hsum := tendsto_finsetSum Finset.univ fun k _ ↦
    tendsto_iSup_measure_abs_inner_gt_of_tendsto_iSup_norm_one_sub_charFun (u := u k)
      (fun s ↦ h (s • u k)) hδ0
  simp only [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun a ↦ iSup_le fun i ↦ ?_
  calc ν a i {x | ε < ‖x‖} ≤ ν a i (⋃ k, {x | δ < |⟪u k, x⟫|}) := measure_mono hsub
    _ ≤ ∑ k, ν a i {x | δ < |⟪u k, x⟫|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ k, ⨆ j, ν a j {x | δ < |⟪u k, x⟫|} :=
      Finset.sum_le_sum fun k _ ↦ le_iSup (fun j ↦ ν a j {x | δ < |⟪u k, x⟫|}) i

end TauCeti
