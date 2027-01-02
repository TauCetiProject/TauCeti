/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.OuterMeasure.MinkowskiContent
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant
import Mathlib.Analysis.Normed.Order.UpperLower
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# The coarea inequality for the lower outer Minkowski content

Let `μ` be a finite Borel measure on an extended pseudometric space `X` and `f : X → ℝ` a Lipschitz
function. This file proves the coarea inequality

`∫ μ⁺({f > t}) dt ≤ ∫ |Df| dμ`,

where `μ⁺` is the lower outer Minkowski content `TauCeti.MeasureTheory.lowerOuterMinkowskiContent`
and `|Df|` is the local Lipschitz constant `TauCeti.localLipschitzConstant f`. Nothing else is
assumed of `μ`: it may be singular and it may have atoms. This is the step that turns an
isoperimetric inequality for `μ` into a functional inequality.

At a fixed radius `r` the inequality comes from Tonelli's theorem: a point `x` lies in the shell
`{f > t}_r \ {f > t}` only for `t` between `f x` and the supremum of `f` over the ball of radius `r`
about `x`. Fatou's lemma on the left and monotone convergence on the right then let `r` tend to `0`.

## Main results

* `Continuous.lintegral_measure_thickening_sdiff_le`: the coarea inequality at a fixed radius, for a
  continuous function and an s-finite measure.
* `LipschitzWith.lintegral_lowerOuterMinkowskiContent_le`: the coarea inequality.

## References

* S. G. Bobkov, C. Houdré, *Some connections between isoperimetric and Sobolev-type inequalities*,
  Mem. Amer. Math. Soc. 129 (1997), no. 616, Section 3.
-/

public section

open Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.MeasureTheory
open scoped ENNReal NNReal

variable {X : Type*} [PseudoEMetricSpace X] {f : X → ℝ}

/-- The levels `t` for which `x` lies in the shell of radius `r` around `{f > t}` fill a set of
length at most `r` times the largest difference quotient of `f` at `x` at distance less than `r`. -/
private theorem volume_setOf_mem_thickening_sdiff_le (hf : Continuous f) (r : ℝ) (x : X) :
    volume {t : ℝ | x ∈ thickening r {y | t < f y} \ {y | t < f y}} ≤
      (⨆ (y : X) (_ : edist y x < ENNReal.ofReal r), edist (f y) (f x) / edist y x) *
        ENNReal.ofReal r := by
  set L := ⨆ (y : X) (_ : edist y x < ENNReal.ofReal r), edist (f y) (f x) / edist y x
  have key {t t' : ℝ} (ht : x ∈ thickening r {y | t < f y} \ {y | t < f y})
      (ht' : x ∈ thickening r {y | t' < f y} \ {y | t' < f y}) (htt' : t ≤ t') :
      edist t t' ≤ L * ENNReal.ofReal r := by
    obtain ⟨y, hy, hxy⟩ := (mem_thickening_iff_exists_edist_lt _ _).1 ht'.1
    have hxt : f x ≤ t := not_lt.1 ht.2
    have hty : t' < f y := hy
    rw [edist_comm] at hxy
    calc edist t t' ≤ edist (f y) (f x) := by
          simp only [edist_comm (f y), edist_dist]
          exact ENNReal.ofReal_le_ofReal (dist_le_dist_of_le hxt htt' hty.le)
      _ ≤ edist (f y) (f x) / edist y x * edist y x := by
          rw [ENNReal.div_mul_cancel' (fun h ↦ ((EMetric.inseparable_iff.2 h).map hf).edist_eq_zero)
            fun h ↦ absurd h hxy.ne_top]
      _ ≤ L * ENNReal.ofReal r :=
          mul_le_mul' (le_iSup₂ (f := fun y (_ : edist y x < ENNReal.ofReal r) ↦
            edist (f y) (f x) / edist y x) y hxy) hxy.le
  refine (Real.volume_le_diam _).trans (ediam_le fun t ht t' ht' ↦ ?_)
  rcases le_total t t' with h | h
  · exact key ht ht' h
  · rw [edist_comm]
    exact key ht' ht h

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

/-- The pairs `(x, t)` such that `x` lies in the shell of radius `r` around `{f > t}` form a
measurable set. -/
private theorem measurableSet_setOf_mem_thickening_sdiff (hf : Continuous f) (r : ℝ) :
    MeasurableSet {p : X × ℝ | p.1 ∈ thickening r {y | p.2 < f y} \ {y | p.2 < f y}} := by
  have h1 : IsOpen {p : X × ℝ | p.1 ∈ thickening r {y | p.2 < f y}} := by
    have : {p : X × ℝ | p.1 ∈ thickening r {y | p.2 < f y}} =
        ⋃ y, {p : X × ℝ | p.2 < f y ∧ edist p.1 y < ENNReal.ofReal r} := by
      ext p
      simp [mem_thickening_iff_exists_edist_lt]
    rw [this]
    exact isOpen_iUnion fun y ↦ (isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt (continuous_fst.edist continuous_const) continuous_const)
  exact h1.measurableSet.diff
    (isOpen_lt continuous_snd (hf.comp continuous_fst)).measurableSet

/-- **The coarea inequality at a fixed radius.** For a continuous function `f`, an s-finite measure
`μ` and a radius `r`, the integral over the levels `t` of the mass of the shell of radius `r` around
`{f > t}` is at most `r` times the integral of the largest difference quotient of `f` at distance
less than `r`. -/
-- The prefix `_root_` keeps `edist` from resolving to `Continuous.edist` in the statement.
theorem _root_.Continuous.lintegral_measure_thickening_sdiff_le [SFinite μ] (hf : Continuous f)
    (r : ℝ) :
    ∫⁻ t : ℝ, μ (thickening r {x | t < f x} \ {x | t < f x}) ≤
      (∫⁻ x, ⨆ (y : X) (_ : edist y x < ENNReal.ofReal r), edist (f y) (f x) / edist y x ∂μ) *
        ENNReal.ofReal r := by
  have hS := measurableSet_setOf_mem_thickening_sdiff hf r
  calc ∫⁻ t : ℝ, μ (thickening r {x | t < f x} \ {x | t < f x})
      = ∫⁻ x, volume {t : ℝ | x ∈ thickening r {y | t < f y} \ {y | t < f y}} ∂μ :=
        (Measure.prod_apply_symm (μ := μ) (ν := volume) hS).symm.trans (Measure.prod_apply hS)
    _ ≤ _ := by
        rw [← lintegral_mul_const _ (hf.lowerSemicontinuous_iSup_edist_div _).measurable]
        exact lintegral_mono fun x ↦ volume_setOf_mem_thickening_sdiff_le hf r x

/-- **The coarea inequality for the lower outer Minkowski content.** For a Lipschitz function `f`
and a finite Borel measure `μ`, the integral over the levels `t` of the lower outer Minkowski
content of `{f > t}` is at most the integral of the local Lipschitz constant of `f`. -/
theorem LipschitzWith.lintegral_lowerOuterMinkowskiContent_le [IsFiniteMeasure μ] {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    ∫⁻ t : ℝ, lowerOuterMinkowskiContent μ {x | t < f x} ≤
      ∫⁻ x, localLipschitzConstant f x ∂μ := by
  have hfc := hf.continuous
  set ρ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hρ
  have hρ0 (n : ℕ) : 0 < ρ n := Nat.one_div_pos_of_nat
  have hρE (n : ℕ) : ENNReal.ofReal (ρ n) = ((n : ℝ≥0∞) + 1)⁻¹ := by
    simp only [hρ, one_div]
    rw [ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one]
    simp
  have hρlim : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hρ0⟩
  set L : ℕ → X → ℝ≥0∞ := fun n x ↦
    ⨆ (y : X) (_ : edist y x < ((n : ℝ≥0∞) + 1)⁻¹), edist (f y) (f x) / edist y x
  have hLanti : Antitone L := fun m n hmn x ↦ iSup₂_le fun y hy ↦
    le_iSup₂ (f := fun y (_ : edist y x < ((m : ℝ≥0∞) + 1)⁻¹) ↦ edist (f y) (f x) / edist y x) y
      (hy.trans_le (ENNReal.inv_le_inv.2 (by gcongr)))
  have hLmeas (n : ℕ) : Measurable (L n) := (hfc.lowerSemicontinuous_iSup_edist_div _).measurable
  have hLfin : ∫⁻ x, L 0 x ∂μ ≠ ∞ := by
    refine ((lintegral_mono fun x ↦ ?_ : _ ≤ ∫⁻ _, (K : ℝ≥0∞) ∂μ).trans_lt ?_).ne
    · exact iSup₂_le fun y _ ↦ ENNReal.div_le_of_le_mul (hf y x)
    · simp [ENNReal.mul_lt_top_iff, measure_lt_top]
  have hlocal (x : X) : localLipschitzConstant f x = ⨅ n, L n x :=
    localLipschitzConstant_eq_iInf_iSup fun y hy ↦
      ((EMetric.inseparable_iff.2 hy).map hfc).edist_eq_zero
  calc ∫⁻ t : ℝ, lowerOuterMinkowskiContent μ {x | t < f x}
      ≤ ∫⁻ t : ℝ, liminf (fun n ↦ μ (thickening (ρ n) {x | t < f x} \ {x | t < f x}) /
          ENNReal.ofReal (ρ n)) atTop :=
        lintegral_mono fun t ↦ by
          rw [lowerOuterMinkowskiContent_def]
          exact hρlim.liminf_le_liminf_comp
    _ ≤ liminf (fun n ↦ ∫⁻ t : ℝ, μ (thickening (ρ n) {x | t < f x} \ {x | t < f x}) /
          ENNReal.ofReal (ρ n)) atTop :=
        lintegral_liminf_le fun n ↦ (measurable_measure_prodMk_right
          (measurableSet_setOf_mem_thickening_sdiff hfc (ρ n))).div_const _
    _ ≤ liminf (fun n ↦ ∫⁻ x, L n x ∂μ) atTop := by
        refine liminf_le_liminf (.of_forall fun n ↦ ?_)
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (by simpa using hρ0 n), ← div_eq_mul_inv]
        refine ENNReal.div_le_of_le_mul ?_
        simpa only [hρE] using hfc.lintegral_measure_thickening_sdiff_le (μ := μ) (ρ n)
    _ = ∫⁻ x, localLipschitzConstant f x ∂μ := by
        simp_rw [hlocal]
        rw [lintegral_iInf hLmeas hLanti hLfin]
        exact (tendsto_atTop_iInf fun m n hmn ↦ lintegral_mono (hLanti hmn)).liminf_eq
