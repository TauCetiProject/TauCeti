/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.MeasureTheory.Measure.Interval

/-!
# Atoms of laws with a regularly varying tail

Let `F` be a law on `ℝ≥0` whose tail `tailFn F x = F((x, ∞))` is regularly varying. A single atom
is negligible against the tail: `F({x}) / F((x, ∞)) → 0` as `x → ∞`. Regular variation imposes no
rate in this limit. Given a measurable `A`, regularly varying with index `α > 0`, points `xₙ → ∞`
and any `εₙ → 0`, there is a law `F` with `F((x, ∞)) ∼ 1 / A x` and `F({xₙ}) ≥ εₙ / A xₙ` for
infinitely many `n`.

Laws with such atoms show that regular variation of the tail alone does not give local limit
statements. For example, the renewal measure of `F` has mass at least `F({xₙ})` at `xₙ`. When
`α < 1 / 2` and `εₙ > 0` tends to `0` slowly, this is of larger order than `A xₙ / xₙ`, the order of
the mass of a bounded window at `xₙ` in the strong renewal theorem.

## Main results

* `MeasureTheory.Measure.tendsto_measureReal_singleton_div_tailFn`: `F({x}) / F((x, ∞)) → 0` for a
  measure `F` on `ℝ≥0` with a regularly varying tail.
* `TauCeti.IsRegularlyVarying.exists_measure_singleton_ge`: laws with tail asymptotic to `1 / A`
  and `F({xₙ}) ≥ εₙ / A xₙ` for infinitely many `n`.

## Implementation notes

The law is the sum of a part with density `α / (t A t)`, whose tail is asymptotic to `1 / A` by
Karamata's theorem (`TauCeti.IsRegularlyVarying.exists_measure_map_coe_eq_withDensity`), and of
point masses `|εₙ| / A xₙ` along a subsequence on which `εₙ` is summable. Potter's bound and
dominated convergence for series show that the point masses contribute `o(1 / A)` to the tail.
Finally the mass near `0`, which does not affect the tail at `∞`, is replaced by a point mass that
makes the total equal to `1`.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron.
  J. Probab. 24 (2019), paper no. 72, Remark 10.1 and Lemma 10.2 (for increasing `A`, and with a
  law on the integers in place of the part with density `α / (t A t)`).
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §1.5.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {α ρ : ℝ} {A : ℝ → ℝ}

/-- **An atom is negligible against a regularly varying tail.** If the tail of a measure `F` on
`ℝ≥0` is regularly varying, then `F({x}) / F((x, ∞)) → 0` as `x → ∞`. -/
theorem _root_.MeasureTheory.Measure.tendsto_measureReal_singleton_div_tailFn (F : Measure ℝ≥0)
    (hF : IsRegularlyVarying ρ (tailFn F)) :
    Tendsto (fun x : ℝ ↦ F.real {p : ℝ≥0 | (p : ℝ) = x} / tailFn F x) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb ↦ .of_forall fun x ↦
    hb.trans_le (div_nonneg measureReal_nonneg (tailFn_nonneg F x)), fun b hb ↦ ?_⟩
  -- Choose `c < 1` with `c ^ ρ < 1 + b`; the atom at `x` is part of the mass of `(c x, x]`.
  have hcont : Tendsto (fun c : ℝ ↦ c ^ ρ) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((Real.continuousAt_rpow_const 1 ρ (.inl one_ne_zero)).tendsto).mono_left
      nhdsWithin_le_nhds
  obtain ⟨c, hcb, hc0, hc1⟩ := ((hcont.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hb))).and
    (Ioo_mem_nhdsLT zero_lt_one)).exists
  filter_upwards [(hF.tendsto_div c hc0).eventually (gt_mem_nhds hcb), eventually_gt_atTop 0,
    hF.eventually_pos, (tendsto_id.atTop_mul_const hc0).eventually hF.eventually_pos]
    with x hx hx0 hpos hposc
  -- The mass of `(c x, ∞)` is finite, since its real value is positive.
  have hfin : F.map ((↑) : ℝ≥0 → ℝ) (Ioi (x * c)) ≠ ∞ := by
    rw [id, tailFn_eq_map_real_Ioi, measureReal_def] at hposc
    exact (ENNReal.toReal_pos_iff.1 hposc).2.ne
  have hsub : Ici x ⊆ Ioi (x * c) := Ici_subset_Ioi.2 (mul_lt_of_lt_one_right hx0 hc1)
  have hadd : F.real {p : ℝ≥0 | (p : ℝ) = x} + tailFn F x ≤ tailFn F (x * c) := by
    have hatom : (F.map ((↑) : ℝ≥0 → ℝ)).real {x} = F.real {p : ℝ≥0 | (p : ℝ) = x} :=
      map_measureReal_apply measurable_coe_nnreal_real (measurableSet_singleton x)
    rw [tailFn_eq_map_real_Ioi, tailFn_eq_map_real_Ioi, ← hatom,
      ← Measure.measureReal_Ici_eq_singleton_add_Ioi _ x (measure_ne_top_of_subset hsub hfin)]
    exact measureReal_mono hsub hfin
  rw [div_lt_iff₀ hpos] at hx ⊢
  linarith

/-- The atoms: a finite measure on `ℝ≥0` whose tail is `o(1 / A)` and which gives each singleton
`{y k}`, for given points `y k ≥ x₀`, mass at least `c k / A (y k)`; this is no condition where
`c k ≤ 0`. Here `c` is summable and, on `[x₀, ∞)`, `A` is positive and nondecreasing up to the
constant factor `K`. -/
private theorem exists_isFiniteMeasure_tendsto_mul_tailFn_zero {x₀ K : ℝ}
    (hpos : ∀ x ≥ x₀, 0 < A x) (hK : ∀ x y, x₀ ≤ x → x ≤ y → A x ≤ K * A y) {y : ℕ → ℝ≥0}
    {c : ℕ → ℝ} (hyx : ∀ k, x₀ ≤ y k) (hc : Summable c) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ Tendsto (fun x ↦ A x * tailFn μ x) atTop (𝓝 0) ∧
      ∀ k, c k / A (y k) ≤ μ.real {y k} := by
  have hw0 (k : ℕ) : 0 ≤ |c k| / A (y k) := div_nonneg (abs_nonneg _) (hpos _ (hyx k)).le
  have hAw (x : ℝ) (hx : x₀ ≤ x) (k : ℕ) (hxy : x ≤ y k) : A x * (|c k| / A (y k)) ≤ K * |c k| := by
    rw [mul_div_left_comm, mul_comm K]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hpos _ (hyx k))).2 (hK _ _ hx hxy))
      (abs_nonneg _)
  have hw : Summable fun k ↦ |c k| / A (y k) := by
    refine .of_nonneg_of_le hw0 (fun k ↦ ?_) (hc.abs.mul_left ((A x₀)⁻¹ * K))
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' (hpos x₀ le_rfl)]
    exact hAw x₀ le_rfl k (hyx k)
  let μ : Measure ℝ≥0 := .sum fun k ↦ ENNReal.ofReal (|c k| / A (y k)) • .dirac (y k)
  have hμ : IsFiniteMeasure μ := ⟨by
    simpa [μ, Measure.sum_apply] using hw.tsum_ofReal_lt_top⟩
  refine ⟨μ, hμ, ?_, fun k ↦ ?_⟩
  · have htail (x : ℝ) :
        A x * tailFn μ x = ∑' k, if x < y k then A x * (|c k| / A (y k)) else 0 := by
      have hms : MeasurableSet {p : ℝ≥0 | x < p} :=
        measurableSet_lt measurable_const measurable_coe_nnreal_real
      rw [tailFn_def, measureReal_def, Measure.sum_apply _ hms,
        ENNReal.tsum_toReal_eq fun k ↦ by
          rw [smul_apply, smul_eq_mul]
          finiteness, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      by_cases hk : x < y k <;> simp [hk, ENNReal.toReal_ofReal (hw0 k)]
    simp_rw [htail]
    have key := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ ↦ (0 : ℝ))
      (f := fun (x : ℝ) k ↦ if x < y k then A x * (|c k| / A (y k)) else 0) (hc.abs.mul_left K)
      (fun k ↦ ?_) ?_
    · rwa [tsum_zero] at key
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (y k : ℝ)] with x hx
      simp [hx.not_gt]
    · filter_upwards [eventually_ge_atTop x₀] with x hx k
      split_ifs with hk
      · rw [Real.norm_of_nonneg (mul_nonneg (hpos x hx).le (hw0 k))]
        exact hAw x hx k hk.le
      · rw [norm_zero]
        exact (mul_nonneg (hpos x₀ le_rfl).le (hw0 k)).trans (hAw x₀ le_rfl k (hyx k))
  · refine (div_le_div_of_nonneg_right (le_abs_self _) (hpos _ (hyx k)).le).trans ?_
    rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    refine le_trans ?_ (Measure.le_sum _ k {y k})
    simp

/-- **Laws with a prescribed regularly varying tail and large atoms.** Let `A` be measurable and
regularly varying with index `α > 0`, let `xₙ → ∞` and `εₙ → 0`. There is a probability measure
`F` on `ℝ≥0`, without atom at `0`, with `A x * F((x, ∞)) → 1` as `x → ∞` and with
`F({xₙ}) ≥ εₙ / A xₙ` for infinitely many `n`. By
`MeasureTheory.Measure.tendsto_measureReal_singleton_div_tailFn`, this fails for every `εₙ` that is
eventually bounded below by a positive constant. -/
theorem IsRegularlyVarying.exists_measure_singleton_ge (hA : IsRegularlyVarying α A)
    (hAm : Measurable A) (hα : 0 < α) {xs εs : ℕ → ℝ} (hxs : Tendsto xs atTop atTop)
    (hε : Tendsto εs atTop (𝓝 0)) :
    ∃ F : Measure ℝ≥0, IsProbabilityMeasure F ∧ F {0} = 0 ∧
      Tendsto (fun x ↦ A x * tailFn F x) atTop (𝓝 1) ∧
      ∃ᶠ n in atTop, εs n / A (xs n) ≤ F.real {p : ℝ≥0 | (p : ℝ) = xs n} := by
  -- Beyond some `x₀`, the function `A` is positive and nondecreasing up to a factor `2`.
  obtain ⟨x₀, hx₀, hpos, hK⟩ := hA.exists_forall_le_mul_of_pos hAm hα one_lt_two
  -- A subsequence along which `|εₙ| ≤ 2⁻ᵏ`.
  obtain ⟨φ, hφ, hφε⟩ := extraction_forall_of_eventually fun k : ℕ ↦
    (hε.norm.eventually_le_const (by simp : ‖(0 : ℝ)‖ < (1 / 2) ^ k)).and
      (hxs.eventually_ge_atTop x₀)
  have hcoe (k : ℕ) : ((xs (φ k)).toNNReal : ℝ) = xs (φ k) :=
    Real.coe_toNNReal _ (hx₀.le.trans (hφε k).2)
  obtain ⟨μ₁, _, hμ₁, -⟩ := hA.exists_measure_map_coe_eq_withDensity hAm hα
  obtain ⟨μ₂, _, hμ₂, hatom⟩ := exists_isFiniteMeasure_tendsto_mul_tailFn_zero
    (y := fun k ↦ (xs (φ k)).toNNReal) (c := fun k ↦ εs (φ k)) hpos hK
    (fun k ↦ (hcoe k).symm ▸ (hφε k).2) (.of_norm_bounded summable_geometric_two fun k ↦ (hφε k).1)
  obtain ⟨F, hF, hF0, x₁, hFμ⟩ :=
    (μ₁ + μ₂).exists_isProbabilityMeasure_forall_subset_Ioi ⟨0, measure_ne_top _ _⟩ 0
  refine ⟨F, hF, measure_mono_null (singleton_subset_iff.2 self_mem_Iic) hF0, ?_, ?_⟩
  · have hsum := hμ₁.add hμ₂
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (x₁ : ℝ)] with x hx
    have hsub : {p : ℝ≥0 | x < p} ⊆ Ioi x₁ := fun p hp ↦ by exact_mod_cast hx.trans_lt hp
    rw [← mul_add, tailFn_def F, measureReal_def, hFμ _ hsub, ← measureReal_def,
      measureReal_add_apply, tailFn_def, tailFn_def]
  · refine hφ.tendsto_atTop.frequently (Eventually.frequently ?_)
    filter_upwards [(hxs.comp hφ.tendsto_atTop).eventually_gt_atTop (x₁ : ℝ)]
      with k (hk : (x₁ : ℝ) < xs (φ k))
    have hset : {p : ℝ≥0 | (p : ℝ) = xs (φ k)} = {(xs (φ k)).toNNReal} := by
      ext p
      rw [mem_ofPred_eq, mem_singleton_iff, ← NNReal.coe_inj, hcoe]
    have hmem : (xs (φ k)).toNNReal ∈ Ioi x₁ := by
      rw [mem_Ioi, ← NNReal.coe_lt_coe, hcoe]
      exact hk
    have hle := hatom k
    rw [hcoe] at hle
    rw [hset, measureReal_def, hFμ _ (singleton_subset_iff.2 hmem), ← measureReal_def,
      measureReal_add_apply]
    exact hle.trans (le_add_of_nonneg_left measureReal_nonneg)

end TauCeti
