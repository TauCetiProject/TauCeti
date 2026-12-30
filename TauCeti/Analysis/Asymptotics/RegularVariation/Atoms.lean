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
import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata

/-!
# Atoms of laws with a regularly varying tail

Let `F` be a law on `ℝ≥0` whose tail `tailFn F x = F((x, ∞))` is regularly varying. A single atom
is negligible against the tail: `F({x}) / F((x, ∞)) → 0` as `x → ∞`. Regular variation imposes no
rate in this limit. Given a measurable `A`, regularly varying with index `α > 0`, points `xₙ → ∞`
and any `εₙ → 0`, there is a law `F` with `F((x, ∞)) ∼ 1 / A x` and `F({xₙ}) ≥ εₙ / A xₙ` for
infinitely many `n`.

Laws with such atoms show that regular variation of the tail alone does not give local limit
statements. For example, the renewal measure of `F` has mass at least `F({xₙ})` at `xₙ`. When
`α < 1 / 2` and `εₙ → 0` slowly, this is of larger order than `A xₙ / xₙ`, the order of the mass of
a bounded window at `xₙ` in the strong renewal theorem.

## Main results

* `TauCeti.tendsto_measureReal_singleton_div_tailFn`: `F({x}) / F((x, ∞)) → 0` for a
  measure `F` on `ℝ≥0` with a regularly varying tail.
* `TauCeti.IsRegularlyVarying.exists_measure_singleton_ge`: laws with tail asymptotic to `1 / A`
  and atoms of mass at least `εₙ / A xₙ` at infinitely many of the points `xₙ`.

## Implementation notes

The law is the sum of a part with density `α / (t A t)`, whose tail is asymptotic to `1 / A` by
Karamata's theorem, and of atoms of mass `εₙ / A xₙ` along a subsequence on which `εₙ` is summable.
Potter's bound and dominated convergence for series show that the atoms contribute `o(1 / A)` to
the tail. Finally the mass near `0`, which does not affect the tail at `∞`, is replaced by a point
mass that makes the total equal to `1`.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron.
  J. Probab. 24 (2019), paper no. 72, Remark 10.1 and Lemma 10.2.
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
theorem tendsto_measureReal_singleton_div_tailFn (F : Measure ℝ≥0)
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
  have hfin : F {p : ℝ≥0 | x * c < p} ≠ ∞ := by
    rw [id, tailFn_def, measureReal_def] at hposc
    exact (ENNReal.toReal_pos_iff.1 hposc).2.ne
  have hadd : F.real {p : ℝ≥0 | (p : ℝ) = x} + tailFn F x ≤ tailFn F (x * c) := by
    have hsub : {p : ℝ≥0 | (p : ℝ) = x} ⊆ {p : ℝ≥0 | x * c < p} := fun p (hp : (p : ℝ) = x) ↦
      (mul_lt_of_lt_one_right hx0 hc1).trans_eq hp.symm
    have hsub' : {p : ℝ≥0 | x < p} ⊆ {p : ℝ≥0 | x * c < p} := fun p (hp : x < p) ↦
      (mul_lt_of_lt_one_right hx0 hc1).trans hp
    have hd : Disjoint {p : ℝ≥0 | (p : ℝ) = x} {p : ℝ≥0 | x < p} :=
      disjoint_left.2 fun p (hp : (p : ℝ) = x) (hp' : x < p) ↦ hp'.ne' hp
    rw [tailFn_def, tailFn_def, ← measureReal_union hd
      (measurableSet_lt measurable_const measurable_coe_nnreal_real)
      (measure_ne_top_of_subset hsub hfin) (measure_ne_top_of_subset hsub' hfin)]
    exact measureReal_mono (union_subset hsub hsub') hfin
  rw [div_lt_iff₀ hpos] at hx ⊢
  linarith

/-- The part with a density: a finite measure on `ℝ≥0` with tail asymptotic to `1 / A`. -/
private theorem exists_isFiniteMeasure_tendsto_mul_tailFn (hA : IsRegularlyVarying α A)
    (hAm : Measurable A) (hα : 0 < α) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧
      Tendsto (fun x ↦ A x * tailFn μ x) atTop (𝓝 1) := by
  -- The density `g t = α / (t A t)` has index `-1 - α`.
  set g : ℝ → ℝ := fun t ↦ α * (t * A t)⁻¹ with hg
  have hgm : Measurable g := ((measurable_id.mul hAm).inv).const_mul α
  have hgv : IsRegularlyVarying (-(1 + α)) g := by
    simpa only [Real.rpow_one] using ((isRegularlyVarying_rpow 1).mul hA).inv.const_mul hα
  have hρ : -(1 + α) < -1 := by linarith
  obtain ⟨x₀, hx₀, hgpos, hint⟩ := (eventually_ge_atTop 0).and ((eventually_forall_ge_atTop.2
    hgv.eventually_pos).and (hgv.eventually_integrableOn_Ioi hgm hρ)) |>.exists
  let ν : Measure ℝ := (volume.restrict (Ioi x₀)).withDensity fun t ↦ ENNReal.ofReal (g t)
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hint.2
  refine ⟨ν.map Real.toNNReal, inferInstance, ?_⟩
  -- The tail of this measure is the integral of `g`, and Karamata's theorem applies.
  have htail (x : ℝ) (hx : x₀ ≤ x) : tailFn (ν.map Real.toNNReal) x = ∫ t in Ioi x, g t := by
    have hpre : Real.toNNReal ⁻¹' {p : ℝ≥0 | x < p} = Ioi x := by
      ext t
      simp [(hx₀.trans hx).not_gt]
    rw [tailFn_def, map_measureReal_apply measurable_real_toNNReal
      (measurableSet_lt measurable_const measurable_coe_nnreal_real), hpre, measureReal_def,
      withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi hx), integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦
          (hgpos t (hx.trans (mem_Ioi.1 ht).le)).le)) hgm.aestronglyMeasurable]
  have hlim := ((hgv.tendsto_mul_div_integral_Ioi hgm hρ).inv₀ (by linarith)).const_mul α
  rw [show α * (-(-(1 + α) + 1))⁻¹ = 1 by rw [show -(-(1 + α) + 1) = α by ring,
    mul_inv_cancel₀ hα.ne']] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop x₀, hA.eventually_pos, eventually_gt_atTop 0]
    with x hx hAx hx0
  rw [htail x hx]
  simp only [hg]
  field_simp

/-- The atoms: a finite measure on `ℝ≥0` with atoms of mass at least `c k / A (y k)` at given
points `y k ≥ x₀`, whose tail is `o(1 / A)`. Here `c` is summable and, on `[x₀, ∞)`, `A` is
positive and nondecreasing up to the constant factor `K`. -/
private theorem exists_isFiniteMeasure_tendsto_mul_tailFn_zero {x₀ K : ℝ}
    (hpos : ∀ x ≥ x₀, 0 < A x) (hK : ∀ x y, x₀ ≤ x → x ≤ y → A x ≤ K * A y) {y : ℕ → ℝ≥0}
    {c : ℕ → ℝ} (hyx : ∀ k, x₀ ≤ y k) (hc0 : ∀ k, 0 ≤ c k) (hc : Summable c) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ Tendsto (fun x ↦ A x * tailFn μ x) atTop (𝓝 0) ∧
      ∀ k, c k / A (y k) ≤ μ.real {y k} := by
  have hw0 (k : ℕ) : 0 ≤ c k / A (y k) := div_nonneg (hc0 k) (hpos _ (hyx k)).le
  have hAw (x : ℝ) (hx : x₀ ≤ x) (k : ℕ) (hxy : x ≤ y k) : A x * (c k / A (y k)) ≤ K * c k := by
    rw [mul_div_left_comm, mul_comm K]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hpos _ (hyx k))).2 (hK _ _ hx hxy)) (hc0 k)
  have hw : Summable fun k ↦ c k / A (y k) := by
    refine .of_nonneg_of_le hw0 (fun k ↦ ?_) (hc.mul_left ((A x₀)⁻¹ * K))
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' (hpos x₀ le_rfl)]
    exact hAw x₀ le_rfl k (hyx k)
  let μ : Measure ℝ≥0 := .sum fun k ↦ ENNReal.ofReal (c k / A (y k)) • .dirac (y k)
  have hμ : IsFiniteMeasure μ := ⟨by
    simpa [μ, Measure.sum_apply] using hw.tsum_ofReal_lt_top⟩
  refine ⟨μ, hμ, ?_, fun k ↦ ?_⟩
  · have htail (x : ℝ) :
        A x * tailFn μ x = ∑' k, if x < y k then A x * (c k / A (y k)) else 0 := by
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
      (f := fun (x : ℝ) k ↦ if x < y k then A x * (c k / A (y k)) else 0) (hc.mul_left K)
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
  · rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    refine le_trans ?_ (Measure.le_sum_apply _ _)
    refine le_trans ?_ (le_tsum _ k)
    simp

/-- A finite measure on `ℝ≥0` can be changed near `0` into a probability measure without an atom
at `0`. -/
private theorem exists_isProbabilityMeasure_forall_eq (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    ∃ F : Measure ℝ≥0, IsProbabilityMeasure F ∧ F {0} = 0 ∧
      ∃ x₁ : ℝ≥0, ∀ s ⊆ Ioi x₁, MeasurableSet s → F.real s = μ.real s := by
  obtain ⟨x₁, hx₁, hμ⟩ : ∃ x₁ : ℝ≥0, 0 < x₁ ∧ μ (Ioi x₁) ≤ 1 := by
    obtain ⟨x, hx, hx0⟩ := (((tendsto_tailFn_atTop μ).eventually (gt_mem_nhds one_pos)).and
      (eventually_gt_atTop 0)).exists
    lift x to ℝ≥0 using hx0.le
    refine ⟨x, by exact_mod_cast hx0, ?_⟩
    rw [tailFn_coe] at hx
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
    exact hx.le
  refine ⟨μ.restrict (Ioi x₁) + (1 - μ (Ioi x₁)) • .dirac x₁, ⟨?_⟩, ?_, x₁, fun s hs hsm ↦ ?_⟩
  · simp [add_tsub_cancel_of_le hμ]
  · simp [hx₁.ne', Measure.restrict_apply]
  · have hx₁s : x₁ ∉ s := fun h ↦ (hs h).false
    simp [measureReal_def, Measure.restrict_apply hsm, inter_eq_left.2 hs, hsm, hx₁s]

/-- **Laws with a prescribed regularly varying tail and large atoms.** Let `A` be measurable and
regularly varying with index `α > 0`, let `xₙ → ∞` and `εₙ → 0`. There is a probability measure
`F` on `ℝ≥0`, without atom at `0`, with `A x * F((x, ∞)) → 1` as `x → ∞` and with
`F({xₙ}) ≥ εₙ / A xₙ` for infinitely many `n`. By `tendsto_measureReal_singleton_div_tailFn`, no
`εₙ` bounded away from `0` is possible here. -/
theorem IsRegularlyVarying.exists_measure_singleton_ge (hA : IsRegularlyVarying α A)
    (hAm : Measurable A) (hα : 0 < α) {xs εs : ℕ → ℝ} (hxs : Tendsto xs atTop atTop)
    (hε : Tendsto εs atTop (𝓝 0)) :
    ∃ F : Measure ℝ≥0, IsProbabilityMeasure F ∧ F {0} = 0 ∧
      Tendsto (fun x ↦ A x * tailFn F x) atTop (𝓝 1) ∧
      ∃ᶠ n in atTop, εs n / A (xs n) ≤ F.real {p : ℝ≥0 | (p : ℝ) = xs n} := by
  -- Beyond some `x₀`, the function `A` is positive and nondecreasing up to a factor `2`.
  obtain ⟨x₀, hx₀, hpos, hK⟩ := hA.exists_forall_le_mul_of_pos hAm hα one_lt_two
  -- A subsequence along which `εₙ ≤ 2⁻ᵏ`.
  obtain ⟨φ, hφ, hφε⟩ := extraction_forall_of_eventually fun k : ℕ ↦
    (hε.eventually_le_const (by positivity : (0 : ℝ) < (1 / 2) ^ k)).and
      (hxs.eventually_ge_atTop x₀)
  have hcoe (k : ℕ) : ((xs (φ k)).toNNReal : ℝ) = xs (φ k) :=
    Real.coe_toNNReal _ (hx₀.le.trans (hφε k).2)
  obtain ⟨μ₁, _, hμ₁⟩ := exists_isFiniteMeasure_tendsto_mul_tailFn hA hAm hα
  obtain ⟨μ₂, _, hμ₂, hatom⟩ := exists_isFiniteMeasure_tendsto_mul_tailFn_zero
    (y := fun k ↦ (xs (φ k)).toNNReal) (c := fun k ↦ max (εs (φ k)) 0) hpos hK
    (fun k ↦ (hcoe k).symm ▸ (hφε k).2) (fun _ ↦ le_max_right _ _)
    (.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun k ↦ max_le (hφε k).1 (by positivity)) summable_geometric_two)
  obtain ⟨F, hF, hF0, x₁, hFμ⟩ := exists_isProbabilityMeasure_forall_eq (μ₁ + μ₂)
  refine ⟨F, hF, hF0, ?_, ?_⟩
  · have hsum := hμ₁.add hμ₂
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (x₁ : ℝ)] with x hx
    have hsub : {p : ℝ≥0 | x < p} ⊆ Ioi x₁ := fun p hp ↦ by exact_mod_cast hx.trans_lt hp
    rw [← mul_add, tailFn_def F, hFμ _ hsub
      (measurableSet_lt measurable_const measurable_coe_nnreal_real), measureReal_add_apply,
      tailFn_def, tailFn_def]
  · refine hφ.tendsto_atTop.frequently (Eventually.frequently ?_)
    filter_upwards [(hxs.comp hφ.tendsto_atTop).eventually_gt_atTop (x₁ : ℝ)]
      with k (hk : (x₁ : ℝ) < xs (φ k))
    have hset : {p : ℝ≥0 | (p : ℝ) = xs (φ k)} = {(xs (φ k)).toNNReal} := by
      ext p
      rw [mem_ofPred_eq, mem_singleton_iff, ← hcoe k, NNReal.coe_inj, Real.toNNReal_coe]
    have hmem : (xs (φ k)).toNNReal ∈ Ioi x₁ := by
      rw [mem_Ioi, ← NNReal.coe_lt_coe, hcoe]
      exact hk
    have hle := hatom k
    rw [hcoe] at hle
    rw [hset, hFμ _ (singleton_subset_iff.2 hmem) (measurableSet_singleton _),
      measureReal_add_apply]
    calc εs (φ k) / A (xs (φ k)) ≤ max (εs (φ k)) 0 / A (xs (φ k)) := by
          gcongr
          · exact (hpos _ (hφε k).2).le
          · exact le_max_left _ _
      _ ≤ _ := hle.trans (le_add_of_nonneg_left measureReal_nonneg)

end TauCeti
