/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.HeightProcess.Exploration
public import TauCeti.Probability.Quantile

/-!
# Erasure and concatenation of measures on heights

The exploration process `ρ_t` of a Lévy process without negative jumps is a finite measure on
heights, and its evolution is described by two operations on such measures (Duquesne and
Le Gall, §1.2, p. 28).

* The **erasure** `k_a μ` (`MeasureTheory.Measure.killTop`) removes mass `a` from the top of `μ`:
  for finite `μ`, it is the finite measure with distribution function
  `k_a μ (-∞, r] = μ (-∞, r] ∧ (μ ℝ - a)` (`MeasureTheory.Measure.killTop_apply_Iic`). It is `μ`
  for `a ≤ 0` and `0` for `a ≥ μ ℝ`.
* The **concatenation** `[μ, ν] = μ + ν (· - H(μ))` (`MeasureTheory.Measure.concatMeasure`)
  stacks `ν` on top of `μ`, by translating it by the top `H(μ)` of `μ`
  (`MeasureTheory.Measure.topHeight`).

For a spectrally positive Lévy process without Brownian part, these operations describe the
exploration process after a stopping time `τ` (Duquesne and Le Gall, (1.13)): almost surely, if
`I'_t` is the running infimum of the path restarted at `τ`, then `ρ_{τ+t} = [k_{-I'_t} ρ_τ, ρ'_t]`.
The restarted path first uses up the mass `-I'_t` from the top of `ρ_τ`, and its own exploration
`ρ'_t` is stacked on what remains. The same operations give the height process started from a
measure `μ`, the top of `[k_{-I_t} μ, ρ_t]`.

This file proves the measure-theoretic properties of the two operations:

* the erasure has total mass `μ ℝ - a` (`MeasureTheory.Measure.killTop_apply_univ`); for a
  finite measure, it is determined by its distribution function and lies below `μ`
  (`MeasureTheory.Measure.killTop_le`), so when `μ` also has no mass above some level, its top
  is at most that of `μ` (`MeasureTheory.Measure.topHeight_killTop_le`);
* successive erasures add up (`MeasureTheory.Measure.killTop_killTop`), and the erasure of a
  finite measure decreases as the erased mass grows (`MeasureTheory.Measure.killTop_anti`);
* the concatenation adds total masses and, for measures with no mass above some level, tops
  (`MeasureTheory.Measure.topHeight_concatMeasure`), so it is associative when the two lower
  measures have no mass above some level (`MeasureTheory.Measure.concatMeasure_assoc`);
* **the erasure rule** (`MeasureTheory.Measure.killTop_concatMeasure_of_le`,
  `MeasureTheory.Measure.killTop_concatMeasure_of_ge`): for finite `μ` with no mass above some
  level and finite `ν` carried by `[0, ∞)`, erasing mass `m` from `[μ, ν]` erases from `ν` first
  and then from `μ`: `k_m [μ, ν] = [μ, k_m ν]` for `m ≤ ν ℝ`, and `k_m [μ, ν] = k_{m - ν ℝ} μ` for
  `m ≥ ν ℝ`. It is what makes the identity `ρ_{τ+t} = [k_{-I'_t} ρ_τ, ρ'_t]` compatible with a
  second restart.

## Main declarations

* `MeasureTheory.Measure.killTop`: the erasure `k_a μ`.
* `MeasureTheory.Measure.concatMeasure`: the concatenation `[μ, ν]`.
* `MeasureTheory.Measure.killTop_apply_Iic`: the distribution function of the erasure.
* `MeasureTheory.Measure.killTop_concatMeasure_of_le`,
  `MeasureTheory.Measure.killTop_concatMeasure_of_ge`: the erasure rule.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.2, pp. 27–29, and Proposition 1.2.3.
* T. Duquesne and J.-F. Le Gall, *Probabilistic and fractal aspects of Lévy trees*, Probab.
  Theory Related Fields 131 (2005), §3.3, p. 16.
-/

public section

open Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {μ ν : Measure ℝ} {a b m h₀ h₁ : ℝ}

/-! ### The erasure -/

/-- The **erasure** `k_a μ` of mass `a` from the top of a measure `μ` on heights: the measure with
distribution function `k_a μ (-∞, r] = μ (-∞, r] ∧ (μ ℝ - a)`
(`MeasureTheory.Measure.killTop_apply_Iic`, for finite `μ`). It keeps `μ` below the point `q` where
the distribution function of `μ` reaches the level `μ ℝ - a`, which is the quantile
(`MeasureTheory.Measure.quantile`) of the normalized law `(μ ℝ)⁻¹ • μ` at `(μ ℝ - a) / μ ℝ`, and
the part of the atom at `q` needed to reach that level. It is `μ` for `a ≤ 0` and `0` once
`a ≥ μ ℝ`. -/
noncomputable def killTop (a : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  let m := μ univ - ENNReal.ofReal a
  let q := ((μ univ)⁻¹ • μ).quantile (m / μ univ).toReal
  if a ≤ 0 then μ else if m = 0 then 0 else μ.restrict (Iio q) + (m - μ (Iio q)) • dirac q

/-- Erasing a nonpositive mass does nothing. -/
theorem killTop_of_nonpos (ha : a ≤ 0) (μ : Measure ℝ) : killTop a μ = μ := by
  simp [killTop, ha]

/-- For finite `μ`, `a > 0` and `μ ℝ - a ≠ 0`, the erasure keeps `μ` below a point `q` and the
part of the atom at `q` that reaches the level `μ ℝ - a`: `μ (-∞, r] < μ ℝ - a` for `r < q`, while
`μ (-∞, q) ≤ μ ℝ - a ≤ μ (-∞, q]`. These are the defining properties of the quantile of the
normalized law. -/
private theorem exists_killTop_eq [IsFiniteMeasure μ] (ha : 0 < a)
    (hm : μ univ - ENNReal.ofReal a ≠ 0) :
    ∃ q : ℝ, killTop a μ =
        μ.restrict (Iio q) + (μ univ - ENNReal.ofReal a - μ (Iio q)) • dirac q ∧
      (∀ r < q, μ (Iic r) < μ univ - ENNReal.ofReal a) ∧
      μ univ - ENNReal.ofReal a ≤ μ (Iic q) ∧ μ (Iio q) ≤ μ univ - ENNReal.ofReal a := by
  set m := μ univ - ENNReal.ofReal a with hm_def
  have hU := measure_ne_top μ univ
  have hmμ : m < μ univ := ENNReal.sub_lt_self hU
    (fun h ↦ hm (by rw [hm_def, h, zero_tsub])) (ENNReal.ofReal_pos.2 ha).ne'
  have hU₀ : μ univ ≠ 0 := (hmμ.trans_le' bot_le).ne'
  set ν := (μ univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel hU₀ hU]⟩
  -- Under the normalization, the level `m` becomes `t = m / μ ℝ ∈ (0, 1)`.
  have hν (s : Set ℝ) : ν.real s = (μ s).toReal / (μ univ).toReal := by
    rw [measureReal_def, smul_apply, smul_eq_mul, ← ENNReal.div_eq_inv_mul, ENNReal.toReal_div]
  have hdiv {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
      x.toReal / (μ univ).toReal ≤ y.toReal / (μ univ).toReal ↔ x ≤ y := by
    rw [div_le_div_iff_of_pos_right (ENNReal.toReal_pos hU₀ hU), ENNReal.toReal_le_toReal hx hy]
  have hle_iff (s : Set ℝ) : (m / μ univ).toReal ≤ ν.real s ↔ m ≤ μ s := by
    rw [hν, ENNReal.toReal_div, hdiv hmμ.ne_top (measure_ne_top μ s)]
  have hle_iff' (s : Set ℝ) : ν.real s ≤ (m / μ univ).toReal ↔ μ s ≤ m := by
    rw [hν, ENNReal.toReal_div, hdiv (measure_ne_top μ s) hmμ.ne_top]
  set t := (m / μ univ).toReal
  have ht₀ : 0 < t :=
    ENNReal.toReal_pos (ENNReal.div_pos hm hU).ne' (ENNReal.div_ne_top hmμ.ne_top hU₀)
  have ht₁ : t < 1 := lt_of_not_ge fun h ↦ hmμ.not_ge ((hle_iff' univ).1 (by simpa using h))
  refine ⟨ν.quantile t, by simp only [killTop, ha.not_ge, ite_false, ← hm_def, hm]; rfl,
    fun r hr ↦ lt_of_not_ge fun h ↦ ((lt_quantile_iff ν ht₀ ht₁).1 hr).not_ge ?_, ?_, ?_⟩
  · rw [cdf_eq_real]
    exact (hle_iff _).2 h
  · exact (hle_iff _).1 ((cdf_eq_real ν _).symm.trans_ge (le_cdf_quantile ν ht₁))
  · exact (hle_iff' _).1 (measureReal_Iio_quantile_le ν ht₀)

/-- If no mass is left after erasing `a > 0`, the erasure is zero. -/
private theorem killTop_of_tsub_eq_zero (ha : 0 < a) (hm : μ univ - ENNReal.ofReal a = 0) :
    killTop a μ = 0 := by
  simp [killTop, ha.not_ge, hm]

/-- **The distribution function of the erasure**: `k_a μ (-∞, r] = μ (-∞, r] ∧ (μ ℝ - a)`. -/
@[simp] theorem killTop_apply_Iic [IsFiniteMeasure μ] (a r : ℝ) :
    killTop a μ (Iic r) = min (μ (Iic r)) (μ univ - ENNReal.ofReal a) := by
  rcases le_or_gt a 0 with ha | ha
  · rw [killTop_of_nonpos ha, ENNReal.ofReal_of_nonpos ha, tsub_zero,
      min_eq_left (measure_mono (subset_univ _))]
  by_cases hm : μ univ - ENNReal.ofReal a = 0
  · simp [killTop_of_tsub_eq_zero ha hm, hm]
  obtain ⟨q, hk, hlt, hle, hIio⟩ := exists_killTop_eq ha hm
  rw [hk, add_apply, smul_apply, restrict_apply measurableSet_Iic, dirac_apply' _ measurableSet_Iic,
    smul_eq_mul]
  rcases lt_or_ge r q with hrq | hrq
  · rw [inter_eq_left.2 (Iic_subset_Iio.2 hrq), indicator_of_notMem (by simpa using hrq), mul_zero,
      add_zero, min_eq_left (hlt r hrq).le]
  · rw [inter_eq_right.2 (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 hrq)),
      indicator_of_mem (mem_Iic.2 hrq), Pi.one_apply, mul_one, add_tsub_cancel_of_le hIio,
      min_eq_right (hle.trans (measure_mono (Iic_subset_Iic.2 hrq)))]

@[simp] theorem killTop_zero_left (μ : Measure ℝ) : killTop 0 μ = μ :=
  killTop_of_nonpos le_rfl μ

@[simp] theorem killTop_zero_right (a : ℝ) : killTop a 0 = 0 := by
  simp [killTop]

/-- The erasure of mass from a finite measure lies below it. -/
theorem killTop_le [IsFiniteMeasure μ] (a : ℝ) : killTop a μ ≤ μ := by
  rcases le_or_gt a 0 with ha | ha
  · rw [killTop_of_nonpos ha]
  by_cases hm : μ univ - ENNReal.ofReal a = 0
  · exact (killTop_of_tsub_eq_zero ha hm).symm ▸ Measure.zero_le μ
  obtain ⟨q, hk, -, hle, -⟩ := exists_killTop_eq ha hm
  -- The atom kept at `q` is at most the atom of `μ` at `q`.
  have hc : μ univ - ENNReal.ofReal a - μ (Iio q) ≤ μ {q} := by
    rw [tsub_le_iff_left, ← measure_union (disjoint_singleton_right.2 (lt_irrefl q))
      (measurableSet_singleton q), Iio_union_right]
    exact hle
  calc killTop a μ ≤ μ.restrict (Iio q) + μ.restrict {q} := by
        rw [hk, restrict_singleton]
        gcongr
    _ = μ.restrict (Iic q) := by
        rw [← restrict_union (disjoint_singleton_right.2 (lt_irrefl q))
          (measurableSet_singleton q), Iio_union_right]
    _ ≤ μ := restrict_le_self

/-- The erasure of mass `a` has total mass `μ ℝ - a`. For an infinite measure both sides are `∞`. -/
@[simp] theorem killTop_apply_univ (a : ℝ) (μ : Measure ℝ) :
    killTop a μ univ = μ univ - ENNReal.ofReal a := by
  by_cases hμ : IsFiniteMeasure μ
  · have h := (tendsto_measure_Iic_atTop μ).min
      (tendsto_const_nhds (x := μ univ - ENNReal.ofReal a))
    simp_rw [← killTop_apply_Iic, min_eq_right tsub_le_self] at h
    exact tendsto_nhds_unique (tendsto_measure_Iic_atTop _) h
  rcases le_or_gt a 0 with ha | ha
  · rw [killTop_of_nonpos ha, ENNReal.ofReal_of_nonpos ha, tsub_zero]
  -- For an infinite measure, the kept part and the kept atom add up to `∞`.
  have hm : μ univ - ENNReal.ofReal a = ⊤ := by
    rw [not_lt_top_iff.1 fun h ↦ hμ ⟨h⟩, ENNReal.top_sub ENNReal.ofReal_ne_top]
  simp only [killTop, ha.not_ge, ite_false, hm, ENNReal.top_ne_zero, add_apply, smul_apply,
    restrict_apply_univ, measure_univ, smul_eq_mul, mul_one]
  exact add_tsub_cancel_of_le le_top

instance isFiniteMeasure_killTop [IsFiniteMeasure μ] (a : ℝ) : IsFiniteMeasure (killTop a μ) :=
  ⟨by rw [killTop_apply_univ]; exact tsub_le_self.trans_lt (measure_lt_top μ _)⟩

/-- The erasure of mass `a` vanishes exactly when `a ≥ μ ℝ`. -/
@[simp] theorem killTop_eq_zero_iff : killTop a μ = 0 ↔ μ univ ≤ ENNReal.ofReal a := by
  rw [← measure_univ_eq_zero, killTop_apply_univ, tsub_eq_zero_iff_le]

/-- Successive erasures of nonnegative masses add up: `k_a (k_b μ) = k_{a + b} μ`. -/
theorem killTop_killTop [IsFiniteMeasure μ] (ha : 0 ≤ a) (hb : 0 ≤ b) :
    killTop a (killTop b μ) = killTop (a + b) μ := by
  refine ext_of_Iic _ _ fun r ↦ ?_
  rw [killTop_apply_Iic, killTop_apply_Iic, killTop_apply_univ, killTop_apply_Iic,
    min_assoc, min_eq_right tsub_le_self, ENNReal.ofReal_add ha hb, tsub_tsub, add_comm]

/-- Erasing more mass from a finite measure leaves a smaller measure. -/
theorem killTop_anti [IsFiniteMeasure μ] (hab : a ≤ b) : killTop b μ ≤ killTop a μ := by
  rcases le_total a 0 with ha | ha
  · exact (killTop_le b).trans_eq (killTop_of_nonpos ha μ).symm
  · rw [← sub_add_cancel b a, ← killTop_killTop (sub_nonneg.2 hab) ha]
    exact killTop_le _

/-- The top of an erasure is at most the top of the measure, for a finite measure with no mass
above some level. -/
theorem topHeight_killTop_le [IsFiniteMeasure μ] (hμ : μ (Ioi h₀) = 0) (a : ℝ) :
    (killTop a μ).topHeight ≤ μ.topHeight :=
  topHeight_mono (absolutelyContinuous_of_le (killTop_le a)) hμ

/-! ### The concatenation -/

/-- The **concatenation** `[μ, ν] = μ + ν (· - H(μ))` of two measures on heights: `ν` translated
by the top `H(μ)` of `μ` (`MeasureTheory.Measure.topHeight`) and stacked on `μ`. -/
noncomputable def concatMeasure (μ ν : Measure ℝ) : Measure ℝ :=
  μ + ν.map (· + μ.topHeight)

theorem concatMeasure_def (μ ν : Measure ℝ) :
    concatMeasure μ ν = μ + ν.map (· + μ.topHeight) := (rfl)

theorem concatMeasure_apply (μ ν : Measure ℝ) (s : Set ℝ) :
    concatMeasure μ ν s = μ s + ν ((· + μ.topHeight) ⁻¹' s) := by
  rw [concatMeasure_def, add_apply, (measurableEmbedding_addRight _).map_apply]

@[simp] theorem concatMeasure_apply_Iic (μ ν : Measure ℝ) (r : ℝ) :
    concatMeasure μ ν (Iic r) = μ (Iic r) + ν (Iic (r - μ.topHeight)) := by
  rw [concatMeasure_apply, preimage_add_const_Iic]

@[simp] theorem concatMeasure_apply_univ (μ ν : Measure ℝ) :
    concatMeasure μ ν univ = μ univ + ν univ := by
  rw [concatMeasure_apply, preimage_univ]

@[simp] theorem concatMeasure_zero_left (ν : Measure ℝ) : concatMeasure 0 ν = ν := by
  simp [concatMeasure_def]

@[simp] theorem concatMeasure_zero_right (μ : Measure ℝ) : concatMeasure μ 0 = μ := by
  simp [concatMeasure_def]

instance isFiniteMeasure_concatMeasure [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (concatMeasure μ ν) :=
  ⟨by simp [measure_lt_top]⟩

/-- The concatenation has no mass above `max h₀ (h₁ + H(μ))` when `μ` has none above `h₀` and `ν`
none above `h₁`. This is the hypothesis needed to concatenate or erase further. -/
theorem concatMeasure_apply_Ioi_max_eq_zero (hμ : μ (Ioi h₀) = 0) (hν : ν (Ioi h₁) = 0) :
    concatMeasure μ ν (Ioi (max h₀ (h₁ + μ.topHeight))) = 0 := by
  rw [concatMeasure_apply, preimage_add_const_Ioi, add_eq_zero]
  exact ⟨measure_mono_null (Ioi_subset_Ioi (le_max_left _ _)) hμ,
    measure_mono_null (Ioi_subset_Ioi (le_sub_iff_add_le.2 (le_max_right _ _))) hν⟩

/-- **The top of a concatenation** is the sum of the tops, for measures with no mass above some
level. -/
theorem topHeight_concatMeasure (hμ : μ (Ioi h₀) = 0) (hν : ν (Ioi h₁) = 0) :
    (concatMeasure μ ν).topHeight = μ.topHeight + ν.topHeight := by
  refine le_antisymm (topHeight_le (add_nonneg (topHeight_nonneg μ) (topHeight_nonneg ν)) ?_) ?_
  · rw [concatMeasure_apply, preimage_add_const_Ioi, add_sub_cancel_left, add_eq_zero]
    exact ⟨measure_mono_null (Ioi_subset_Ioi (le_add_of_nonneg_right (topHeight_nonneg ν)))
      (measure_Ioi_topHeight hμ), measure_Ioi_topHeight hν⟩
  · have h := measure_Ioi_topHeight (concatMeasure_apply_Ioi_max_eq_zero hμ hν)
    rw [concatMeasure_apply, preimage_add_const_Ioi, add_eq_zero] at h
    have hle : μ.topHeight ≤ (concatMeasure μ ν).topHeight := topHeight_le (topHeight_nonneg _) h.1
    have := topHeight_le (sub_nonneg.2 hle) h.2
    linarith

/-- **The concatenation is associative**, `[[μ, ν], ξ] = [μ, [ν, ξ]]`, when `μ` and `ν` have no
mass above some level. -/
theorem concatMeasure_assoc (hμ : μ (Ioi h₀) = 0) (hν : ν (Ioi h₁) = 0) (ξ : Measure ℝ) :
    concatMeasure (concatMeasure μ ν) ξ = concatMeasure μ (concatMeasure ν ξ) := by
  rw [concatMeasure_def _ ξ, topHeight_concatMeasure hμ hν, concatMeasure_def μ ν,
    concatMeasure_def μ, concatMeasure_def ν, Measure.map_add _ _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), add_assoc]
  simp only [Function.comp_def, add_assoc, add_comm ν.topHeight]

/-! ### The erasure rule -/

/-- **The erasure rule**, for an erased mass at most the mass of the upper measure: erasing mass
`m ≤ ν ℝ` from `[μ, ν]` erases it from `ν`, `k_m [μ, ν] = [μ, k_m ν]`. Here `μ` has no mass
above some level and `ν` is carried by `[0, ∞)`. -/
theorem killTop_concatMeasure_of_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Ioi h₀) = 0) (hν : ν (Iio 0) = 0) (hm : ENNReal.ofReal m ≤ ν univ) :
    killTop m (concatMeasure μ ν) = concatMeasure μ (killTop m ν) := by
  refine ext_of_Iic _ _ fun r ↦ ?_
  rw [killTop_apply_Iic, concatMeasure_apply_univ, concatMeasure_apply_Iic, concatMeasure_apply_Iic,
    killTop_apply_Iic,
    (ENNReal.cancel_of_ne ENNReal.ofReal_ne_top).add_tsub_assoc_of_le hm]
  rcases lt_or_ge r μ.topHeight with hr | hr
  · rw [measure_mono_null (Iic_subset_Iio.2 (sub_neg.2 hr)) hν, add_zero, zero_min, add_zero,
      min_eq_left ((measure_mono (subset_univ _)).trans le_self_add)]
  · rw [measure_Iic_eq_measure_univ_of_topHeight_le hμ hr, min_add_add_left]

/-- **The erasure rule**, for an erased mass at least the mass of the upper measure: erasing mass
`m ≥ ν ℝ` from `[μ, ν]` uses up `ν` and erases the rest from `μ`,
`k_m [μ, ν] = k_{m - ν ℝ} μ`. Here `μ` has no mass above some level and `ν` is carried by
`[0, ∞)`. -/
theorem killTop_concatMeasure_of_ge [IsFiniteMeasure μ] (hμ : μ (Ioi h₀) = 0)
    (hν : ν (Iio 0) = 0) (hm : ν univ ≤ ENNReal.ofReal m) :
    killTop m (concatMeasure μ ν) = killTop (m - (ν univ).toReal) μ := by
  have : IsFiniteMeasure ν := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  refine ext_of_Iic _ _ fun r ↦ ?_
  have hc : μ univ + ν univ - ENNReal.ofReal m =
      μ univ - ENNReal.ofReal (m - (ν univ).toReal) := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    conv_lhs => rw [← tsub_add_cancel_of_le hm]
    exact ENNReal.add_sub_add_eq_sub_right (measure_ne_top ν _)
  rw [killTop_apply_Iic, concatMeasure_apply_univ, concatMeasure_apply_Iic, killTop_apply_Iic, hc]
  rcases lt_or_ge r μ.topHeight with hr | hr
  · rw [measure_mono_null (Iic_subset_Iio.2 (sub_neg.2 hr)) hν, add_zero]
  · rw [measure_Iic_eq_measure_univ_of_topHeight_le hμ hr, min_eq_right tsub_le_self,
      min_eq_right (tsub_le_self.trans le_self_add)]

end MeasureTheory.Measure
