/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
import TauCeti.Analysis.SpecialFunctions.Pow.NatScaling
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.InfinitelyDivisible.Gaussian
import TauCeti.Probability.InfinitelyDivisible.Representation

/-!
# Classification of the stable laws on the line

A nondegenerate law on `ℝ` is stable when, for every `n ≥ 1`, the sum of `n` independent draws has
the law of `a X + b` for some `a > 0` and `b`. This file shows that these laws are exactly the laws
`stableMeasure α β s m` with `0 < α ≤ 2`, `|β| ≤ 1` and `s > 0`, in Nolan's `S₀` parameterization,
and that `α` is the index: `a = n ^ (1 / α)`. In particular the limit in distribution of normalized
sums of independent identically distributed variables, when it is not a point mass, is one of these
laws. It then has the bounded continuous density `TauCeti.Probability.stablePDFReal α β s m`, by
`TauCeti.Probability.stableMeasure_eq_withDensity`.

The proof reads the parameters off the Lévy–Khintchine triplet `(b, σ², ν)` of a stable law. The
stability relation says that `n ν` is the image of `ν` under `x ↦ a n x` and that
`n σ² = (a n)² σ²`. If `ν = 0` the law is normal. If `ν ≠ 0`, the tails of `ν` are monotone and are
multiplied by `n` when the variable is divided by `a n`, so they are multiples of `x ^ (-α)` and
`a n = n ^ (1 / α)`. Integrability of `min 1 x²` forces `α < 2`, and then `σ² = 0`. The weights of
the two tails give `β` and `s`, and the drift gives `m`.

## Main results

* `TauCeti.IsStableLaw.exists_eq_stableMeasure`: a stable law is a law `stableMeasure α β s m`.
* `TauCeti.isStableLaw_iff_exists_eq_stableMeasure` and
  `TauCeti.isStableLawWithIndex_iff_exists_eq_stableMeasure`: the classification of the stable laws,
  and of those with a given index.
* `TauCeti.isStableLaw_iff_levyTriplet`: a law that is not a point mass is stable exactly when its
  Lévy measure is zero, or it has no Gaussian part and its Lévy measure has a power-law density.
* `TauCeti.IsStableLaw.exists_index`: a stable law has an index `0 < α ≤ 2`.
* `TauCeti.IsStableLaw.levyMeasure_singleton` and `TauCeti.IsStableLaw.levyMeasure_setOf_abs_eq`:
  the Lévy measure of a stable law has no atoms, and does not charge the spheres `{|x| = r}`.
* `TauCeti.IsStableLaw.integrable_charFun`: the characteristic function of a stable law is
  integrable.
* `TauCeti.IsStableLawWithIndex.exists_eq_gaussianReal`: a stable law of index `2` is normal.
* `TauCeti.IsStableLawWithIndex.index_le_two`: the index of a stable law is at most `2`.
* `TauCeti.IsStableLawWithIndex.integrable_id_iff`: a stable law of index `α` has a mean exactly
  when `α > 1`.
* `TauCeti.Probability.iidSumLaw_stableMeasure`: the law of a sum of independent draws from
  `stableMeasure α β s m`.
* `ProbabilityTheory.iIndepFun.exists_eq_stableMeasure_of_tendstoInDistribution`: a limit of
  normalized sums that is not a point mass is a law `stableMeasure α β s m` with `s > 0`.
* `TauCeti.LevyTriplet.exists_levyMeasure_eq_map_of_smul_eq_map`: a nonzero Lévy measure `ν` such
  that every `n ν` is a dilation of `ν` is a dilation of a stable Lévy measure.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Theorem 16.22 and Remark 16.23, p. 383, and Theorem 16.27, p. 387.
* V. V. Petrov, *Sums of Independent Random Variables*, Ergebnisse der Mathematik 82, Springer,
  1975, Theorems IV.11 and IV.12, pp. 89-90.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.8.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace Probability

variable {α β : ℝ}

/-! ### The laws `stableMeasure α β s m` are stable -/

/-- **Sums of independent draws from a stable law.** The sum of `n` independent draws from
`stableMeasure α β s m` has the law of the same shape and skewness with scale `n ^ (1 / α) s` and
with `n` times the `S₁` location. For `n = 0` the scale is `0` and the law is `δ₀`. -/
theorem iidSumLaw_stableMeasure (hα : α ∈ Ioc 0 2) (hβ : |β| ≤ 1) (s : ℝ≥0) (m : ℝ) (n : ℕ) :
    iidSumLaw (stableMeasure α β s m) n = stableMeasure α β (n ^ α⁻¹ * s)
      (n * stableS1Location α β s m - stableS1Location α β (n ^ α⁻¹ * s) 0) := by
  have := isProbabilityMeasure_stableMeasure hα hβ s m
  have hs (k : ℕ) : (((k : ℝ≥0) ^ α⁻¹ * s : ℝ≥0) : ℝ) ^ α = k * (s : ℝ) ^ α := by
    push_cast
    rw [mul_rpow (by positivity) s.coe_nonneg, rpow_inv_rpow k.cast_nonneg hα.1.ne']
  rw [iidSumLaw_eq_convolutionPower]
  induction n with
  | zero => simp [hα, hβ, hα.1.ne']
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih]
    refine stableMeasure_conv_stableMeasure_of_eq hα hβ hβ hβ ?_ ?_ ?_
    · rw [hs, hs]
      push_cast
      ring
    · rw [hs, hs]
      push_cast
      ring
    · rw [stableS1Location_eq_add, stableS1Location_eq_add (m := _ - _)]
      push_cast
      ring

/-- **The stable family consists of stable laws.** For `0 < α ≤ 2`, `|β| ≤ 1` and `s > 0`, the law
`stableMeasure α β s m` is stable with index `α`. -/
theorem isStableLawWithIndex_stableMeasure (hα : α ∈ Ioc 0 2) (hβ : |β| ≤ 1) {s : ℝ≥0}
    (hs : 0 < s) (m : ℝ) : IsStableLawWithIndex α (stableMeasure α β s m) := by
  refine isStableLawWithIndex_iff.2 ⟨isProbabilityMeasure_stableMeasure hα hβ s m,
    not_isDegenerate_stableMeasure hs m, fun n hn ↦ ?_⟩
  have ha : 0 < (n : ℝ) ^ α⁻¹ := rpow_pos_of_pos (Nat.cast_pos.2 hn) _
  refine ⟨n * stableS1Location α β s m - stableS1Location α β (n ^ α⁻¹ * s) 0 -
    (n : ℝ) ^ α⁻¹ * m, ?_⟩
  simp_rw [add_comm ((n : ℝ) ^ α⁻¹ * _)]
  rw [iidSumLaw_stableMeasure hα hβ, stableMeasure_map_affine (Or.inl ha.ne'), sign_of_pos ha,
    one_mul, sub_add_cancel]
  congr 2
  ext
  simp [abs_of_pos ha]

/-- The spectrally positive stable law `S₀(α, 1, s_α, m_α)` has stable index `α`. -/
theorem isStableLawWithIndex_stableMeasure_stableScale {α : ℝ} (hα : α ∈ Ioc 1 2) :
    IsStableLawWithIndex α (stableMeasure α 1 (stableScale α) (stableLocation α)) := by
  have hα0 : α ∈ Ioc (0 : ℝ) 2 := ⟨by linarith [hα.1], hα.2⟩
  exact isStableLawWithIndex_stableMeasure hα0 (by simp)
    (stableScale_pos hα) (stableLocation α)

end Probability

open Probability

variable {μ ν : Measure ℝ} {T : LevyTriplet} {α β : ℝ}

/-! ### The Lévy measure of a stable law -/

/-- **Power-law tails determine a stable Lévy measure.** If a Lévy measure has the tails
`c₁ x ^ (-α)` on `(x, ∞)` and `c₂ x ^ (-α)` on `(-∞, -x)`, with `c₁ + c₂ > 0`, then `0 < α < 2`
and it is the image of `stableLevyMeasure α β` under `x ↦ s x` for some `|β| ≤ 1` and
`s > 0`. -/
theorem LevyTriplet.exists_levyMeasure_eq_map_of_measureReal_eq (T : LevyTriplet)
    {c₁ c₂ : ℝ} (hc : 0 < c₁ + c₂)
    (hpos : ∀ x, 0 < x → T.levyMeasure.real (Ioi x) = c₁ * x ^ (-α))
    (hneg : ∀ x, 0 < x → T.levyMeasure.real (Iio (-x)) = c₂ * x ^ (-α)) :
    α ∈ Ioo 0 2 ∧ ∃ β, |β| ≤ 1 ∧ ∃ s : ℝ≥0, 0 < s ∧
      T.levyMeasure = (stableLevyMeasure α β).map ((s : ℝ) * ·) := by
  have habs (x : ℝ) (hx : 0 < x) :
      (c₁ + c₂) * x ^ (-α) ≤ T.levyMeasure.real {y | x < |y|} := by
    rw [T.measureReal_abs_gt_eq_add hx, hpos x hx, hneg x hx, add_mul]
  have hα : α ∈ Ioo 0 2 :=
    ⟨T.pos_of_le_measureReal_abs_gt hc ((eventually_gt_atTop 0).mono habs),
      T.lt_two_of_le_measureReal_abs_gt hc (eventually_mem_nhdsWithin.mono habs)⟩
  refine ⟨hα, ?_⟩
  have h₁ : 0 ≤ c₁ := by
    simpa [hpos 1 one_pos] using measureReal_nonneg (μ := T.levyMeasure) (s := Ioi 1)
  have h₂ : 0 ≤ c₂ := by
    simpa [hneg 1 one_pos] using measureReal_nonneg (μ := T.levyMeasure) (s := Iio (-1))
  obtain ⟨β, hβ, s, hs, rfl, rfl⟩ := exists_rpow_mul_one_add_eq_and_one_sub_eq hα.1.ne'
    (stableTailConstant_pos hα) h₁ h₂ hc
  refine ⟨β, hβ, s, hs, ?_⟩
  rw [map_const_mul_stableLevyMeasure _ _ (NNReal.coe_pos.2 hs)]
  refine T.levyMeasure_eq_of_measureReal_eq (by simp) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · simp [stableLevyMeasure_Ioi hα hβ hx, ENNReal.mul_eq_top]
  · simp [stableLevyMeasure_Iio hα hβ hx, ENNReal.mul_eq_top]
  · rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity), hpos x hx,
      measureReal_stableLevyMeasure_Ioi hα hβ hx]
    ring
  · rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity), hneg x hx,
      measureReal_stableLevyMeasure_Iio hα hβ hx]
    ring

/-- **Self-similar Lévy measures are stable.** Let `ν ≠ 0` be a Lévy measure such that, for every
`n ≥ 1`, `n ν` is the image of `ν` under `x ↦ a n x` with `a n > 0`. Then there are `0 < α < 2`,
`|β| ≤ 1` and `s > 0` such that `a n = n ^ (1 / α)` for every `n ≥ 1` and `ν` is the image of
`stableLevyMeasure α β` under `x ↦ s x`. -/
theorem LevyTriplet.exists_levyMeasure_eq_map_of_smul_eq_map (hν : T.levyMeasure ≠ 0)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < n → 0 < a n)
    (h : ∀ n : ℕ, 0 < n → (n : ℝ≥0) • T.levyMeasure = T.levyMeasure.map (a n * ·)) :
    ∃ α ∈ Ioo (0 : ℝ) 2, (∀ n : ℕ, 0 < n → a n = (n : ℝ) ^ α⁻¹) ∧
      ∃ β, |β| ≤ 1 ∧ ∃ s : ℝ≥0, 0 < s ∧
        T.levyMeasure = (stableLevyMeasure α β).map ((s : ℝ) * ·) := by
  have hmeas (x : ℝ) : MeasurableSet {y : ℝ | x < |y|} := by measurability
  have hpre (n : ℕ) (hn : 0 < n) {t : Set ℝ} (ht : MeasurableSet t) :
      T.levyMeasure.real ((a n * ·) ⁻¹' t) = n * T.levyMeasure.real t := by
    rw [← map_measureReal_apply (measurable_const_mul (a n)) ht, ← h n hn,
      measureReal_nnreal_smul_apply, NNReal.coe_natCast]
  have habs (n : ℕ) (hn : 0 < n) (x : ℝ) (_ : 0 < x) :
      T.levyMeasure.real {y | x / a n < |y|} = n * T.levyMeasure.real {y | x < |y|} := by
    rw [← hpre n hn (hmeas x)]
    congr 1 with y
    simp [abs_mul, abs_of_pos (ha n hn), div_lt_iff₀' (ha n hn)]
  have hIoi (n : ℕ) (hn : 0 < n) (x : ℝ) (_ : 0 < x) :
      T.levyMeasure.real (Ioi (x / a n)) = n * T.levyMeasure.real (Ioi x) := by
    rw [← hpre n hn measurableSet_Ioi, preimage_const_mul_Ioi₀ _ (ha n hn)]
  have hIio (n : ℕ) (hn : 0 < n) (x : ℝ) (_ : 0 < x) :
      T.levyMeasure.real (Iio (-(x / a n))) = n * T.levyMeasure.real (Iio (-x)) := by
    rw [← hpre n hn measurableSet_Iio, preimage_const_mul_Iio₀ _ (ha n hn), neg_div]
  have habs_anti : AntitoneOn (fun x ↦ T.levyMeasure.real {y | x < |y|}) (Ioi 0) :=
    fun x hx y _ hxy ↦ measureReal_mono (fun z hz ↦ hxy.trans_lt hz) (T.measure_abs_gt_lt_top hx).ne
  obtain ⟨x₀, hx₀, hpos⟩ := LevyTriplet.exists_measureReal_abs_gt_pos hν
  obtain ⟨α, -, haα⟩ := habs_anti.exists_eq_rpow_inv hx₀ hpos ha habs
  have habsα (x : ℝ) (hx : 0 < x) := habs_anti.apply_eq_mul_rpow_neg
    (fun n hn x hx ↦ haα n hn ▸ habs n hn x hx) hx
  have hIoiα (x : ℝ) (hx : 0 < x) := AntitoneOn.apply_eq_mul_rpow_neg
    (G := fun x ↦ T.levyMeasure.real (Ioi x))
    (fun x hx y _ hxy ↦ measureReal_mono (Ioi_subset_Ioi hxy) (T.measure_Ioi_lt_top hx).ne)
    (fun n hn x hx ↦ haα n hn ▸ hIoi n hn x hx) hx
  have hIioα (x : ℝ) (hx : 0 < x) := AntitoneOn.apply_eq_mul_rpow_neg
    (G := fun x ↦ T.levyMeasure.real (Iio (-x)))
    (fun x hx y _ hxy ↦ measureReal_mono (Iio_subset_Iio (neg_le_neg hxy))
      (T.measure_Iio_neg_lt_top hx).ne) (fun n hn x hx ↦ haα n hn ▸ hIio n hn x hx) hx
  have hC : 0 < T.levyMeasure.real {y | 1 < |y|} :=
    pos_of_mul_pos_left (habsα x₀ hx₀ ▸ hpos) (rpow_nonneg hx₀.le _)
  rw [T.measureReal_abs_gt_eq_add one_pos] at hC
  obtain ⟨hα, hβ⟩ := T.exists_levyMeasure_eq_map_of_measureReal_eq hC hIoiα hIioα
  exact ⟨α, hα, haα, hβ⟩

/-! ### The classification -/

/-- A law without jumps that is not a point mass is a law `stableMeasure 2 0 s m` with `s > 0`, that
is, a normal law. -/
theorem HasLevyTriplet.exists_eq_stableMeasure_two_of_levyMeasure_eq_zero (hT : HasLevyTriplet μ T)
    (hν : T.levyMeasure = 0) (hμ : ¬ IsDegenerate μ) :
    ∃ s : ℝ≥0, 0 < s ∧ ∃ m : ℝ, μ = stableMeasure 2 0 s m := by
  rw [LevyTriplet.eq_gaussian_of_levyMeasure_eq_zero hν, hasLevyTriplet_gaussian_iff] at hT
  have hv : T.gaussVar ≠ 0 := fun hv ↦ hμ (by simp [hT, hv])
  refine ⟨NNReal.sqrt (T.gaussVar / 2), by simpa [pos_iff_ne_zero] using hv, T.drift, ?_⟩
  rw [stableMeasure_two (by simp), NNReal.sq_sqrt, mul_div_cancel₀ _ two_ne_zero, ← hT]

/-- A law without Gaussian part whose Lévy measure is the image of `stableLevyMeasure α β` under
`x ↦ s x` is a law `stableMeasure α β s m`. Here `s > 0`, since a Lévy measure has no mass at
`0`. -/
theorem HasLevyTriplet.exists_eq_stableMeasure_of_levyMeasure_eq_map (hT : HasLevyTriplet μ T)
    (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) {s : ℝ≥0} (hσ : T.gaussVar = 0)
    (hν : T.levyMeasure = (stableLevyMeasure α β).map ((s : ℝ) * ·)) :
    ∃ m : ℝ, μ = stableMeasure α β s m := by
  have hs : s ≠ 0 := by
    rintro rfl
    have h0 := T.measure_zero
    rw [hν, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at h0
    exact (stableLevyMeasure_abs_gt_pos (ε := 1) hα hβ).ne' (measure_mono_null (by simp) h0)
  refine ⟨T.drift - ((stableLevyTriplet α β).mapAffine (NNReal.coe_ne_zero.2 hs) 0).drift,
    hT.measure_eq ?_⟩
  convert hasLevyTriplet_stableMeasure hα hβ hs _ using 1
  refine LevyTriplet.ext ?_ (NNReal.coe_injective ?_) ?_
  · simp only [LevyTriplet.mapAffine_drift]
    ring
  · simp [hσ]
  · simp [hν]

/-- **Classification of the stable laws.** Every stable law on `ℝ` is a law `stableMeasure α β s m`
with `0 < α ≤ 2`, `|β| ≤ 1` and `s > 0`. Here `α` is the index of the law, by
`TauCeti.Probability.isStableLawWithIndex_stableMeasure`. For `α = 2` the law does not depend on
`β`, which is then arbitrary. -/
theorem IsStableLaw.exists_eq_stableMeasure (h : IsStableLaw μ) :
    ∃ α ∈ Ioc (0 : ℝ) 2, ∃ β : ℝ, |β| ≤ 1 ∧ ∃ s : ℝ≥0, 0 < s ∧ ∃ m : ℝ,
      μ = stableMeasure α β s m := by
  obtain ⟨T, hT⟩ := h.isInfinitelyDivisible.exists_hasLevyTriplet
  by_cases hν : T.levyMeasure = 0
  · obtain ⟨s, hs, m, hμ⟩ :=
      hT.exists_eq_stableMeasure_two_of_levyMeasure_eq_zero hν h.not_isDegenerate
    exact ⟨2, by simp, 0, by simp, s, hs, m, hμ⟩
  choose! a ha b hab using fun n (hn : 0 < n) ↦ h.exists_iidSumLaw_eq_map hn
  have hscale (n : ℕ) (hn : 0 < n) :=
    hT.natCast_smul_eq_mapAffine (ha n hn).ne' (hab n hn)
  obtain ⟨α, hα, haα, β, hβ, s, hs, hνs⟩ :=
    LevyTriplet.exists_levyMeasure_eq_map_of_smul_eq_map hν ha fun n hn ↦ by
      simpa using congrArg LevyTriplet.levyMeasure (hscale n hn)
  -- The Gaussian part vanishes, as `2 σ² = 2 ^ (2 / α) σ²` with `α ≠ 2`.
  have hσ : T.gaussVar = 0 := by
    have h2 := congrArg (fun S : LevyTriplet ↦ (S.gaussVar : ℝ)) (hscale 2 two_pos)
    simp only [LevyTriplet.smul_gaussVar, LevyTriplet.coe_mapAffine_gaussVar, NNReal.coe_mul,
      haα 2 two_pos, Nat.cast_ofNat, NNReal.coe_ofNat, ← rpow_mul_natCast zero_le_two] at h2
    by_contra hσ
    have h3 := mul_right_cancel₀ (NNReal.coe_ne_zero.2 hσ) h2
    have h4 : 1 = α⁻¹ * 2 := (rpow_right_inj two_pos (by norm_num)).1 ((rpow_one 2).trans h3)
    have := hα.1.ne'
    field_simp at h4
    exact hα.2.ne h4
  exact ⟨α, Ioo_subset_Ioc_self hα, β, hβ, s, hs,
    hT.exists_eq_stableMeasure_of_levyMeasure_eq_map hα hβ hσ hνs⟩

/-- A law on `ℝ` is stable exactly when it is a law `stableMeasure α β s m` with `0 < α ≤ 2`,
`|β| ≤ 1` and `s > 0`. -/
theorem isStableLaw_iff_exists_eq_stableMeasure :
    IsStableLaw μ ↔ ∃ α ∈ Ioc (0 : ℝ) 2, ∃ β : ℝ, |β| ≤ 1 ∧ ∃ s : ℝ≥0, 0 < s ∧ ∃ m : ℝ,
      μ = stableMeasure α β s m := by
  refine ⟨IsStableLaw.exists_eq_stableMeasure, ?_⟩
  rintro ⟨α, hα, β, hβ, s, hs, m, rfl⟩
  exact (isStableLawWithIndex_stableMeasure hα hβ hs m).isStableLaw

/-- **Stable laws through their triplets.** A law with triplet `(b, σ², ν)` that is not a point mass
is stable exactly when `ν = 0`, or `σ² = 0` and `ν` has a power-law density
`c₁ x ^ (-α - 1)` on `(0, ∞)`, `c₂ |x| ^ (-α - 1)` on `(-∞, 0)` with `0 < α < 2`. -/
theorem isStableLaw_iff_levyTriplet (hT : HasLevyTriplet μ T) (hμ : ¬ IsDegenerate μ) :
    IsStableLaw μ ↔ T.levyMeasure = 0 ∨ (T.gaussVar = 0 ∧ ∃ α ∈ Ioo (0 : ℝ) 2, ∃ c₁ c₂ : ℝ≥0,
      T.levyMeasure = volume.withDensity (powerLevyDensity α c₁ c₂)) := by
  -- A law without jumps is normal, hence stable.
  have hzero (hν : T.levyMeasure = 0) : IsStableLaw μ := by
    obtain ⟨s, hs, m, rfl⟩ := hT.exists_eq_stableMeasure_two_of_levyMeasure_eq_zero hν hμ
    exact (isStableLawWithIndex_stableMeasure (by simp) (by simp) hs m).isStableLaw
  constructor
  · intro h
    obtain ⟨α, hα, β, hβ, s, hs, m, rfl⟩ := h.exists_eq_stableMeasure
    rcases hα.2.eq_or_lt with rfl | hα2
    · rw [stableMeasure_two hβ] at hT
      exact Or.inl (by simp [hT.unique (hasLevyTriplet_gaussianReal _ _)])
    · have hα' : α ∈ Ioo 0 2 := ⟨hα.1, hα2⟩
      obtain rfl := hT.unique (hasLevyTriplet_stableMeasure hα' hβ hs.ne' m)
      exact Or.inr ⟨NNReal.coe_injective (by simp), α, hα', _, _, Eq.trans (by simp)
        (map_const_mul_stableLevyMeasure_eq_withDensity hα' hβ (NNReal.coe_pos.2 hs))⟩
  · rintro (hν | ⟨hσ, α, hα, c₁, c₂, hν⟩)
    · exact hzero hν
    · rcases eq_zero_or_pos (c₁ + c₂) with hc | hc
      · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 hc
        exact hzero (by simp [hν])
      · obtain ⟨β, hβ, s, hs, hmap⟩ := exists_withDensity_powerLevyDensity_eq_map hα hc
        obtain ⟨m, rfl⟩ := hT.exists_eq_stableMeasure_of_levyMeasure_eq_map hα hβ hσ
          (hν.trans hmap)
        exact (isStableLawWithIndex_stableMeasure (Ioo_subset_Ioc_self hα) hβ hs m).isStableLaw

/-- **The index.** Every stable law on `ℝ` is stable with an index `0 < α ≤ 2`. -/
theorem IsStableLaw.exists_index (h : IsStableLaw μ) :
    ∃ α ∈ Ioc (0 : ℝ) 2, IsStableLawWithIndex α μ := by
  obtain ⟨α, hα, β, hβ, s, hs, m, rfl⟩ := h.exists_eq_stableMeasure
  exact ⟨α, hα, isStableLawWithIndex_stableMeasure hα hβ hs m⟩

/-- The characteristic function of a stable law is integrable. -/
theorem IsStableLaw.integrable_charFun (h : IsStableLaw μ) : Integrable (charFun μ) := by
  obtain ⟨α, -, β, -, s, hs, m, rfl⟩ := h.exists_eq_stableMeasure
  exact integrable_charFun_stableMeasure α β hs m

/-- The Lévy measure of a stable law has no atoms. -/
theorem IsStableLaw.levyMeasure_singleton (h : IsStableLaw μ) (hT : HasLevyTriplet μ T) (x : ℝ) :
    T.levyMeasure {x} = 0 := by
  obtain ⟨α, -, β, -, s, -, m, rfl⟩ := h.exists_eq_stableMeasure
  exact hT.levyMeasure_singleton_of_stableMeasure x

/-- The Lévy measure of a stable law does not charge the spheres `{|x| = r}`. For `r = 1` this is
the hypothesis under which `TauCeti.tendsto_iff_levyTriplet` applies with a stable limit. -/
theorem IsStableLaw.levyMeasure_setOf_abs_eq (h : IsStableLaw μ) (hT : HasLevyTriplet μ T)
    (r : ℝ) : T.levyMeasure {x | |x| = r} = 0 :=
  measure_mono_null (fun _ hx ↦ eq_or_eq_neg_of_abs_eq hx) <| measure_union_null_iff.2
    ⟨h.levyMeasure_singleton hT r, h.levyMeasure_singleton hT (-r)⟩

/-- A law on `ℝ` is stable with index `α` exactly when `0 < α ≤ 2` and it is a law
`stableMeasure α β s m` with `|β| ≤ 1` and `s > 0`. -/
theorem isStableLawWithIndex_iff_exists_eq_stableMeasure :
    IsStableLawWithIndex α μ ↔ α ∈ Ioc (0 : ℝ) 2 ∧ ∃ β : ℝ, |β| ≤ 1 ∧ ∃ s : ℝ≥0, 0 < s ∧ ∃ m : ℝ,
      μ = stableMeasure α β s m := by
  constructor
  · intro h
    obtain ⟨γ, hγ, β, hβ, s, hs, m, rfl⟩ := h.isStableLaw.exists_eq_stableMeasure
    obtain rfl := h.index_unique (isStableLawWithIndex_stableMeasure hγ hβ hs m)
    exact ⟨hγ, β, hβ, s, hs, m, rfl⟩
  · rintro ⟨hα, β, hβ, s, hs, m, rfl⟩
    exact isStableLawWithIndex_stableMeasure hα hβ hs m

/-- **Index two is Gaussian.** A stable law of index `2` is a normal law with positive variance. -/
theorem IsStableLawWithIndex.exists_eq_gaussianReal (h : IsStableLawWithIndex 2 μ) :
    ∃ (m : ℝ) (v : ℝ≥0), 0 < v ∧ μ = gaussianReal m v := by
  obtain ⟨-, β, hβ, s, hs, m, rfl⟩ := isStableLawWithIndex_iff_exists_eq_stableMeasure.1 h
  exact ⟨m, 2 * s ^ 2, by positivity, stableMeasure_two hβ s m⟩

/-- The index of a stable law is at most `2`. -/
theorem IsStableLawWithIndex.index_le_two (h : IsStableLawWithIndex α μ) : α ≤ 2 :=
  (isStableLawWithIndex_iff_exists_eq_stableMeasure.1 h).1.2

/-- A stable law with index `α` has a mean exactly when `α > 1`. -/
theorem IsStableLawWithIndex.integrable_id_iff (h : IsStableLawWithIndex α μ) :
    Integrable id μ ↔ 1 < α := by
  obtain ⟨hα, β, hβ, s, hs, m, rfl⟩ := isStableLawWithIndex_iff_exists_eq_stableMeasure.1 h
  simp [integrable_id_stableMeasure_iff hα hβ, hs.ne']

/-! ### Limits of normalized sums -/

/-- **The limit law of normalized sums.** Let `X 0, X 1, …` be independent identically distributed
real random variables, and let `a n > 0` for large `n`. If `(X 0 + ⋯ + X (n - 1) - b n) / a n`
converges in distribution to a law `ν` that is not a point mass, then `ν` is stable with an index
`0 < α ≤ 2`, and `ν = stableMeasure α β s m` for some `|β| ≤ 1`, `s > 0` and `m`. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_eq_stableMeasure_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    ∃ α ∈ Ioc (0 : ℝ) 2, IsStableLawWithIndex α ν ∧ ∃ β : ℝ, |β| ≤ 1 ∧ ∃ s : ℝ≥0, 0 < s ∧ ∃ m : ℝ,
      ν = stableMeasure α β s m := by
  have := (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).2
    ‹IsProbabilityMeasure P›
  have hatt := hindep.isInDomainOfAttraction_of_tendstoInDistribution
    (fun i ↦ ⟨(hident i).aemeasurable_fst, (hident i).map_eq⟩) ha hconv
  obtain ⟨α, hα, β, hβ, s, hs, m, rfl⟩ := (hatt.isStableLaw hν).exists_eq_stableMeasure
  exact ⟨α, hα, isStableLawWithIndex_stableMeasure hα hβ hs m, β, hβ, s, hs, m, rfl⟩

end TauCeti
