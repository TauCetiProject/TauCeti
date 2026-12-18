/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SumIntegralComparisons.Antitone

/-!
# Lorentz domination and mixed domination of operators on `C(K)`

For `1 ≤ q < ∞` and a measure `μ`, the *tail integral* of a function `u ≥ 0`,
`D_q(u) = ∫₀^∞ μ {u > t} ^ (1 / q) dt`, is the normalized Lorentz gauge `‖u‖_{q, 1} / q`. By
Hölder's inequality on the interval `(0, ‖u‖_∞]`, outside which the distribution function
vanishes, it is dominated by the *mixed norm* `‖u‖₁ ^ (1 / q) ‖u‖_∞ ^ (1 - 1 / q)`
(`TauCeti.setLIntegral_measure_rpow_le_lintegral_rpow_mul_essSup_rpow`). The two are not
comparable in the other direction, but for operators on continuous functions they give the same
estimates. For a bounded operator `T : C(K, E) → X` on a compact space and a constant `C`, the
estimates

* `‖T f‖ ≤ C D_q(‖f‖)` for every continuous `f`, and
* `‖T f‖ ≤ C ‖f‖₁ ^ (1 / q) ‖f‖_∞ ^ (1 - 1 / q)` for every continuous `f`,

with `L¹` taken against `μ` and `‖f‖_∞` the supremum norm, are equivalent
(`ContinuousLinearMap.forall_eNorm_apply_le_mul_setLIntegral_iff`). For the converse, cut `f` at
the heights `j h` by radial retractions. The layer of `f` between `j h` and `(j + 1) h` is
continuous, has supremum norm at most `h` and `L¹` norm at most `h μ {‖f‖ > j h}`. The mixed
estimate on the layers adds up to a right Riemann sum of the decreasing function
`t ↦ μ {‖f‖ > t} ^ (1 / q)`, while the boundedness of `T` controls the lowest layer.

This is the step of Pisier's factorization theorem in which a `q`-summing operator on `C(K)`,
dominated in the mixed sense by a probability measure, is shown to factor through the Lorentz
space `L^{q, 1}(μ)`.

## Main declarations

* `TauCeti.setLIntegral_measure_rpow_le_lintegral_rpow_mul_essSup_rpow`: the tail integral is at
  most the mixed norm.
* `ContinuousLinearMap.eNorm_apply_le_mul_setLIntegral_of_forall_le`: mixed domination of an
  operator on `C(K, E)` implies domination by the tail integral.
* `ContinuousLinearMap.forall_eNorm_apply_le_mul_setLIntegral_iff`: the two dominations are
  equivalent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume II:
  Probabilistic Methods and Operator Theory*, Springer, 2017, Lemma 7.2.4.
* G. Pisier, *Factorization of operators through `L_{p∞}` or `L_{p1}` and non-commutative
  generalizations*, Math. Ann. 276 (1986), 105–136.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- Beyond the essential supremum of `u`, the distribution function `t ↦ μ {u > t}` vanishes, so
for `r > 0` the integral of its `r`-th power over `(0, ∞)` reduces to `(0, ess sup u]`. -/
private theorem setLIntegral_Ioi_measure_rpow_eq_Ioc {u : α → ℝ≥0∞} (hM : essSup u μ ≠ ∞)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < u x} ^ r =
      ∫⁻ t in Ioc 0 (essSup u μ).toReal, μ {x | ENNReal.ofReal t < u x} ^ r := by
  rw [← Ioc_union_Ioi_eq_Ioi (b := (essSup u μ).toReal) ENNReal.toReal_nonneg,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun t ht ↦ ?_, lintegral_zero,
    add_zero]
  have hMt : essSup u μ < ENNReal.ofReal t := by
    rwa [← ENNReal.ofReal_toReal hM,
      ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt ht)]
  have hnull : μ {x | ENNReal.ofReal t < u x} = 0 :=
    measure_mono_null (fun _ hx ↦ hMt.trans hx) (meas_essSup_lt (f := u))
  rw [hnull, ENNReal.zero_rpow_of_pos hr]

/-- **The tail integral is at most the mixed norm.** For `1 ≤ q` and an a.e. measurable
`u : α → ℝ≥0∞`, `∫₀^∞ μ {u > t} ^ (1 / q) dt ≤ (∫ u dμ) ^ (1 / q) (ess sup u) ^ (1 - 1 / q)`.
The left side is the normalized Lorentz gauge `‖u‖_{q, 1} / q`. -/
theorem setLIntegral_measure_rpow_le_lintegral_rpow_mul_essSup_rpow {u : α → ℝ≥0∞}
    (hu : AEMeasurable u μ) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < u x} ^ (1 / q) ≤
      (∫⁻ x, u x ∂μ) ^ (1 / q) * essSup u μ ^ (1 - 1 / q) := by
  set φ : ℝ → ℝ≥0∞ := fun t ↦ μ {x | ENNReal.ofReal t < u x}
  set M := essSup u μ
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  -- Layer cake: the distribution function integrates to the integral of `u`.
  have hlayer : ∫⁻ t in Ioi (0 : ℝ), φ t = ∫⁻ x, u x ∂μ := by
    simpa using (lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hu one_pos).symm
  rcases eq_or_ne M ∞ with hM | hM
  · -- An infinite essential supremum makes the right side infinite unless `q = 1`.
    rcases hq.eq_or_lt with rfl | hq1
    · simp [φ, hlayer]
    have hu0 : ∫⁻ x, u x ∂μ ≠ 0 := fun h0 ↦ by
      rw [lintegral_eq_zero_iff' hu] at h0
      simpa [M, hM] using essSup_le_of_ae_le (0 : ℝ≥0∞) h0.le
    rw [hM, ENNReal.top_rpow_of_pos (by rwa [sub_pos, div_lt_one hq0]),
      ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hu0) (by positivity)).ne']
    exact le_top
  -- Hölder's inequality on `(0, M]` between the exponents `1` and `q`.
  have hmeas : AEStronglyMeasurable (fun t ↦ φ t ^ (1 / q)) (volume.restrict (Ioc 0 M.toReal)) :=
    ((Antitone.measurable fun _ _ hst ↦ measure_mono fun _ hx ↦
      (ENNReal.ofReal_le_ofReal hst).trans_lt hx).pow_const _).aestronglyMeasurable
  have hHolder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal q by simpa using hq) hmeas
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by simpa using hq0) ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hq0.le,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hM,
    ENNReal.toReal_one, div_one] at hHolder
  simp only [eNorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
    ENNReal.rpow_one] at hHolder
  rw [setLIntegral_Ioi_measure_rpow_eq_Ioc hM (by positivity)]
  refine hHolder.trans ?_
  gcongr
  rw [← hlayer]
  exact lintegral_mono_set Ioc_subset_Ioi_self

end TauCeti

namespace ContinuousLinearMap

variable {K E 𝕜 X : Type*} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pointwise radial retraction of `f : C(K, E)` onto the closed ball of radius `r`. -/
private noncomputable def clip (r : ℝ≥0) (f : C(K, E)) : C(K, E) :=
  ⟨fun x ↦ TauCeti.radialRetraction (r : ℝ) (f x),
    continuous_const.radialRetraction (fun _ ↦ .inr (NNReal.coe_nonneg r)) f.continuous⟩

private theorem clip_apply (r : ℝ≥0) (f : C(K, E)) (x : K) :
    clip r f x = TauCeti.radialRetraction (r : ℝ) (f x) := rfl

/-- The layer of `f` between the heights `s ≤ r` has norm at most `r - s` at each point, and
vanishes where `‖f‖ ≤ s`. -/
private theorem eNorm_clip_sub_clip_le (f : C(K, E)) {s r : ℝ≥0} (hsr : s ≤ r) (x : K) :
    ‖(clip r f - clip s f) x‖ₑ ≤
      {x | (s : ℝ≥0∞) < ‖f x‖ₑ}.indicator (fun _ ↦ ((r - s : ℝ≥0) : ℝ≥0∞)) x := by
  have hsr' : (s : ℝ) ≤ r := NNReal.coe_le_coe.2 hsr
  have hnorm : ‖(clip r f - clip s f) x‖ = min ‖f x‖ r - min ‖f x‖ s := by
    rw [sub_apply, clip_apply, clip_apply,
      TauCeti.norm_radialRetraction_sub_radialRetraction (NNReal.coe_nonneg s) hsr']
  by_cases hx : (s : ℝ≥0∞) < ‖f x‖ₑ
  · rw [indicator_of_mem hx, ← ofReal_norm, hnorm, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_sub hsr]
    refine ENNReal.ofReal_le_ofReal ?_
    have := min_le_right ‖f x‖ r
    have := le_min (norm_nonneg (f x)) (NNReal.coe_nonneg s)
    rcases le_total ‖f x‖ s with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hsr')]
      linarith
    · rw [min_eq_right h]
      linarith
  · rw [indicator_of_notMem hx, nonpos_iff_eq_zero, eNorm_eq_zero, ← norm_eq_zero, hnorm]
    have h : ‖f x‖ ≤ s := by
      rw [← ofReal_norm, not_lt, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg s)] at hx
      exact hx
    rw [min_eq_left h, min_eq_left (h.trans hsr'), sub_self]

variable [CompactSpace K]

/-- The pointwise retraction at radius `r` has supremum norm at most `r`. -/
private theorem eNorm_clip_le (r : ℝ≥0) (f : C(K, E)) : ‖clip r f‖ₑ ≤ r := by
  rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
  refine (ContinuousMap.norm_le _ (NNReal.coe_nonneg r)).2 fun x ↦ ?_
  rw [clip_apply, TauCeti.norm_radialRetraction (NNReal.coe_nonneg r)]
  exact min_le_right _ _

variable [MeasurableSpace K] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The layer of `f` between the heights `s ≤ r` has supremum norm at most `r - s` and `L¹` norm
at most `(r - s) μ {‖f‖ > s}`; hence a mixed estimate on it is at most
`C (r - s) μ {‖f‖ > s} ^ (1 / q)`. -/
private theorem eNorm_apply_clip_sub_clip_le (T : C(K, E) →L[𝕜] X) {μ : Measure K} {q : ℝ}
    (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hT : ∀ g : C(K, E), ‖T g‖ₑ ≤ C * (∫⁻ x, ‖g x‖ₑ ∂μ) ^ (1 / q) * ‖g‖ₑ ^ (1 - 1 / q))
    (f : C(K, E)) {s r : ℝ≥0} (hsr : s ≤ r) :
    ‖T (clip r f - clip s f)‖ₑ ≤
      C * (((r - s : ℝ≥0) : ℝ≥0∞) * μ {x | (s : ℝ≥0∞) < ‖f x‖ₑ} ^ (1 / q)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hexp : 0 ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one hq0]
    exact hq
  have hL1 : ∫⁻ x, ‖(clip r f - clip s f) x‖ₑ ∂μ ≤
      ((r - s : ℝ≥0) : ℝ≥0∞) * μ {x | (s : ℝ≥0∞) < ‖f x‖ₑ} :=
    (lintegral_mono (eNorm_clip_sub_clip_le f hsr)).trans (lintegral_indicator_const_le _ _)
  have hsup : ‖clip r f - clip s f‖ₑ ≤ ((r - s : ℝ≥0) : ℝ≥0∞) := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
    refine (ContinuousMap.norm_le _ (NNReal.coe_nonneg (r - s))).2 fun x ↦ ?_
    have h := (eNorm_clip_sub_clip_le f hsr x).trans (indicator_le_self' (fun _ _ ↦ bot_le) x)
    rwa [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at h
  refine (hT _).trans ?_
  rw [mul_assoc]
  gcongr C * ?_
  calc (∫⁻ x, ‖(clip r f - clip s f) x‖ₑ ∂μ) ^ (1 / q) * ‖clip r f - clip s f‖ₑ ^ (1 - 1 / q)
      ≤ (((r - s : ℝ≥0) : ℝ≥0∞) * μ {x | (s : ℝ≥0∞) < ‖f x‖ₑ}) ^ (1 / q) *
          ((r - s : ℝ≥0) : ℝ≥0∞) ^ (1 - 1 / q) := by
        gcongr
    _ = ((r - s : ℝ≥0) : ℝ≥0∞) * μ {x | (s : ℝ≥0∞) < ‖f x‖ₑ} ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_right_comm,
          ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hexp, add_sub_cancel,
          ENNReal.rpow_one]

/-- For every step `h > 0`, a mixed estimate on `T` gives
`‖T f‖ ≤ ‖T‖ h + C ∫₀^∞ μ {‖f‖ > t} ^ (1 / q) dt`. -/
private theorem eNorm_apply_le_add_of_forall_le (T : C(K, E) →L[𝕜] X) {μ : Measure K} {q : ℝ}
    (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hT : ∀ g : C(K, E), ‖T g‖ₑ ≤ C * (∫⁻ x, ‖g x‖ₑ ∂μ) ^ (1 / q) * ‖g‖ₑ ^ (1 - 1 / q))
    (f : C(K, E)) {h : ℝ≥0} (hh : 0 < h) :
    ‖T f‖ₑ ≤ ‖T‖ₑ * h +
      C * ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / q) := by
  -- The retractions of `f` at the heights `(j + 1) h`; the last one is `f` itself.
  set F : ℕ → C(K, E) := fun j ↦ clip ((j + 1) * h) f
  set n := ⌈‖f‖ / h⌉₊
  have hFn : F n = f := by
    ext x
    refine TauCeti.radialRetraction_of_norm_le ((f.norm_coe_le_norm x).trans ?_)
    have := Nat.le_ceil (‖f‖ / (h : ℝ))
    rw [div_le_iff₀ (NNReal.coe_pos.2 hh)] at this
    push_cast
    nlinarith [(NNReal.coe_nonneg h)]
  have hlayer (j : ℕ) : ‖T (F (j + 1) - F j)‖ₑ ≤
      C * (ENNReal.ofReal h * μ {x | ENNReal.ofReal ((j + 1) * h) < ‖f x‖ₑ} ^ (1 / q)) := by
    have hle : ((j + 1 : ℝ≥0) * h) ≤ (((j + 1 : ℕ) : ℝ≥0) + 1) * h := by
      gcongr
      linarith
    refine (eNorm_apply_clip_sub_clip_le T hq hT f hle).trans_eq ?_
    have hsub : (((j + 1 : ℕ) : ℝ≥0) + 1) * h - (j + 1) * h = h := by
      push_cast
      rw [← tsub_mul, add_tsub_cancel_left, one_mul]
    rw [hsub, ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := (j + 1) * h),
      NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  calc ‖T f‖ₑ = ‖T (F 0) + ∑ j ∈ Finset.range n, T (F (j + 1) - F j)‖ₑ := by
        rw [← map_sum, Finset.sum_range_sub, ← map_add, add_sub_cancel, hFn]
    _ ≤ ‖T (F 0)‖ₑ + ∑ j ∈ Finset.range n, ‖T (F (j + 1) - F j)‖ₑ :=
        (eNorm_add_le _ _).trans (by gcongr; exact eNorm_sum_le _ _)
    _ ≤ ‖T‖ₑ * h + C * ∑' j : ℕ,
          ENNReal.ofReal h * μ {x | ENNReal.ofReal ((j + 1) * h) < ‖f x‖ₑ} ^ (1 / q) := by
        gcongr
        · exact T.le_opENorm_of_le (by simpa [F] using eNorm_clip_le h f)
        · refine (Finset.sum_le_sum fun j _ ↦ hlayer j).trans ?_
          rw [← Finset.mul_sum]
          gcongr
          exact sum_le_tsum _
    _ ≤ _ := by
        gcongr
        refine AntitoneOn.tsum_ofReal_mul_le_setLIntegral_Ioi
          (φ := fun t ↦ μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / q)) (fun s _ t _ hst ↦ ?_)
          (NNReal.coe_nonneg h)
        exact ENNReal.rpow_le_rpow (measure_mono fun x hx ↦
          (ENNReal.ofReal_le_ofReal hst).trans_lt hx) (by positivity)

/-- **Mixed domination implies Lorentz domination.** Let `T : C(K, E) → X` be a bounded operator
on a compact space, `μ` a measure on `K`, `1 ≤ q` and `C ∈ [0, ∞]`. If
`‖T g‖ ≤ C ‖g‖₁ ^ (1 / q) ‖g‖_∞ ^ (1 - 1 / q)` for every continuous `g`, with `L¹` taken against
`μ` and `‖g‖_∞` the supremum norm, then `‖T f‖ ≤ C ∫₀^∞ μ {‖f‖ > t} ^ (1 / q) dt` for every
continuous `f`. The right side is `C ‖f‖_{q, 1} / q`. -/
theorem eNorm_apply_le_mul_setLIntegral_of_forall_le (T : C(K, E) →L[𝕜] X) (μ : Measure K)
    {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hT : ∀ g : C(K, E), ‖T g‖ₑ ≤ C * (∫⁻ x, ‖g x‖ₑ ∂μ) ^ (1 / q) * ‖g‖ₑ ^ (1 - 1 / q))
    (f : C(K, E)) :
    ‖T f‖ₑ ≤ C * ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / q) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- Choose the step so small that the lowest layer costs at most `ε`.
  have hpos : 0 < ‖T‖₊ + 1 := by positivity
  refine (eNorm_apply_le_add_of_forall_le T hq hT f (div_pos hε hpos)).trans ?_
  rw [add_comm]
  gcongr
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_div_assoc']
  refine div_le_of_le_mul₀ hpos.le zero_le ?_
  rw [mul_comm]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

/-- **Lorentz domination and mixed domination are equivalent** for a bounded operator
`T : C(K, E) → X` on a compact space. For a measure `μ` on `K`, `1 ≤ q` and `C ∈ [0, ∞]`, the
estimate `‖T f‖ ≤ C ∫₀^∞ μ {‖f‖ > t} ^ (1 / q) dt` holds for all continuous `f` if and only if
`‖T f‖ ≤ C ‖f‖₁ ^ (1 / q) ‖f‖_∞ ^ (1 - 1 / q)` does, with `L¹` taken against `μ` and `‖f‖_∞` the
supremum norm. The tail integral on the left is `‖f‖_{q, 1} / q`. -/
theorem forall_eNorm_apply_le_mul_setLIntegral_iff [OpensMeasurableSpace K]
    (T : C(K, E) →L[𝕜] X) (μ : Measure K) {q : ℝ} (hq : 1 ≤ q) (C : ℝ≥0∞) :
    (∀ f : C(K, E), ‖T f‖ₑ ≤
        C * ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / q)) ↔
      ∀ f : C(K, E), ‖T f‖ₑ ≤ C * (∫⁻ x, ‖f x‖ₑ ∂μ) ^ (1 / q) * ‖f‖ₑ ^ (1 - 1 / q) := by
  refine ⟨fun hT f ↦ (hT f).trans ?_, eNorm_apply_le_mul_setLIntegral_of_forall_le T μ hq⟩
  have hexp : 0 ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one (zero_lt_one.trans_le hq)]
    exact hq
  have hmeas : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ :=
    f.continuous.eNorm.measurable.aemeasurable
  rw [mul_assoc]
  gcongr
  refine (TauCeti.setLIntegral_measure_rpow_le_lintegral_rpow_mul_essSup_rpow hmeas hq).trans ?_
  gcongr
  exact essSup_le_of_ae_le _ (.of_forall fun x ↦ eNorm_le_iff_norm_le.2 (f.norm_coe_le_norm x))

end ContinuousLinearMap
