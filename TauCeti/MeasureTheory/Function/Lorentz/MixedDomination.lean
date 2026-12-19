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
import TauCeti.Analysis.Normed.Module.Ball.Retraction.ContinuousMap
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SumIntegralComparisons
import TauCeti.Topology.Instances.ENNReal

/-!
# Lorentz domination and mixed domination of operators on `C(K)`

For `1 ≤ q < ∞` and a measure `μ`, the *tail integral* of an a.e. measurable function `u ≥ 0`,
`D_q(u) = ∫₀^∞ μ {u > t} ^ (1 / q) dt`, is the normalized Lorentz gauge `‖u‖_{q, 1} / q`. By
Hölder's inequality on the interval `(0, ‖u‖_∞]`, outside which the distribution function
vanishes, it is dominated by the *mixed norm* `‖u‖₁ ^ (1 / q) ‖u‖_∞ ^ (1 - 1 / q)`
(`TauCeti.setLIntegral_measure_rpow_le_lintegral_rpow_mul_essSup_rpow`). The two are not
comparable in the other direction in general when `q > 1`; at `q = 1` they coincide. For operators
on continuous functions they give the same estimates. For a bounded operator `T : C(K, E) → X`
on a compact space and a constant `C`, the estimates

* `‖T f‖ ≤ C D_q(‖f‖)` for every continuous `f`, and
* `‖T f‖ ≤ C ‖f‖₁ ^ (1 / q) ‖f‖_∞ ^ (1 - 1 / q)` for every continuous `f`,

with `L¹` taken against `μ` and `‖f‖_∞` the supremum norm, are equivalent when the measurable
structure on `K` makes open sets measurable
(`ContinuousLinearMap.forall_eNorm_apply_le_mul_setLIntegral_iff`). For the converse, cut `f` at
the heights `j h` by radial retractions. The layer of `f` between `j h` and `(j + 1) h` is
continuous, has supremum norm at most `h` and `L¹` norm at most `h μ {‖f‖ > j h}`. The mixed
estimate on the layers adds up to a right Riemann sum of the decreasing function
`t ↦ μ {‖f‖ > t} ^ (1 / q)`, while the boundedness of `T` controls the lowest layer.

In Pisier's factorization theorem for `(q, 1)`-summing operators on `C(K)`, this equivalence
turns mixed domination by a probability measure into the Lorentz bound needed to extend the
operator to `L^{q, 1}(μ)`.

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
theorem setLIntegral_Ioi_measure_rpow_eq_Ioc {u : α → ℝ≥0∞} (hM : essSup u μ ≠ ∞)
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
  have hHolder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal q)
    (by simpa using hq) hmeas
  simp only [eLpNorm_one_eq_lintegral_eNorm hmeas, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by simpa using hq0) ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hq0.le,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hM,
    ENNReal.toReal_one, div_one, eNorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
    ENNReal.rpow_one] at hHolder
  rw [setLIntegral_Ioi_measure_rpow_eq_Ioc hM (by positivity)]
  refine hHolder.trans ?_
  gcongr
  rw [← hlayer]
  exact lintegral_mono_set Ioc_subset_Ioi_self

end TauCeti

namespace ContinuousLinearMap

open ContinuousMap (radialRetraction eNorm_radialRetraction_le
  eNorm_radialRetraction_sub_radialRetraction_apply_le)

variable {K E 𝕜 X : Type*} [TopologicalSpace K] [CompactSpace K] [SeminormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace K] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The layer of `f` between the heights `s ≤ r` has supremum norm at most `r - s` and `L¹` norm
at most `(r - s) μ {‖f‖ > s}`; hence a mixed estimate on it is at most
`C (r - s) μ {‖f‖ > s} ^ (1 / q)`. -/
private theorem eNorm_apply_radialRetraction_sub_le (T : C(K, E) →L[𝕜] X) {μ : Measure K}
    {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hT : ∀ g : C(K, E), ‖T g‖ₑ ≤ C * (∫⁻ x, ‖g x‖ₑ ∂μ) ^ (1 / q) * ‖g‖ₑ ^ (1 - 1 / q))
    (f : C(K, E)) {s r : ℝ≥0} (hsr : s ≤ r) :
    ‖T (radialRetraction r f - radialRetraction s f)‖ₑ ≤
      C * (((r - s : ℝ≥0) : ℝ≥0∞) * μ {x | (s : ℝ≥0∞) < ‖f x‖ₑ} ^ (1 / q)) := by
  have hexp : 0 ≤ 1 - 1 / q := sub_nonneg.2 (div_le_one_of_le₀ hq (by positivity))
  have hL1 : ∫⁻ x, ‖(radialRetraction r f - radialRetraction s f) x‖ₑ ∂μ ≤
      ((r - s : ℝ≥0) : ℝ≥0∞) * μ {x | (s : ℝ≥0∞) < ‖f x‖ₑ} :=
    (lintegral_mono (eNorm_radialRetraction_sub_radialRetraction_apply_le f hsr)).trans
      (lintegral_indicator_const_le _ _)
  have hsup : ‖radialRetraction r f - radialRetraction s f‖ₑ ≤ ((r - s : ℝ≥0) : ℝ≥0∞) := by
    rw [ContinuousMap.eNorm_eq_iSup_eNorm]
    exact iSup_le fun x ↦ (eNorm_radialRetraction_sub_radialRetraction_apply_le f hsr x).trans
      (indicator_le_self' (fun _ _ ↦ bot_le) x)
  refine (hT _).trans ?_
  rw [mul_assoc]
  gcongr C * ?_
  calc _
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
  -- The last retraction agrees with `f` up to seminorm zero, which `T` preserves.
  set F : ℕ → C(K, E) := fun j ↦ radialRetraction ((j + 1) * h) f
  set n := ⌈‖f‖ / h⌉₊
  have hFn : Inseparable f (F n) := by
    rw [Metric.inseparable_iff, dist_eq_norm, ContinuousMap.norm_eq_iSup_norm]
    have hx (x : K) : ‖(f - F n) x‖ = 0 := by
      rw [sub_apply, ContinuousMap.radialRetraction_apply,
        TauCeti.norm_sub_radialRetraction (NNReal.coe_nonneg _),
        max_eq_right (sub_nonpos.2 ((f.norm_coe_le_norm x).trans ?_))]
      have := Nat.le_ceil (‖f‖ / (h : ℝ))
      rw [div_le_iff₀ (NNReal.coe_pos.2 hh)] at this
      push_cast
      nlinarith [NNReal.coe_nonneg h]
    simp only [sub_apply] at hx
    simp [hx]
  have hlayer (j : ℕ) : ‖T (F (j + 1) - F j)‖ₑ ≤
      C * (ENNReal.ofReal h * μ {x | ENNReal.ofReal ((j + 1) * h) < ‖f x‖ₑ} ^ (1 / q)) := by
    have hle : ((j + 1 : ℝ≥0) * h) ≤ (((j + 1 : ℕ) : ℝ≥0) + 1) * h := by
      gcongr
      linarith
    refine (eNorm_apply_radialRetraction_sub_le T hq hT f hle).trans_eq ?_
    have hsub : (((j + 1 : ℕ) : ℝ≥0) + 1) * h - (j + 1) * h = h := by
      push_cast
      rw [← tsub_mul, add_tsub_cancel_left, one_mul]
    rw [hsub, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_coe_nnreal (p := (j + 1) * h)]
    simp
  calc ‖T f‖ₑ = ‖T (F 0) + ∑ j ∈ Finset.range n, T (F (j + 1) - F j)‖ₑ := by
        rw [← map_sum, Finset.sum_range_sub, ← map_add, add_sub_cancel]
        exact (hFn.map T.continuous).eNorm_eq_eNorm
    _ ≤ ‖T (F 0)‖ₑ + ∑ j ∈ Finset.range n, ‖T (F (j + 1) - F j)‖ₑ :=
        (eNorm_add_le _ _).trans (by gcongr; exact eNorm_sum_le _ _)
    _ ≤ ‖T‖ₑ * h + C * ∑' j : ℕ,
          ENNReal.ofReal h * μ {x | ENNReal.ofReal ((j + 1) * h) < ‖f x‖ₑ} ^ (1 / q) := by
        gcongr
        · exact T.le_opENorm_of_le (by simpa [F] using eNorm_radialRetraction_le h f)
        · refine (Finset.sum_le_sum fun j _ ↦ hlayer j).trans ?_
          rw [← Finset.mul_sum]
          gcongr
          exact sum_le_tsum _
    _ ≤ _ := by
        gcongr
        simp_rw [mul_comm _ (h : ℝ)]
        refine AntitoneOn.tsum_ofReal_mul_le_setLIntegral_Ioi
          (ψ := fun t ↦ μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / q)) (fun s _ t _ hst ↦ ?_) h
        exact ENNReal.rpow_le_rpow (measure_mono fun x hx ↦
          (ENNReal.ofReal_le_ofReal hst).trans_lt hx) (by positivity)

/-- **Mixed domination implies Lorentz domination.** Let `T : C(K, E) → X` be a bounded operator
on a compact space, `μ` a measure on `K`, `1 ≤ q` and `C ∈ [0, ∞]`. If
`‖T g‖ ≤ C ‖g‖₁ ^ (1 / q) ‖g‖_∞ ^ (1 - 1 / q)` for every continuous `g`, with `L¹` taken against
`μ` and `‖g‖_∞` the supremum norm, then `‖T f‖ ≤ C ∫₀^∞ μ {‖f‖ > t} ^ (1 / q) dt` for every
continuous `f`. When `f` is a.e. strongly measurable with respect to `μ`, the right side is
`C ‖f‖_{q, 1} / q`. -/
theorem eNorm_apply_le_mul_setLIntegral_of_forall_le (T : C(K, E) →L[𝕜] X) (μ : Measure K)
    {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hT : ∀ g : C(K, E), ‖T g‖ₑ ≤ C * (∫⁻ x, ‖g x‖ₑ ∂μ) ^ (1 / q) * ‖g‖ₑ ^ (1 - 1 / q))
    (f : C(K, E)) :
    ‖T f‖ₑ ≤ C * ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / q) := by
  refine ENNReal.le_of_forall_pos_le_add_ofReal_mul (C := ‖T‖ₑ) eNorm_ne_top fun ε hε ↦ ?_
  simpa [ENNReal.ofReal, add_comm, mul_comm] using
    eNorm_apply_le_add_of_forall_le T hq hT f (Real.toNNReal_pos.mpr hε)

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
  have hexp : 0 ≤ 1 - 1 / q := sub_nonneg.2 (div_le_one_of_le₀ hq (by positivity))
  have hmeas : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ :=
    f.continuous.eNorm.measurable.aemeasurable
  rw [mul_assoc]
  gcongr
  refine (TauCeti.setLIntegral_measure_rpow_le_lintegral_rpow_mul_essSup_rpow hmeas hq).trans ?_
  gcongr
  exact essSup_le_of_ae_le _ (.of_forall fun x ↦ eNorm_le_iff_norm_le.2 (f.norm_coe_le_norm x))

end ContinuousLinearMap
