/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Probability.StochasticOrder.Convex
public import TauCeti.Probability.StochasticOrder.Dispersive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Concavity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Quantile.Integral
import TauCeti.Probability.Quantile.Map

/-!
# Lorenz curves, the Lorenz order and the Gini index

Let `μ` be a law on `ℝ` with finite positive mean `m`, and write `Q_μ = μ.quantile` for its lower
quantile function. This file defines

* the **Lorenz curve** `TauCeti.lorenzCurve μ u = m⁻¹ ∫_(0,u] Q_μ`, for `u ∈ [0, 1]`: the share of
  the total held by the lowest fraction `u` of the population;
* the **Lorenz order** `TauCeti.LorenzOrderLE μ ν`: both laws have finite positive means, and the
  Lorenz curve of `ν` lies below that of `μ`, so that `ν` is the more unequal law;
* the **Gini index** `TauCeti.giniIndex μ = 1 - 2 ∫_0^1 lorenzCurve μ`, twice the area between the
  diagonal and the Lorenz curve.

The Lorenz curve of a law with mean `0`, or without a mean, is `0`, since the inverse of `0` is `0`.

## Main results

* `TauCeti.convexOn_lorenzCurve`: the Lorenz curve is convex on `[0, 1]`, from `0` to `1`.
* `TauCeti.lorenzCurve_of_nonpos` and `TauCeti.lorenzCurve_of_one_le`: the Lorenz curve is `0` on
  `(-∞, 0]` and constant on `[1, ∞)`.
* `TauCeti.lorenzCurve_le_self` and `TauCeti.lorenzCurve_dirac`: the Lorenz curve lies below the
  diagonal, which is the Lorenz curve of a point mass.
* `TauCeti.lorenzOrderLE_iff_convexOrderLE_of_integral_eq` and
  `TauCeti.lorenzOrderLE_iff_convexOrderLE`: the Lorenz order is the convex order between laws with
  the same positive mean, and for laws with positive means the convex order of the laws scaled to
  mean one.
* `TauCeti.StarOrderLE.lorenzOrderLE_of_integral_pos` and `TauCeti.StarOrderLE.lorenzOrderLE`: the
  star order implies the Lorenz order. The inequality `Q_ν(s) Q_μ(t) ≤ Q_ν(t) Q_μ(s)`, for
  `s ≤ u ≤ t`, is integrated over `s ∈ (0, u)` and `t ∈ (u, 1)`.
* `TauCeti.intervalIntegrable_lorenzCurve`: the Lorenz curve is interval integrable on `[0, 1]`.
* `TauCeti.LorenzOrderLE.giniIndex_le`: the Gini index is monotone in the Lorenz order.
* `TauCeti.giniIndex_eq_integral_abs_sub`: the Gini index is the mean absolute difference of two
  independent draws, divided by twice the mean.
* `TauCeti.lorenzCurve_map_const_mul`, `TauCeti.giniIndex_map_const_mul`,
  `TauCeti.lorenzOrderLE_map_const_mul_left` and `TauCeti.lorenzOrderLE_map_const_mul_right`: the
  Lorenz curve, the Gini index and the Lorenz order are invariant under scaling by `c > 0`.

## References

* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, § 17.C, pp. 713–723.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, (3.A.43) and
  Theorem 3.A.10, p. 119, and Theorem 4.B.4, p. 215.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-! ### Definitions -/

/-- The Lorenz curve `L_μ(u) = (∫ x dμ)⁻¹ ∫_(0,u] Q_μ`, where `Q_μ` is the lower quantile function.
It is used for laws with positive mean and `u ∈ [0, 1]`; it is identically `0` if the mean is `0` or
does not exist. -/
noncomputable def lorenzCurve (μ : Measure ℝ) (u : ℝ) : ℝ :=
  (∫ x, x ∂μ)⁻¹ * ∫ v in Ioc 0 u, μ.quantile v

/-- The Lorenz order `μ ≤L ν` between integrable laws with positive means: the Lorenz curve of `ν`
lies below that of `μ` on `[0, 1]`. The larger law is the more unequal one. -/
def LorenzOrderLE (μ ν : Measure ℝ) : Prop :=
  Integrable id μ ∧ Integrable id ν ∧ 0 < ∫ x, x ∂μ ∧ 0 < ∫ x, x ∂ν ∧
    ∀ u ∈ Icc (0 : ℝ) 1, lorenzCurve ν u ≤ lorenzCurve μ u

/-- The Gini index `1 - 2 ∫_0^1 L_μ`, where `L_μ` is the Lorenz curve. It is used for laws with
positive mean; it is `1` if the mean is `0` or does not exist. -/
noncomputable def giniIndex (μ : Measure ℝ) : ℝ :=
  1 - 2 * ∫ u in (0 : ℝ)..1, lorenzCurve μ u

variable {μ ν ρ : Measure ℝ}

/-- Unfolds the Lorenz curve. -/
theorem lorenzCurve_def (μ : Measure ℝ) (u : ℝ) :
    lorenzCurve μ u = (∫ x, x ∂μ)⁻¹ * ∫ v in Ioc 0 u, μ.quantile v :=
  (rfl)

/-- Unfolds the Lorenz order. -/
theorem lorenzOrderLE_def : LorenzOrderLE μ ν ↔
    Integrable id μ ∧ Integrable id ν ∧ 0 < ∫ x, x ∂μ ∧ 0 < ∫ x, x ∂ν ∧
      ∀ u ∈ Icc (0 : ℝ) 1, lorenzCurve ν u ≤ lorenzCurve μ u :=
  Iff.rfl

/-- The Lorenz order without the integrability clauses, which follow from the positive means: the
Bochner integral of a function that is not integrable is `0`. -/
theorem lorenzOrderLE_iff : LorenzOrderLE μ ν ↔
    0 < ∫ x, x ∂μ ∧ 0 < ∫ x, x ∂ν ∧ ∀ u ∈ Icc (0 : ℝ) 1, lorenzCurve ν u ≤ lorenzCurve μ u :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨.of_integral_ne_zero h.1.ne', .of_integral_ne_zero h.2.1.ne', h⟩⟩

/-- Unfolds the Gini index. -/
theorem giniIndex_def (μ : Measure ℝ) :
    giniIndex μ = 1 - 2 * ∫ u in (0 : ℝ)..1, lorenzCurve μ u :=
  (rfl)

/-- The left law in the Lorenz order has finite first moment. -/
theorem LorenzOrderLE.integrable_left (h : LorenzOrderLE μ ν) : Integrable id μ :=
  h.1

/-- The right law in the Lorenz order has finite first moment. -/
theorem LorenzOrderLE.integrable_right (h : LorenzOrderLE μ ν) : Integrable id ν :=
  h.2.1

/-- The left law in the Lorenz order has positive mean. -/
theorem LorenzOrderLE.integral_pos_left (h : LorenzOrderLE μ ν) : 0 < ∫ x, x ∂μ :=
  h.2.2.1

/-- The right law in the Lorenz order has positive mean. -/
theorem LorenzOrderLE.integral_pos_right (h : LorenzOrderLE μ ν) : 0 < ∫ x, x ∂ν :=
  h.2.2.2.1

/-- The more unequal law has the lower Lorenz curve on `[0, 1]`. -/
theorem LorenzOrderLE.lorenzCurve_le (h : LorenzOrderLE μ ν) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    lorenzCurve ν u ≤ lorenzCurve μ u :=
  h.2.2.2.2 u hu

/-- The Lorenz order is reflexive on integrable laws with positive mean. -/
theorem lorenzOrderLE_refl (hμ : 0 < ∫ x, x ∂μ) : LorenzOrderLE μ μ :=
  lorenzOrderLE_iff.2 ⟨hμ, hμ, fun _ _ ↦ le_rfl⟩

/-- The Lorenz order is transitive. -/
theorem LorenzOrderLE.trans (hμν : LorenzOrderLE μ ν) (hνρ : LorenzOrderLE ν ρ) :
    LorenzOrderLE μ ρ :=
  ⟨hμν.integrable_left, hνρ.integrable_right, hμν.integral_pos_left, hνρ.integral_pos_right,
    fun _ hu ↦ (hνρ.lorenzCurve_le hu).trans (hμν.lorenzCurve_le hu)⟩

/-! ### The Lorenz curve -/

/-- The Lorenz curve vanishes everywhere when the mean is zero or undefined. -/
@[simp]
theorem lorenzCurve_of_integral_eq_zero (h : ∫ x, x ∂μ = 0) (u : ℝ) : lorenzCurve μ u = 0 := by
  rw [lorenzCurve_def, h, inv_zero, zero_mul]

/-- The Lorenz curve vanishes at `0`. -/
@[simp]
theorem lorenzCurve_zero (μ : Measure ℝ) : lorenzCurve μ 0 = 0 := by
  simp [lorenzCurve_def]

/-- The Lorenz curve vanishes on `(-∞, 0]`. -/
@[simp low]
theorem lorenzCurve_of_nonpos (μ : Measure ℝ) {u : ℝ} (hu : u ≤ 0) : lorenzCurve μ u = 0 := by
  simp [lorenzCurve_def, Ioc_eq_empty hu.not_gt]

/-- Beyond `1` the Lorenz curve stays at its value at `1`, since the quantile function vanishes at
levels above `1`. -/
@[simp]
theorem lorenzCurve_of_one_le (μ : Measure ℝ) {u : ℝ} (hu : 1 ≤ u) :
    lorenzCurve μ u = lorenzCurve μ 1 := by
  rw [lorenzCurve_def, lorenzCurve_def,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right hu)
      fun v hv ↦ Measure.quantile_of_one_lt μ (not_le.1 fun h ↦ hv.2 ⟨hv.1.1, h⟩)]

/-- The Lorenz curve of a law whose mean exists and is not `0` takes the value `1` at `1`. -/
@[simp]
theorem lorenzCurve_one [IsProbabilityMeasure μ] (hμ : ∫ x, x ∂μ ≠ 0) : lorenzCurve μ 1 = 1 := by
  rw [lorenzCurve_def, integral_Ioc_eq_integral_Ioo, Measure.setIntegral_quantile_eq_integral,
    inv_mul_cancel₀ hμ]

/-- The Lorenz curve is continuous on `[0, 1]`. -/
theorem continuousOn_lorenzCurve (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ContinuousOn (lorenzCurve μ) (Icc 0 1) := by
  by_cases hμ : Integrable id μ
  · exact (continuousOn_const.mul (intervalIntegral.continuousOn_primitive
      (Measure.integrableOn_quantile_Icc μ hμ))).congr fun u _ ↦ lorenzCurve_def μ u
  · have h0 : ∫ x, x ∂μ = 0 := integral_undef hμ
    exact continuousOn_const.congr fun u _ ↦ lorenzCurve_of_integral_eq_zero h0 u

/-- **Convexity of the Lorenz curve.** The Lorenz curve of a law with positive mean is convex on
`[0, 1]`, with value `0` at `0` and `1` at `1` (Marshall–Olkin–Arnold, p. 715). -/
theorem convexOn_lorenzCurve [IsProbabilityMeasure μ] (hpos : 0 < ∫ x, x ∂μ) :
    ConvexOn ℝ (Icc 0 1) (lorenzCurve μ) ∧ lorenzCurve μ 0 = 0 ∧ lorenzCurve μ 1 = 1 := by
  refine ⟨?_, lorenzCurve_zero μ, lorenzCurve_one hpos.ne'⟩
  have hint := Measure.integrableOn_quantile_Icc μ (.of_integral_ne_zero hpos.ne')
  have hmono : MonotoneOn μ.quantile (interior (Icc 0 1)) := by
    rw [interior_Icc]
    exact Measure.monotoneOn_quantile μ
  have hconv := hmono.convexOn_primitive (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one)
    fun x hx y hy ↦ intervalIntegrable_iff.mpr (hint.mono_set
      (uIoc_subset_uIcc.trans ((convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset hx hy)))
  refine (hconv.smul (inv_nonneg.2 hpos.le)).congr fun u hu ↦ ?_
  rw [lorenzCurve_def, ← intervalIntegral.integral_of_le hu.1]
  exact smul_eq_mul _ _

/-- The Lorenz curve of a law with nonnegative mean lies below the diagonal on `[0, ∞)`. -/
theorem lorenzCurve_le_self [IsProbabilityMeasure μ] (hμ : 0 ≤ ∫ x, x ∂μ) {u : ℝ}
    (hu : 0 ≤ u) : lorenzCurve μ u ≤ u := by
  obtain h0 | hpos := hμ.eq_or_lt
  · rw [lorenzCurve_of_integral_eq_zero h0.symm]
    exact hu
  obtain ⟨hconv, h0, h1⟩ := convexOn_lorenzCurve hpos
  rcases le_total u 1 with hu1 | hu1
  · simpa [h0, h1] using hconv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (sub_nonneg.2 hu1) hu (sub_add_cancel 1 u)
  · rw [lorenzCurve_of_one_le μ hu1, h1]
    exact hu1

/-- The Lorenz curve of a point mass at `a ≠ 0` is the diagonal. -/
@[simp]
theorem lorenzCurve_dirac {a u : ℝ} (ha : a ≠ 0) (hu : u ∈ Icc (0 : ℝ) 1) :
    lorenzCurve (Measure.dirac a) u = u := by
  rw [lorenzCurve_def, setIntegral_congr_fun (g := fun _ ↦ a) measurableSet_Ioc fun v hv ↦
    Measure.quantile_dirac a hv.1 (hv.2.trans hu.2)]
  simp [hu.1, mul_comm u a, inv_mul_cancel_left₀ ha]

/-- The Gini index of a point mass at a nonzero value is zero. -/
@[simp]
theorem giniIndex_dirac {a : ℝ} (ha : a ≠ 0) : giniIndex (Measure.dirac a) = 0 := by
  have h : ∫ u in (0 : ℝ)..1, lorenzCurve (Measure.dirac a) u = ∫ u in (0 : ℝ)..1, u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun _ hu ↦ lorenzCurve_dirac ha hu
  rw [giniIndex_def, h, integral_id]
  norm_num

/-! ### Scale invariance -/

/-- The Lorenz curve is invariant under scaling by `c > 0`. -/
@[simp]
theorem lorenzCurve_map_const_mul [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) (u : ℝ) :
    lorenzCurve (μ.map (c * ·)) u = lorenzCurve μ u := by
  have hq : ∫ v in Ioc 0 u, (μ.map (c * ·)).quantile v = c * ∫ v in Ioc 0 u, μ.quantile v := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with v hv hvu
    obtain hv1 | hv1 := lt_or_gt_of_ne hv
    · exact Measure.quantile_map_const_mul hc.le hvu.1 hv1
    · rw [Measure.quantile_of_one_lt _ hv1, Measure.quantile_of_one_lt _ hv1, mul_zero]
  rw [lorenzCurve_def, lorenzCurve_def, hq, integral_map (by fun_prop) (by fun_prop),
    integral_const_mul, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hc.ne', one_mul]

/-- The Gini index is invariant under scaling by `c > 0`. -/
@[simp]
theorem giniIndex_map_const_mul [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) :
    giniIndex (μ.map (c * ·)) = giniIndex μ := by
  simp_rw [giniIndex_def, lorenzCurve_map_const_mul hc]

/-- The Lorenz order is invariant under scaling of the smaller law by `c > 0`. -/
@[simp]
theorem lorenzOrderLE_map_const_mul_left [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) :
    LorenzOrderLE (μ.map (c * ·)) ν ↔ LorenzOrderLE μ ν := by
  simp_rw [lorenzOrderLE_iff, lorenzCurve_map_const_mul hc]
  rw [integral_map (by fun_prop) (by fun_prop), integral_const_mul, mul_pos_iff_of_pos_left hc]

/-- The Lorenz order is invariant under scaling of the larger law by `c > 0`. -/
@[simp]
theorem lorenzOrderLE_map_const_mul_right [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 < c) :
    LorenzOrderLE μ (ν.map (c * ·)) ↔ LorenzOrderLE μ ν := by
  simp_rw [lorenzOrderLE_iff, lorenzCurve_map_const_mul hc]
  rw [integral_map (by fun_prop) (by fun_prop), integral_const_mul, mul_pos_iff_of_pos_left hc]

/-! ### The Lorenz order and the convex order -/

/-- **Between laws with the same positive mean, the Lorenz order is the convex order.** Their
Lorenz curves are the lower quantile integrals divided by the common mean. -/
theorem lorenzOrderLE_iff_convexOrderLE_of_integral_eq [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∫ x, x ∂μ = ∫ x, x ∂ν) (hν : 0 < ∫ x, x ∂ν) :
    LorenzOrderLE μ ν ↔ ConvexOrderLE μ ν := by
  simp only [lorenzOrderLE_def, convexOrderLE_iff_quantile, lorenzCurve_def, h, hν, true_and,
    mul_le_mul_iff_right₀ (inv_pos.2 hν), integral_Ioc_eq_integral_Ioo]

/-- **For laws with positive means, the Lorenz order is the convex order of the laws scaled to mean
one** (Marshall–Olkin–Arnold, 17.C.8–17.C.10, p. 719; Shaked–Shanthikumar, Theorem 3.A.10,
p. 119). -/
theorem lorenzOrderLE_iff_convexOrderLE [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : 0 < ∫ x, x ∂μ) (hν : 0 < ∫ x, x ∂ν) :
    LorenzOrderLE μ ν ↔
      ConvexOrderLE (μ.map (· / ∫ y, y ∂μ)) (ν.map (· / ∫ y, y ∂ν)) := by
  have hone {ρ : Measure ℝ} (hρ : 0 < ∫ x, x ∂ρ) :
      ∫ x, x ∂(ρ.map ((∫ y, y ∂ρ)⁻¹ * ·)) = 1 := by
    rw [integral_map (by fun_prop) (by fun_prop), integral_const_mul, inv_mul_cancel₀ hρ.ne']
  simp only [div_eq_inv_mul]
  rw [← lorenzOrderLE_iff_convexOrderLE_of_integral_eq ((hone hμ).trans (hone hν).symm)
      ((hone hν).symm ▸ one_pos),
    lorenzOrderLE_map_const_mul_left (inv_pos.2 hμ),
    lorenzOrderLE_map_const_mul_right (inv_pos.2 hν)]

/-! ### The star order implies the Lorenz order -/

/-- **The star order implies the Lorenz order**, for laws with positive means. The laws may charge
`(-∞, 0]`, where the star order is read in its cross-multiplied form. -/
theorem StarOrderLE.lorenzOrderLE_of_integral_pos [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : StarOrderLE μ ν) (hμ : 0 < ∫ x, x ∂μ) (hν : 0 < ∫ x, x ∂ν) : LorenzOrderLE μ ν := by
  have hμi : Integrable id μ := .of_integral_ne_zero hμ.ne'
  have hνi : Integrable id ν := .of_integral_ne_zero hν.ne'
  refine lorenzOrderLE_iff.2 ⟨hμ, hν, fun u hu ↦ ?_⟩
  -- The integrals of the quantile function over `(0, u)` and `(u, 1)` add up to the mean.
  have hsub₁ : Ioo 0 u ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hu.2
  have hsub₂ : Ioo u 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hu.1
  have hsplit {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : Integrable id ρ) :
      ∫ x, x ∂ρ = (∫ v in Ioo 0 u, ρ.quantile v) + ∫ v in Ioo u 1, ρ.quantile v := by
    rw [← Measure.setIntegral_quantile_eq_integral]
    exact (intervalIntegral.setIntegral_Ioo_add_adjacent_intervals hu.1 hu.2
      ((Measure.integrableOn_quantile_iff ρ).2 hρ)).symm
  have hμq := (Measure.integrableOn_quantile_iff μ).2 hμi
  have hνq := (Measure.integrableOn_quantile_iff ν).2 hνi
  -- Integrate the defining inequality over `s ∈ (0, u)` and `t ∈ (u, 1)`.
  have hcross : (∫ s in Ioo 0 u, ν.quantile s) * ∫ t in Ioo u 1, μ.quantile t ≤
      (∫ s in Ioo 0 u, μ.quantile s) * ∫ t in Ioo u 1, ν.quantile t := by
    rw [← integral_mul_const, ← integral_mul_const]
    refine setIntegral_mono_on ((hνq.mono_set hsub₁).mul_const _) ((hμq.mono_set hsub₁).mul_const _)
      measurableSet_Ioo fun s hs ↦ ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on ((hμq.mono_set hsub₂).const_mul _) ((hνq.mono_set hsub₂).const_mul _)
      measurableSet_Ioo fun t ht ↦ ?_
    exact (starOrderLE_def.1 h s t hs.1 (hs.2.trans ht.1).le ht.2).trans_eq (mul_comm _ _)
  rw [lorenzCurve_def, lorenzCurve_def, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hν hμ, hsplit hμi, hsplit hνi]
  linarith

/-- **The star order implies the Lorenz order** (Marshall–Olkin–Arnold, 17.C.15, p. 723), for
integrable laws carried by `(0, ∞)`. -/
theorem StarOrderLE.lorenzOrderLE [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : StarOrderLE μ ν) (hμ0 : μ (Iic 0) = 0) (hν0 : ν (Iic 0) = 0) (hμ : Integrable id μ)
    (hν : Integrable id ν) : LorenzOrderLE μ ν := by
  have hpos {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ0 : ρ (Iic 0) = 0)
      (hρ : Integrable id ρ) : 0 < ∫ x, x ∂ρ := by
    have hae : ∀ᵐ x ∂ρ, 0 < x := ae_iff.2 (by simpa only [not_lt, ← Iic_def] using hρ0)
    exact (integral_nonneg_of_ae (hae.mono fun _ hx ↦ hx.le)).lt_of_ne' fun h0 ↦
      IsProbabilityMeasure.ne_zero ρ
        (TauCeti.MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos hae hρ h0)
  exact h.lorenzOrderLE_of_integral_pos (hpos hμ0 hμ) (hpos hν0 hν)

/-! ### The Gini index -/

/-- The Gini index is one when the mean is zero or undefined. -/
@[simp]
theorem giniIndex_of_integral_eq_zero (h : ∫ x, x ∂μ = 0) : giniIndex μ = 1 := by
  simp [giniIndex_def, lorenzCurve_of_integral_eq_zero h]

/-- The Lorenz curve is interval integrable on `[0, 1]`, being continuous there. -/
theorem intervalIntegrable_lorenzCurve (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IntervalIntegrable (lorenzCurve μ) volume 0 1 :=
  (continuousOn_lorenzCurve μ).intervalIntegrable_of_Icc zero_le_one

/-- **The Gini index is monotone in the Lorenz order** (Marshall–Olkin–Arnold, p. 721). -/
theorem LorenzOrderLE.giniIndex_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : LorenzOrderLE μ ν) : giniIndex μ ≤ giniIndex ν := by
  have := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_lorenzCurve ν)
    (intervalIntegrable_lorenzCurve μ) (fun _ hu ↦ h.lorenzCurve_le hu)
  rw [giniIndex_def, giniIndex_def]
  linarith

/-- **The Gini index as a mean difference** (Marshall–Olkin–Arnold, (13a), p. 721): the mean
absolute difference of two independent draws, divided by twice the mean. The formula holds for every
law whose mean exists and is not `0`. -/
theorem giniIndex_eq_integral_abs_sub [IsProbabilityMeasure μ] (hμ : ∫ x, x ∂μ ≠ 0) :
    giniIndex μ = (∫ z, |z.1 - z.2| ∂(μ.prod μ)) / (2 * ∫ x, x ∂μ) := by
  rw [Measure.integral_abs_sub_prod_self_eq μ (.of_integral_ne_zero hμ), giniIndex_def]
  simp_rw [lorenzCurve_def]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  field_simp
  ring

/-- The Gini index of a law with nonnegative mean is nonnegative. -/
theorem giniIndex_nonneg [IsProbabilityMeasure μ] (hμ : 0 ≤ ∫ x, x ∂μ) : 0 ≤ giniIndex μ := by
  obtain h0 | hpos := hμ.eq_or_lt
  · rw [giniIndex_of_integral_eq_zero h0.symm]
    exact zero_le_one
  rw [giniIndex_eq_integral_abs_sub hpos.ne']
  exact div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)

end TauCeti
