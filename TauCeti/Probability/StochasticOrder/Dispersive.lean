/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Quantile
public import TauCeti.Probability.StochasticOrder.Convex
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Probability.Quantile.Map

/-!
# The dispersive and star orders

For a measure `μ` on `ℝ` write `Q_μ = μ.quantile` for its lower quantile function. This file
defines two orders through the quantile functions at interior levels `0 < u ≤ v < 1`:

* `TauCeti.DispersiveLE μ ν`: `Q_μ(v) - Q_μ(u) ≤ Q_ν(v) - Q_ν(u)`, that is `Q_ν - Q_μ` is
  nondecreasing on `(0, 1)` (Shaked–Shanthikumar, (3.B.1), p. 148);
* `TauCeti.StarOrderLE μ ν`: `Q_ν(u) Q_μ(v) ≤ Q_ν(v) Q_μ(u)`, that is `Q_ν / Q_μ` is nondecreasing
  on `(0, 1)`, for laws carried by `(0, ∞)` (Shaked–Shanthikumar, (4.B.1), p. 214).

Shaked–Shanthikumar use the right-continuous inverse; the lower quantile gives the same orders,
since the two inverses differ only at countably many levels and both are monotone.

## Main results

* `TauCeti.DispersiveLE.cdf_le_of_tendsto_quantile`: laws in the dispersive order whose quantile
  functions have the same finite limit at `0+` are in the usual stochastic order
  (Shaked–Shanthikumar, Theorem 3.B.13(a), p. 154).
* `TauCeti.DispersiveLE.convexOrderLE_map_sub`: after centring, the dispersive order implies
  the convex order (Shaked–Shanthikumar, Theorem 3.B.16, p. 154).
* `TauCeti.DispersiveLE.variance_le`: the dispersive order compares variances when the larger
  law has a finite second moment (Shaked–Shanthikumar, (3.B.25), p. 155).
* `TauCeti.starOrderLE_iff_dispersiveLE_map_log`: for probability laws carried by `(0, ∞)`, the
  star order is the dispersive order of the laws of the logarithms (Shaked–Shanthikumar,
  Theorem 4.B.1, p. 214).

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, §§ 3.B and 4.B.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TauCeti

/-- The dispersive order `μ ≤disp ν`: every spread between two interior quantiles of `μ` is at
most the corresponding spread of `ν`. -/
def DispersiveLE (μ ν : Measure ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 →
    μ.quantile v - μ.quantile u ≤ ν.quantile v - ν.quantile u

/-- The star order `μ ≤* ν` for laws carried by `(0, ∞)`: the ratio of the quantile functions
`ν.quantile / μ.quantile` is nondecreasing on `(0, 1)`, written without division. -/
def StarOrderLE (μ ν : Measure ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 →
    ν.quantile u * μ.quantile v ≤ ν.quantile v * μ.quantile u

variable {μ ν ρ : Measure ℝ}

/-- Unfolds the dispersive order. -/
theorem dispersiveLE_def : DispersiveLE μ ν ↔
    ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 →
      μ.quantile v - μ.quantile u ≤ ν.quantile v - ν.quantile u :=
  Iff.rfl

/-- Unfolds the star order. -/
theorem starOrderLE_def : StarOrderLE μ ν ↔
    ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 →
      ν.quantile u * μ.quantile v ≤ ν.quantile v * μ.quantile u :=
  Iff.rfl

/-- The dispersive order is reflexive. -/
@[simp] theorem dispersiveLE_refl (μ : Measure ℝ) : DispersiveLE μ μ :=
  dispersiveLE_def.2 fun _ _ _ _ _ ↦ le_rfl

/-- The dispersive order is transitive. -/
theorem DispersiveLE.trans (hμν : DispersiveLE μ ν) (hνρ : DispersiveLE ν ρ) :
    DispersiveLE μ ρ :=
  dispersiveLE_def.2 fun u v hu huv hv ↦
    (dispersiveLE_def.1 hμν u v hu huv hv).trans (dispersiveLE_def.1 hνρ u v hu huv hv)

/-- The star order is reflexive. -/
@[simp] theorem starOrderLE_refl (μ : Measure ℝ) : StarOrderLE μ μ :=
  starOrderLE_def.2 fun _ _ _ _ _ ↦ (mul_comm _ _).le

/-- **Common left endpoint.** Laws in the dispersive order whose quantile functions tend to the
same finite `a` at `0+` are in the usual stochastic order: `cdf ν ≤ cdf μ`
(Shaked–Shanthikumar, Theorem 3.B.13(a), p. 154). -/
theorem DispersiveLE.cdf_le_of_tendsto_quantile (h : DispersiveLE μ ν) {a : ℝ}
    (hμ : Tendsto μ.quantile (𝓝[>] 0) (𝓝 a)) (hν : Tendsto ν.quantile (𝓝[>] 0) (𝓝 a))
    (x : ℝ) : cdf ν x ≤ cdf μ x := by
  refine (Measure.cdf_le_iff_quantile_le μ ν).2 (fun v hv0 hv1 ↦ ?_) x
  -- `Q_ν(v) - Q_μ(v) ≥ Q_ν(u) - Q_μ(u)` for `u ∈ (0, v]`, and the right side tends to `0`.
  have hlim : Tendsto (fun u ↦ ν.quantile u - μ.quantile u) (𝓝[>] 0) (𝓝 (a - a)) := hν.sub hμ
  rw [sub_self] at hlim
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), ν.quantile u - μ.quantile u ≤ ν.quantile v - μ.quantile v := by
    filter_upwards [Ioo_mem_nhdsGT hv0] with u hu
    linarith [dispersiveLE_def.1 h u v hu.1 hu.2.le hv1]
  linarith [le_of_tendsto hlim hev]

/-- The lower law in dispersive order inherits integrability of the quantile function.
Compare each quantile to the median before taking absolute values. -/
theorem DispersiveLE.integrableOn_quantile (h : DispersiveLE μ ν)
    (hν : IntegrableOn ν.quantile (Ioo 0 1)) : IntegrableOn μ.quantile (Ioo 0 1) := by
  let t : ℝ := 1 / 2
  have ht : t ∈ Ioo (0 : ℝ) 1 := by norm_num [t]
  have hd := (hν.sub (integrableOn_const (C := ν.quantile t) (by simp))).norm
  refine (hd.add (integrableOn_const (C := ‖μ.quantile t‖) (by simp))).mono'
    μ.measurable_quantile.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo ?_)
  intro u hu
  refine (norm_le_norm_sub_add (μ.quantile u) (μ.quantile t)).trans (add_le_add ?_ le_rfl)
  change ‖μ.quantile u - μ.quantile t‖ ≤ ‖ν.quantile u - ν.quantile t‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total t u with htu | hut
  · rw [abs_of_nonneg (sub_nonneg.mpr (μ.monotoneOn_quantile ht hu htu))]
    exact (dispersiveLE_def.mp h t u ht.left htu hu.right).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_sub_comm (ν.quantile u),
      abs_of_nonneg (sub_nonneg.mpr (μ.monotoneOn_quantile hu ht hut))]
    exact (dispersiveLE_def.mp h u t hu.left hut ht.right).trans (le_abs_self _)

/-- For laws of equal mean, dispersion gives convex order. Only the upper law needs
an integrability assumption. -/
theorem DispersiveLE.convexOrderLE_of_integral_id_eq [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : DispersiveLE μ ν) (hν : Integrable id ν)
    (hm : ∫ x, x ∂μ = ∫ x, x ∂ν) : ConvexOrderLE μ ν := by
  have hQν := ν.integrableOn_quantile_iff.mpr hν
  have hQμ := h.integrableOn_quantile hQν
  have hμ := μ.integrableOn_quantile_iff.mp hQμ
  refine convexOrderLE_iff_quantile.mpr ⟨hμ, hν, hm, fun p hp ↦ ?_⟩
  by_cases hl : ∀ u ∈ Ioo 0 p, ν.quantile u ≤ μ.quantile u
  · exact setIntegral_mono_on (hQν.mono_set (Ioo_subset_Ioo_right hp.right))
      (hQμ.mono_set (Ioo_subset_Ioo_right hp.right)) measurableSet_Ioo hl
  -- If the quantiles have crossed before p, compare the upper integrals instead.
  push Not at hl
  obtain ⟨u, hu, hlu⟩ := hl
  have hr : ∫ v in Ioo p 1, μ.quantile v ≤ ∫ v in Ioo p 1, ν.quantile v := by
    refine setIntegral_mono_on (hQμ.mono_set (Ioo_subset_Ioo_left hp.left))
      (hQν.mono_set (Ioo_subset_Ioo_left hp.left)) measurableSet_Ioo fun v hv ↦ ?_
    linarith [dispersiveLE_def.mp h u v hu.left (hu.right.trans hv.left).le hv.right]
  linarith [Measure.setIntegral_quantile_add_setIntegral_quantile_eq_integral hμ p,
    Measure.setIntegral_quantile_add_setIntegral_quantile_eq_integral hν p]

/-- **Centred convex order.** Subtracting the two means turns dispersive order into
convex order (Shaked–Shanthikumar, Theorem 3.B.16, p. 154). -/
theorem DispersiveLE.convexOrderLE_map_sub [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : DispersiveLE μ ν) (hν : Integrable id ν) :
    ConvexOrderLE (μ.map fun x ↦ x - ∫ y, y ∂μ) (ν.map fun x ↦ x - ∫ y, y ∂ν) := by
  have hq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (a : ℝ) {t : ℝ}
      (ht : 0 < t) (ht' : t < 1) : (ρ.map fun x ↦ x - a).quantile t = ρ.quantile t - a :=
    Measure.quantile_map_of_monotone (fun _ _ he ↦ sub_le_sub_right he _) (by fun_prop) ht ht'
  have hd : DispersiveLE (μ.map fun x ↦ x - ∫ y, y ∂μ) (ν.map fun x ↦ x - ∫ y, y ∂ν) := by
    rw [dispersiveLE_def]
    intro u v hu huv hv
    simp only [hq _ _ hu (huv.trans_lt hv), hq _ _ (hu.trans_le huv) hv,
      sub_sub_sub_cancel_right]
    exact dispersiveLE_def.mp h u v hu huv hv
  have hc (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      ∫ x, x ∂(ρ.map fun y ↦ y - ∫ z, z ∂ρ) = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simpa only [average_eq_integral] using integral_sub_average ρ (fun x ↦ x)
  refine hd.convexOrderLE_of_integral_id_eq ?_ ((hc μ).trans (hc ν).symm)
  rw [integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
  exact hν.sub (integrable_const _)

/-- **Variance comparison.** Dispersive order bounds variance when the upper law has
a finite second moment (Shaked–Shanthikumar, (3.B.25), p. 155). -/
theorem DispersiveLE.variance_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : DispersiveLE μ ν) (hν : MemLp id 2 ν) : Var[id; μ] ≤ Var[id; ν] := by
  have hc := h.convexOrderLE_map_sub (hν.integrable one_le_two)
  have hs : Integrable (fun x : ℝ ↦ x ^ 2) (ν.map fun x ↦ x - ∫ y, y ∂ν) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (hν.sub (memLp_const (∫ y, y ∂ν))).integrable_sq
  obtain ⟨-, hv⟩ := hc.integrable_and_integral_le (even_two.convexOn_pow (𝕜 := ℝ)) hs
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at hv
  rw [variance_eq_integral measurable_id.aemeasurable,
    variance_eq_integral measurable_id.aemeasurable]
  exact hv

/-- **Star order and logarithms.** For probability laws carried by `(0, ∞)`, `μ ≤* ν` exactly
when the laws of the logarithms are in the dispersive order (Shaked–Shanthikumar,
Theorem 4.B.1, p. 214). -/
theorem starOrderLE_iff_dispersiveLE_map_log [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Iic 0) = 0) (hν : ν (Iic 0) = 0) :
    StarOrderLE μ ν ↔ DispersiveLE (μ.map Real.log) (ν.map Real.log) := by
  -- Interior quantiles are positive, and those of the logarithm are their logarithms.
  have hae {ρ : Measure ℝ} (hρ : ρ (Iic 0) = 0) : ∀ᵐ x ∂ρ, x ∈ Ioi (0 : ℝ) :=
    ae_iff.2 (by simpa only [mem_Ioi, not_lt, ← Iic_def] using hρ)
  have hpos {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ρ (Iic 0) = 0) {t : ℝ} (h0 : 0 < t)
      (h1 : t < 1) : 0 < ρ.quantile t :=
    ordConnected_Ioi.quantile_mem (hae hρ) h0 h1
  rw [starOrderLE_def, dispersiveLE_def]
  refine forall₂_congr fun u v ↦ imp_congr_right fun hu ↦ imp_congr_right fun huv ↦
    imp_congr_right fun hv ↦ ?_
  have hu1 : u < 1 := huv.trans_lt hv
  have hv0 : 0 < v := hu.trans_le huv
  rw [Measure.quantile_map_log (hae hμ) hu hu1, Measure.quantile_map_log (hae hμ) hv0 hv,
    Measure.quantile_map_log (hae hν) hu hu1, Measure.quantile_map_log (hae hν) hv0 hv,
    ← Real.log_le_log_iff (mul_pos (hpos hν hu hu1) (hpos hμ hv0 hv))
      (mul_pos (hpos hν hv0 hv) (hpos hμ hu hu1)),
    Real.log_mul (hpos hν hu hu1).ne' (hpos hμ hv0 hv).ne',
    Real.log_mul (hpos hν hv0 hv).ne' (hpos hμ hu hu1).ne']
  constructor <;> intro h <;> linarith

end TauCeti
