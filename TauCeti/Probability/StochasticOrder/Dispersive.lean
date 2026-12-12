/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Quantile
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
