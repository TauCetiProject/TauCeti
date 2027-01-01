/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Condensation.MassRV
public import TauCeti.Probability.Distributions.Zipf.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Regularly varying mass functions: the Zipf laws and a lattice obstruction

Examples for `TauCeti.Condensation.MassRV`.

* The Zipf law with exponent `s > 1` has regularly varying masses with `θ = s - 1` and a constant
  slow factor. So it is subexponential, its tail beyond `k` is asymptotic to
  `k ^ (1 - s) / ((s - 1) ζ(s))`, and `k ^ r` is integrable for `r < s - 1` but not for `r > s - 1`.
* *All large integers must be charged.* If `μ.real {k}` vanishes at every odd integer `k`, then
  the masses of `μ` are not regularly varying, for any `θ` and any slow factor. This applies to
  every law carried by the even integers, whatever the decay of its masses.
-/

public section

open MeasureTheory TauCeti TauCeti.Condensation TauCeti.Probability

/-- The masses `k ^ (-s) / ζ(s)` of the Zipf law with exponent `s > 1` are regularly varying with
`θ = s - 1` and the constant slow factor `1 / ζ(s)`. So the law is subexponential, its tail beyond
`k` is asymptotic to `k ^ (1 - s) / ((s - 1) ζ(s))`, and `k ^ r` is integrable exactly for
`r < s - 1`, apart from the boundary case `r = s - 1`. -/
example {s : ℝ} (hs : 1 < s) :
    MassRV (zipfMeasure s) (s - 1) (fun _ ↦ (riemannZeta s).re⁻¹) ∧
      SubexponentialMass (zipfMeasure s) ∧
      Filter.Tendsto (fun k : ℕ ↦ (zipfMeasure s).real (Set.Ioi k) /
        ((riemannZeta s).re⁻¹ / ((s - 1) * (k : ℝ) ^ (s - 1)))) Filter.atTop (nhds 1) ∧
      (∀ r < s - 1, Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (zipfMeasure s)) ∧
      ∀ r > s - 1, ¬ Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (zipfMeasure s) := by
  have hz : (0 : ℝ) < (riemannZeta s).re := riemannZeta_re_pos_of_one_lt hs
  have h : MassRV (zipfMeasure s) (s - 1) fun _ ↦ (riemannZeta s).re⁻¹ := by
    refine ⟨measurable_const, isRegularlyVarying_const (inv_pos.2 hz), ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with k hk
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hkpow : (k : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hkpos s).ne'
    rw [zipfMeasure_real_singleton hs, zipfWeightReal_def, add_sub_cancel, Real.rpow_neg hkpos.le]
    field_simp [hz.ne', hkpow]
  have : IsProbabilityMeasure (zipfMeasure s) := isProbabilityMeasure_zipfMeasure hs
  exact ⟨h, h.subexponentialMass, h.tendsto_measureReal_Ioi_div_div_mul_rpow (by linarith),
    fun _ hr ↦ h.integrable_rpow hr, fun _ hr ↦ h.not_integrable_rpow hr⟩

/-- If the masses `μ.real {k}` vanish at the odd integers, then they are not regularly varying, for
any `θ` and any slow factor. -/
example {μ : Measure ℕ} (hodd : ∀ j : ℕ, μ.real {2 * j + 1} = 0) (θ : ℝ) (L : ℝ → ℝ) :
    ¬ MassRV μ θ L := by
  intro h
  obtain ⟨N, hN⟩ := h.eventually_pos.exists_forall_of_atTop
  have hpos := hN (2 * N + 1) (by omega)
  rw [hodd N] at hpos
  exact lt_irrefl 0 hpos
