/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.CriticalSobolev
import TauCeti.MeasureTheory.Integral.Average

/-!
# The critical Sobolev inequality on convex domains, with a uniform constant

Let `E` be a real inner product space of finite dimension `d` and let `1 ≤ p < d`, with Sobolev
conjugate `1/q + 1/d = 1/p`. On a bounded convex open set `Ω`, functions with values in a
finite-dimensional space satisfy `‖u‖_{L^q(Ω)} ≤ C (‖u‖_{L^p(Ω)} + ‖Du‖_{L^p(Ω)})`. The constant
depends on `Ω` only through an upper bound for its diameter and a positive lower bound for its
measure. So it is the same, for example, for all the intersections of a ball of radius `R` with the
unit balls centred in it. This is the Sobolev–Poincaré inequality on convex domains, with the mean
of `u` bounded by Hölder's inequality.

`TauCeti.exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm` has no condition on the shape of `Ω`, but bounds
`u` only on relatively compact subsets, by a constant which depends on them.

## Main results

* `TauCeti.W1p.eLpNorm_value_le_of_convex`: the inequality for `TauCeti.W1p`.
* `TauCeti.exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_convex`: the uniform inequality for
  vector-valued functions with a weak derivative.
-/

public section

open Bornology MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p q : ℝ≥0∞}

/-- **The critical Sobolev inequality on a bounded convex domain.** In dimension `d`, let
`1 ≤ p < d` with Sobolev conjugate `1/q + 1/d = 1/p`. On a nonempty bounded convex open set `Ω`,
every `u ∈ W^{1,p}(Ω)` satisfies

`‖u‖_{L^q(Ω)} ≤ (32 q μ(B(0, 1)) ^ (1 - 1/d) (diam Ω) ^ d / μ(Ω) + μ(Ω) ^ (-1/d)) ‖u‖`. -/
theorem W1p.eLpNorm_value_le_of_convex [Fact (1 ≤ p)] (hq : q ≠ ∞)
    (hpq : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {Ω : Opens E} (hc : Convex ℝ (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hne : (Ω : Set E).Nonempty) (u : W1p μ Ω p) :
    eLpNorm (W1p.value u) q (μ.restrict Ω) ≤
      (ENNReal.ofReal (32 * q.toReal * μ.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
        diam (Ω : Set E) ^ finrank ℝ E / μ.real Ω) +
          μ Ω ^ (-(finrank ℝ E : ℝ)⁻¹)) * ‖u‖ₑ := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have h0 : μ Ω ≠ 0 := (Ω.isOpen.measure_pos μ hne).ne'
  have hfin : μ Ω ≠ ∞ := hb.measure_lt_top.ne
  have hq1 : 1 ≤ q := one_le_of_inv_add_eq_inv hpq
  have hq0 : q ≠ 0 := (one_pos.trans_le hq1).ne'
  have hp0 : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (one_pos.trans_le hp).ne'
  set a := ⨍ y in (Ω : Set E), W1p.value u y ∂μ
  -- The exponents of `μ Ω` in the bound for the mean.
  have hexp : -p.toReal⁻¹ + 1 / q.toReal = -(finrank ℝ E : ℝ)⁻¹ := by
    have h := congrArg ENNReal.toReal hpq
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hq0) (ne_top_of_le_ne_top hp0 (hpq ▸ le_add_self)),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
    rw [← h]
    ring
  have hconst : eLpNorm (fun _ : E => a) q (μ.restrict Ω) ≤
      μ Ω ^ (-(finrank ℝ E : ℝ)⁻¹) * ‖u‖ₑ := by
    rw [eLpNorm_const a hq0 (by simpa using h0), Measure.restrict_apply_univ, ← hexp,
      ENNReal.rpow_add _ _ h0 hfin, mul_right_comm]
    gcongr
    refine (enorm_setAverage_le hp).trans ?_
    gcongr
    exact (Lp.eNorm_def _).symm.trans_le (W1p.enorm_value_le u)
  calc eLpNorm (W1p.value u) q (μ.restrict Ω)
      = eLpNorm ((fun x => W1p.value u x - a) + fun _ => a) q (μ.restrict Ω) := by
        congr 1
        ext x
        simp
    _ ≤ _ := eLpNorm_add_le hq1
    _ ≤ _ := by
        rw [add_mul]
        refine add_le_add ((W1p.eLpNorm_value_sub_setAverage_le_mul_eNorm_gradient_of_convex hq hpq
          hc hb u).trans ?_) hconst
        gcongr
        exact W1p.enorm_gradient_le u

variable (F μ) in
/-- **The critical Sobolev inequality, uniformly over convex domains.** In dimension `d`, let
`1 ≤ p < d` with Sobolev conjugate `1/q + 1/d = 1/p`, and let `m > 0` and `R` be given. There is a
constant `C` such that `‖u‖_{L^q(Ω)} ≤ C (‖u‖_{L^p(Ω)} + ‖D‖_{L^p(Ω)})` for every bounded convex
open set `Ω` of diameter at most `R` and measure at least `m`, and every `u : E → F` with weak
derivative `D` on `Ω`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_convex [FiniteDimensional ℝ F] (hp : 1 ≤ p)
    (hq : q ≠ ∞) (hpq : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {m : ℝ} (hm : 0 < m) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ {Ω : Opens E}, Convex ℝ (Ω : Set E) → IsBounded (Ω : Set E) →
      diam (Ω : Set E) ≤ R → m ≤ μ.real Ω → ∀ {u : E → F} {D : E → E →L[ℝ] F},
        HasWeakFDerivOn μ Ω u D → eLpNorm u q (μ.restrict Ω) ≤
          C * (eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω)) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_w1p F μ
  -- The constant of `W1p.eLpNorm_value_le_of_convex`, with `R` and `m` for diameter and measure.
  let C₀ : ℝ≥0∞ := ENNReal.ofReal (32 * q.toReal * μ.real (ball 0 1) ^
    (1 - (finrank ℝ E : ℝ)⁻¹) * R ^ finrank ℝ E / m) +
      ENNReal.ofReal m ^ (-(finrank ℝ E : ℝ)⁻¹)
  have hC₀ : C₀ ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.rpow_ne_top_of_ne_zero (by simpa using hm) ENNReal.ofReal_ne_top⟩
  refine ⟨K * (C₀.toNNReal + 1), fun {Ω} hc hb hR hmΩ {u D} h => ?_⟩
  have hne : (Ω : Set E).Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h => ?_
    simp only [h, measureReal_empty] at hmΩ
    exact absurd hmΩ hm.not_ge
  have hR₀ : 0 ≤ R := diam_nonneg.trans hR
  refine hK (one_le_of_inv_add_eq_inv hpq) subset_rfl (fun v => ?_) h
  refine (W1p.eLpNorm_value_le_of_convex hq hpq hc hb hne v).trans ?_
  rw [ENNReal.coe_toNNReal hC₀]
  gcongr
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_
  · gcongr
  · rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    exact (ENNReal.ofReal_le_ofReal hmΩ).trans (ENNReal.ofReal_toReal hb.measure_lt_top.ne).le

end TauCeti
