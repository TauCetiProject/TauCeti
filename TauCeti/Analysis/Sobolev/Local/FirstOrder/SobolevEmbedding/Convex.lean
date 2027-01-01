/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.VectorD1p.Norm
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.CriticalSobolev

/-!
# The critical Sobolev inequality on convex domains, with a uniform constant

Let `E` be a real inner product space of finite dimension `d` and let `1 ≤ p < d`, with Sobolev
conjugate `1/q + 1/d = 1/p`. On a bounded convex open set `Ω`, functions with values in a
finite-dimensional space satisfy `‖u‖_{L^q(Ω)} ≤ C (‖u‖_{L^p(Ω)} + ‖Du‖_{L^p(Ω)})`. The constant
depends on `Ω` only through an upper bound for its diameter and a positive lower bound for its
measure. So it is the same, for example, for all the intersections of a ball of radius `R` with the
unit balls centred in it. For real functions this is `TauCeti.W1p.eLpNorm_value_le_of_convex`, whose
constant is explicit.

`TauCeti.exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm` has no condition on the shape of `Ω`, but bounds
`u` only on relatively compact subsets, by a constant which depends on them.

## Main results

* `TauCeti.exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_convex`: the uniform inequality for
  vector-valued functions with a weak derivative.
* `TauCeti.exists_eLpNormD1p_le_mul_eLpNormD1p_of_convex`: the same inequality for the norms
  `TauCeti.eLpNormD1p`.
-/

public section

open Bornology MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p q : ℝ≥0∞}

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
  have hR₀ : 0 ≤ R := diam_nonneg.trans hR
  refine hK (one_le_of_inv_add_eq_inv hpq) subset_rfl (fun v => ?_) h
  refine (W1p.eLpNorm_value_le_of_convex hq hpq hc hb v).trans ?_
  rw [ENNReal.coe_toNNReal hC₀]
  gcongr
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_
  · gcongr
  · rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    exact (ENNReal.ofReal_le_ofReal hmΩ).trans (ENNReal.ofReal_toReal hb.measure_lt_top.ne).le

/-- **The critical Sobolev inequality, uniformly over convex domains**, for the norms
`TauCeti.eLpNormD1p`. In dimension `d`, let `1 ≤ p < d` with Sobolev conjugate `1/q + 1/d = 1/p`,
and let `m > 0` and `R` be given. Then `‖u‖_{L^q(Ω)} + ‖Du‖_{L^p(Ω)}` is at most a constant times
the `W^{1,p}(Ω)` norm of `u`, for all bounded convex open sets `Ω` of diameter at most `R` and
measure at least `m`. -/
theorem exists_eLpNormD1p_le_mul_eLpNormD1p_of_convex [FiniteDimensional ℝ F] (hp : 1 ≤ p)
    (hq : q ≠ ∞) (hpq : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {m : ℝ} (hm : 0 < m) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ {Ω : Opens E}, Convex ℝ (Ω : Set E) → IsBounded (Ω : Set E) →
      diam (Ω : Set E) ≤ R → m ≤ μ.real Ω → ∀ u : E → F,
        eLpNormD1p q p Ω u μ ≤ C * eLpNormD1p p p Ω u μ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_convex F μ hp hq hpq hm R
  refine ⟨C + 1, fun {Ω} hc hb hR hmΩ u => ?_⟩
  by_cases hu : eLpNormD1p p p Ω u μ = ∞
  · simp [hu]
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_eLpNormD1p_ne_top hu
  have h := hC hc hb hR hmΩ hD
  rw [hD.eLpNormD1p_eq, hD.eLpNormD1p_eq, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  exact add_le_add h le_add_self

end TauCeti
