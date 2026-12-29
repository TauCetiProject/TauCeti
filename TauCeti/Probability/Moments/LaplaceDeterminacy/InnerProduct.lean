/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import TauCeti.Analysis.PositiveDefinite.Kernel.GaussianEnergy
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.CramerWold
import TauCeti.Probability.Moments.Determinacy

/-!
# Local Laplace determinacy on real inner product spaces

A finite measure with exponential moments on a neighbourhood of zero is determined by its
Laplace transform there. The proof uses scalar MGF determinacy for each real projection and
the Cramér–Wold device. In signed form: a real function whose products with the exponentials
`exp ⟪u, ·⟫` are integrable with integral zero for all `u` near zero vanishes almost everywhere.
As a consequence, a finite measure is determined by its integrals against the Gaussians
`y ↦ exp (-c ‖x - y‖²)`, for one fixed `c > 0` and all `x` near zero.

## Main results

* `MeasureTheory.Measure.ext_of_integral_exp_inner_eq`: if a measure `μ` has exponential moments
  on a neighbourhood of zero (so it is finite), a finite measure `ν` whose Laplace transform agrees
  with that of `μ` near zero equals `μ`.
* `MeasureTheory.ae_eq_zero_of_integral_exp_inner_mul_eq_zero`: a real function whose products
  with `exp ⟪u, ·⟫` are integrable with integral zero for all `u` near zero vanishes almost
  everywhere, for any measure.
* `MeasureTheory.Measure.ext_of_integral_exp_neg_mul_norm_sub_sq_eq`: finite measures with the
  same integrals against `y ↦ exp (-c ‖x - y‖²)` for all `x` near zero, where `c > 0` is fixed,
  are equal.
* `MeasureTheory.Measure.ext_prod_of_integral_exp_neg_mul_norm_sub_sq_eq`: a finite measure on a
  product of two such spaces is determined by its integrals against the products
  `(u, v) ↦ exp (-c₁ ‖x - u‖²) exp (-c₂ ‖y - v‖²)`, for fixed `c₁, c₂ > 0` and
  all `x` and `y` near zero.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families* (1986), proof of Theorem 2.12.
* M. J. Schervish, *Theory of Statistics* (1995), proof of Theorem 2.74.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Topology

namespace MeasureTheory

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ ν : Measure E}

/-- Laplace transforms agreeing near zero determine a finite measure on a second-countable real
inner product space. Exponential integrability near zero is only required of the first measure. -/
theorem Measure.ext_of_integral_exp_inner_eq [IsFiniteMeasure ν]
    (hint : ∀ᶠ u in 𝓝 (0 : E), Integrable (fun x ↦ exp ⟪u, x⟫) μ)
    (heq : (fun u ↦ ∫ x, exp ⟪u, x⟫ ∂μ) =ᶠ[𝓝 (0 : E)]
      (fun u ↦ ∫ x, exp ⟪u, x⟫ ∂ν)) :
    μ = ν := by
  have hμ : IsFiniteMeasure μ := by
    simpa [integrable_const_iff] using hint.self_of_nhds
  refine Measure.ext_of_map_inner fun y ↦ ?_
  let proj : E → ℝ := fun x ↦ ⟪x, y⟫
  have hmeas : Measurable proj := by fun_prop
  have hline : Tendsto (fun t : ℝ ↦ t • y) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ t • y) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  have hline_inner (t : ℝ) (x : E) : ⟪t • y, x⟫ = t * proj x := by
    simp only [proj, real_inner_smul_left, real_inner_comm y x]
  have hproj : μ.map proj = ν.map proj := by
    apply TauCeti.Measure.ext_of_mgf
    · rw [mem_interior_iff_mem_nhds]
      filter_upwards [hline.eventually hint] with t ht
      have hmap := integrable_map_measure (g := fun s : ℝ ↦ exp (t * s))
        (by fun_prop) (μ := μ) hmeas.aemeasurable
      exact hmap.mpr (by simpa only [hline_inner, Function.comp_def] using ht)
    · filter_upwards [hline.eventually heq] with t ht
      have hm : AEStronglyMeasurable (fun s : ℝ ↦ exp (t * s)) (μ.map proj) := by fun_prop
      have hn : AEStronglyMeasurable (fun s : ℝ ↦ exp (t * s)) (ν.map proj) := by fun_prop
      simpa only [mgf, id_eq, integral_map hmeas.aemeasurable hm,
        integral_map hmeas.aemeasurable hn, Function.comp_def, hline_inner] using ht
  exact hproj

/-- A real function `h` such that `exp ⟪u, ·⟫ * h` is integrable with integral `0` for all `u`
near zero vanishes almost everywhere. This is the signed form of
`MeasureTheory.Measure.ext_of_integral_exp_inner_eq`; the measure need not be finite. -/
theorem ae_eq_zero_of_integral_exp_inner_mul_eq_zero {h : E → ℝ}
    (hint : ∀ᶠ u in 𝓝 (0 : E), Integrable (fun x ↦ exp ⟪u, x⟫ * h x) μ)
    (hzero : ∀ᶠ u in 𝓝 (0 : E), ∫ x, exp ⟪u, x⟫ * h x ∂μ = 0) :
    h =ᵐ[μ] 0 := by
  have hh : Integrable h μ := by simpa using hint.self_of_nhds
  -- The positive and negative parts of `h` as densities: `μ.withDensity (ofReal ∘ k)` for
  -- `k = h` and `k = -h`. Their Laplace transforms are lower integrals against `μ`.
  have hlint (k : E → ℝ) (hk : AEMeasurable k μ) (u : E) :
      ∫⁻ x, ENNReal.ofReal (exp ⟪u, x⟫) ∂μ.withDensity (fun x ↦ ENNReal.ofReal (k x)) =
        ∫⁻ x, ENNReal.ofReal (exp ⟪u, x⟫ * k x) ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hk.ennreal_ofReal (by fun_prop)]
    congr with x
    rw [Pi.mul_apply, ENNReal.ofReal_mul (exp_pos _).le, mul_comm]
  have hexp (ρ : Measure E) (u : E) : AEStronglyMeasurable (fun x ↦ exp ⟪u, x⟫) ρ :=
    (by fun_prop : Continuous fun x : E ↦ exp ⟪u, x⟫).aestronglyMeasurable
  have hpos (ρ : Measure E) (u : E) : 0 ≤ᵐ[ρ] fun x ↦ exp ⟪u, x⟫ :=
    ae_of_all _ fun x ↦ (exp_pos _).le
  have hneg (u : E) (x : E) : exp ⟪u, x⟫ * -h x = -(exp ⟪u, x⟫ * h x) := mul_neg _ _
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (-h x)) :=
    isFiniteMeasure_withDensity_ofReal hh.neg.hasFiniteIntegral
  have heq : μ.withDensity (fun x ↦ ENNReal.ofReal (h x)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (-h x)) := by
    refine Measure.ext_of_integral_exp_inner_eq ?_ ?_
    · filter_upwards [hint] with u hu
      rw [← lintegral_ofReal_ne_top_iff_integrable (hexp _ u) (hpos _ u), hlint h hh.aemeasurable]
      exact hu.lintegral_lt_top.ne
    · filter_upwards [hint, hzero] with u hu hu0
      rw [integral_eq_lintegral_of_nonneg_ae (hpos _ u) (hexp _ u),
        integral_eq_lintegral_of_nonneg_ae (hpos _ u) (hexp _ u), hlint h hh.aemeasurable,
        hlint (fun x ↦ -h x) hh.aemeasurable.neg]
      simp only [hneg]
      rwa [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu, sub_eq_zero] at hu0
  filter_upwards [(withDensity_eq_iff hh.aemeasurable.ennreal_ofReal
    hh.aemeasurable.neg.ennreal_ofReal hh.lintegral_lt_top.ne).mp heq] with x hx
  have hmax := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at hmax
  simpa [hmax] using (max_zero_sub_eq_self (h x)).symm

/-- For a fixed `c > 0`, a finite measure is determined by its integrals against the Gaussians
`y ↦ exp (-c ‖x - y‖²)` with centre `x` near zero. -/
theorem Measure.ext_of_integral_exp_neg_mul_norm_sub_sq_eq [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x in 𝓝 (0 : E),
      ∫ y, exp (-(c * ‖x - y‖ ^ 2)) ∂μ = ∫ y, exp (-(c * ‖x - y‖ ^ 2)) ∂ν) :
    μ = ν := by
  let w : E → ENNReal := fun y ↦ ENNReal.ofReal (exp (-(c * ‖y‖ ^ 2)))
  have hw : Measurable w := by fun_prop
  have hw0 (y : E) : w y ≠ 0 := by simpa [w] using exp_pos _
  have hwtop (y : E) : w y ≠ ⊤ := ENNReal.ofReal_ne_top
  have hgauss (ρ : Measure E) [IsFiniteMeasure ρ] (x : E) :
      Integrable (fun y ↦ exp (-(c * ‖x - y‖ ^ 2))) ρ :=
    (integrable_map_measure (by fun_prop) measurable_prodMk_left.aemeasurable).1
      (TauCeti.integrable_exp_neg_mul_sq_norm_sub (ρ.map (Prod.mk x)) hc.le)
  -- Completing the square: `⟪u, y⟫ - c ‖y‖² = ‖u‖² / (4c) - c ‖u / (2c) - y‖²`.
  have hsq (u y : E) : (w y).toReal • exp ⟪u, y⟫ =
      exp (c * ‖(2 * c)⁻¹ • u‖ ^ 2) * exp (-(c * ‖(2 * c)⁻¹ • u - y‖ ^ 2)) := by
    rw [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, ← exp_add, ← exp_add,
      norm_sub_sq_real, real_inner_smul_left]
    congr 1
    field_simp
    ring
  have hlaplace (ρ : Measure E) (u : E) : ∫ y, exp ⟪u, y⟫ ∂ρ.withDensity w =
      exp (c * ‖(2 * c)⁻¹ • u‖ ^ 2) * ∫ y, exp (-(c * ‖(2 * c)⁻¹ • u - y‖ ^ 2)) ∂ρ := by
    rw [integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun y ↦ (hwtop y).lt_top)]
    simp only [hsq, integral_const_mul]
  have hint (u : E) : Integrable (fun y ↦ exp ⟪u, y⟫) (μ.withDensity w) := by
    rw [integrable_withDensity_iff_integrable_smul' hw (ae_of_all _ fun y ↦ (hwtop y).lt_top)]
    simp only [hsq]
    exact (hgauss μ _).const_mul _
  have : IsFiniteMeasure (ν.withDensity w) :=
    isFiniteMeasure_withDensity_ofReal (by simpa using (hgauss ν 0).hasFiniteIntegral)
  have hscale : Tendsto (fun u : E ↦ (2 * c)⁻¹ • u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul (2 * c)⁻¹).tendsto (0 : E)
  have heq : μ.withDensity w = ν.withDensity w :=
    Measure.ext_of_integral_exp_inner_eq (.of_forall hint) <| by
      filter_upwards [hscale.eventually h] with u hu
      rw [hlaplace, hlaplace, hu]
  rw [← withDensity_inv_same hw (ae_of_all μ hw0) (ae_of_all μ hwtop), heq,
    withDensity_inv_same hw (ae_of_all ν hw0) (ae_of_all ν hwtop)]

/-- **Products of Gaussians determine a finite measure on a product.** For fixed `c₁, c₂ > 0`, two
finite measures on `E × F` with the same integrals against
`(u, v) ↦ exp (-c₁ ‖x - u‖²) exp (-c₂ ‖y - v‖²)` for all `x` and `y` near zero are equal. -/
theorem Measure.ext_prod_of_integral_exp_neg_mul_norm_sub_sq_eq {F : Type*}
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {c₁ c₂ : ℝ} {ρ ρ' : Measure (E × F)} [IsFiniteMeasure ρ]
    [IsFiniteMeasure ρ'] (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : ∀ᶠ y in 𝓝 (0 : F), ∀ᶠ x in 𝓝 (0 : E),
      ∫ p, exp (-(c₁ * ‖x - p.1‖ ^ 2)) * exp (-(c₂ * ‖y - p.2‖ ^ 2)) ∂ρ =
      ∫ p, exp (-(c₁ * ‖x - p.1‖ ^ 2)) * exp (-(c₂ * ‖y - p.2‖ ^ 2)) ∂ρ') :
    ρ = ρ' := by
  let w (y : F) (p : E × F) : ENNReal := ENNReal.ofReal (exp (-(c₂ * ‖y - p.2‖ ^ 2)))
  have hw (y : F) : Measurable (w y) := by fun_prop
  have hw_one (y : F) (p : E × F) : w y p ≤ 1 := by
    rw [ENNReal.ofReal_le_one, exp_le_one_iff, neg_nonpos]
    positivity
  have hfin (y : F) (σ : Measure (E × F)) [IsFiniteMeasure σ] :
      IsFiniteMeasure (σ.withDensity (w y)) :=
    isFiniteMeasure_withDensity ((lintegral_mono (hw_one y)).trans_lt (by simp)).ne
  -- The first marginals with weight `w y` agree.
  have h₁ : ∀ᶠ y in 𝓝 (0 : F),
      (ρ.withDensity (w y)).map Prod.fst = (ρ'.withDensity (w y)).map Prod.fst := by
    have hint (y : F) (σ : Measure (E × F)) (x : E) :
        ∫ u, exp (-(c₁ * ‖x - u‖ ^ 2)) ∂(σ.withDensity (w y)).map Prod.fst =
          ∫ p, exp (-(c₁ * ‖x - p.1‖ ^ 2)) * exp (-(c₂ * ‖y - p.2‖ ^ 2)) ∂σ := by
      rw [integral_map (by fun_prop) (by fun_prop), integral_withDensity_eq_integral_toReal_smul
        (hw y) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp only [w, ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, mul_comm]
    exact h.mono fun y hy ↦ Measure.ext_of_integral_exp_neg_mul_norm_sub_sq_eq hc₁
      (hy.mono fun x hx ↦ by rw [hint, hint, hx])
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  -- The second marginals of the restrictions to `s × F` agree.
  have h₂ : (ρ.restrict (Prod.fst ⁻¹' s)).map Prod.snd =
      (ρ'.restrict (Prod.fst ⁻¹' s)).map Prod.snd := by
    have hint (σ : Measure (E × F)) (y : F) :
        ∫ v, exp (-(c₂ * ‖y - v‖ ^ 2)) ∂(σ.restrict (Prod.fst ⁻¹' s)).map Prod.snd =
          ((σ.withDensity (w y)).map Prod.fst s).toReal := by
      rw [integral_map (by fun_prop) (by fun_prop), Measure.map_apply measurable_fst hs,
        withDensity_apply _ (measurable_fst hs), integral_eq_lintegral_of_nonneg_ae
          (.of_forall fun _ ↦ (exp_pos _).le) (by fun_prop)]
    exact Measure.ext_of_integral_exp_neg_mul_norm_sub_sq_eq hc₂
      (h₁.mono fun y hy ↦ by rw [hint, hint, hy])
  have h₃ := congrArg (· t) h₂
  rw [Set.prod_eq, Set.inter_comm]
  simpa only [Measure.map_apply measurable_snd ht, Measure.restrict_apply (measurable_snd ht)]
    using h₃

end MeasureTheory
