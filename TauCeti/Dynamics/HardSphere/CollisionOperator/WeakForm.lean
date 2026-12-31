/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.CollisionOperator.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.QuadraticGrowth
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.TemperateGrowth

/-!
# Weak form and collision invariants of the Boltzmann collision operator

Let `Q(g, g)` be the hard-sphere collision operator (`TauCeti.HardSphere.collisionOperator`). The
changes of variables `(v, w, ω) ↦ (w, v, −ω)` (`TauCeti.HardSphere.collisionSwap`) and
`(v, w, ω) ↦ (v', w', −ω)` (`TauCeti.HardSphere.collisionScatter`) preserve the measure
`dv dw dσ_S(ω)` and the collision kernel. The first one fixes `g(v') g(w') − g(v) g(w)` and the
second one changes its sign. This gives the weak form

`∫ Q(g, g) ψ dv = ¼ ∫∫∫ ((w − v)·ω)₊ (g(v') g(w') − g(v) g(w)) (ψ(v) + ψ(w) − ψ(v') − ψ(w'))`.

## Main results

* `TauCeti.HardSphere.integral_collisionOperator_mul_of_integrable`: the weak form whenever
  `((w − v)·ω)₊ (g(v') g(w') − g(v) g(w)) ψ(v)` is integrable. Then `Q(g, g) ψ` is integrable too
  (`TauCeti.HardSphere.integrable_collisionOperator_mul_of_integrable`).
* `TauCeti.HardSphere.integrable_collisionKernel_mul_sub_mul`: this holds for `β > 0` and measurable
  `g` and `ψ` with `|g v| ≤ C exp(−β ‖v‖² / 2)` and `|ψ v| ≤ K (1 + ‖v‖) ^ n`. The integrability
  results hold for every velocity measure of temperate growth.
* `TauCeti.HardSphere.integral_collisionOperator_mul`: the weak form for such `g` and `ψ`, with
  iterated integrals.
* `TauCeti.HardSphere.integral_collisionOperator_mul_eq_zero`: `∫ Q(g, g) ψ = 0` if moreover
  `ψ(v') + ψ(w') = ψ(v) + ψ(w)` in every collision.
* `TauCeti.HardSphere.integral_collisionOperator_mul_const_add_inner_add_mul_norm_sq_eq_zero`:
  for such `g` this applies to `ψ(v) = a + ⟪b, v⟫ + c ‖v‖²`. In particular the collision operator
  conserves mass, momentum and energy (`TauCeti.HardSphere.integral_collisionOperator`,
  `TauCeti.HardSphere.integral_collisionOperator_smul_self`,
  `TauCeti.HardSphere.integral_collisionOperator_mul_norm_sq`).

## References

* I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann* (arXiv:1208.5753v2),
  Section 2.2.
-/

public section

open MeasureTheory Metric
open scoped InnerProductSpace

namespace TauCeti.HardSphere

section Integrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- `Q(g, g) ψ` is integrable if the integrand of `∫ Q(g, g) ψ` is integrable in `(v, w, ω)`. -/
theorem integrable_collisionOperator_mul_of_integrable [SFinite (volume : Measure E)]
    {g ψ : E → ℝ}
    (h : Integrable (fun z : (E × E) × sphere (0 : E) 1 ↦ collisionKernel z *
      (g (scatter (z.2 : E) z.1).1 * g (scatter (z.2 : E) z.1).2 - g z.1.1 * g z.1.2) * ψ z.1.1)
      ((volume.prod volume).prod (volume : Measure E).toSphere)) :
    Integrable fun v ↦ collisionOperator g v * ψ v := by
  simpa only [collisionOperator_def, collisionKernel_def, integral_mul_const] using
    h.integral_prod_left.integral_prod_left

variable [SecondCountableTopology E] [BorelSpace E] [(volume : Measure E).HasTemperateGrowth]
  {g ψ : E → ℝ} {C K β : ℝ} {n : ℕ}

/-- For a measurable `g` with a Gaussian bound (`β > 0`) and a measurable `ψ` of polynomial growth,
the integrand of `∫ Q(g, g) ψ` is integrable in `(v, w, ω)`. -/
theorem integrable_collisionKernel_mul_sub_mul (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) (hψm : Measurable ψ)
    (hψ : ∀ v, |ψ v| ≤ K * (1 + ‖v‖) ^ n) :
    Integrable (fun z : (E × E) × sphere (0 : E) 1 ↦ collisionKernel z *
      (g (scatter (z.2 : E) z.1).1 * g (scatter (z.2 : E) z.1).2 - g z.1.1 * g z.1.2) * ψ z.1.1)
      ((volume.prod volume).prod (volume : Measure E).toSphere) := by
  have hd := (volume : Measure E).integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm_div_two hβ
  refine ((((hd (n + 1)).mul_prod (hd 1)).comp_fst (volume : Measure E).toSphere).const_mul
    (2 * C ^ 2 * K)).mono' (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  obtain ⟨⟨v, w⟩, ω⟩ := z
  have h₁ := norm_collisionKernel_mul_scatter_le hg v w ω
  have h₂ := norm_collisionKernel_mul_le hg v w ω
  rw [norm_mul, mul_sub, Real.norm_eq_abs (ψ v)]
  refine (mul_le_mul ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (hψ v) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  ring

/-- `Q(g, g) ψ` is integrable for a measurable `g` with a Gaussian bound (`β > 0`) and a measurable
`ψ` of polynomial growth. -/
theorem integrable_collisionOperator_mul (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) (hψm : Measurable ψ)
    (hψ : ∀ v, |ψ v| ≤ K * (1 + ‖v‖) ^ n) :
    Integrable fun v ↦ collisionOperator g v * ψ v :=
  have := Measure.HasTemperateGrowth.sigmaFinite (volume : Measure E)
  integrable_collisionOperator_mul_of_integrable
    (integrable_collisionKernel_mul_sub_mul hβ hgm hg hψm hψ)

/-- The collision operator is integrable, for a measurable profile with a Gaussian bound (`β > 0`).
-/
theorem integrable_collisionOperator (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) : Integrable (collisionOperator g) := by
  simpa using integrable_collisionOperator_mul hβ hgm hg (ψ := fun _ ↦ 1) measurable_const
    (K := 1) (n := 0) (by simp)

/-- The momentum density `Q(g, g)(v) v` is integrable, for a measurable profile with a Gaussian
bound (`β > 0`). -/
theorem integrable_collisionOperator_smul_self (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) :
    Integrable fun v ↦ collisionOperator g v • v := by
  have := Measure.HasTemperateGrowth.sigmaFinite (volume : Measure E)
  refine (integrable_collisionOperator_mul hβ hgm hg measurable_norm (K := 1) (n := 1)
    fun v ↦ ?_).mono (hgm.collisionOperator.smul measurable_id).aestronglyMeasurable
      (.of_forall fun v ↦ ?_)
  · simp
  · simp [norm_smul]

end Integrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Symmetrization: if `G` is invariant under the particle exchange and changes its sign under the
pre/post-collisional change of variables, then `G (ψ(v) + ψ(w) − ψ(v') − ψ(w'))` is
integrable as soon as `G ψ(v)` is, and its integral is four times as large. -/
private theorem integrable_and_integral_mul_eq_quarter
    {G : (E × E) × sphere (0 : E) 1 → ℝ} {ψ : E → ℝ}
    (hswap : ∀ z, G (collisionSwap z) = G z) (hscatter : ∀ z, G (collisionScatter z) = -G z)
    (h : Integrable (fun z ↦ G z * ψ z.1.1)
      ((volume.prod volume).prod (volume : Measure E).toSphere)) :
    Integrable (fun z ↦ G z * (ψ z.1.1 + ψ z.1.2 - ψ (scatter (z.2 : E) z.1).1 -
      ψ (scatter (z.2 : E) z.1).2)) ((volume.prod volume).prod (volume : Measure E).toSphere) ∧
    ∫ z, G z * ψ z.1.1 ∂((volume.prod volume).prod (volume : Measure E).toSphere) =
      1 / 4 * ∫ z, G z * (ψ z.1.1 + ψ z.1.2 - ψ (scatter (z.2 : E) z.1).1 -
        ψ (scatter (z.2 : E) z.1).2)
          ∂((volume.prod volume).prod (volume : Measure E).toSphere) := by
  have h₂ := measurePreserving_collisionSwap_volume.integrable_comp_of_integrable h
  have h₃ := measurePreserving_collisionScatter_volume.integrable_comp_of_integrable h
  have h₄ := measurePreserving_collisionScatter_volume.integrable_comp_of_integrable h₂
  have e₂ := integral_comp_collisionSwap volume volume (volume : Measure E).toSphere
    fun z ↦ G z * ψ z.1.1
  have e₃ := integral_comp_collisionScatter (volume.prod volume) (volume : Measure E).toSphere
    fun z ↦ G z * ψ z.1.1
  have e₄ := integral_comp_collisionScatter (volume.prod volume) (volume : Measure E).toSphere
    fun z ↦ G (collisionSwap z) * ψ (collisionSwap z).1.1
  have key : ∀ z, G z * (ψ z.1.1 + ψ z.1.2 - ψ (scatter (z.2 : E) z.1).1 -
      ψ (scatter (z.2 : E) z.1).2) = G z * ψ z.1.1 +
        G (collisionSwap z) * ψ (collisionSwap z).1.1 +
        G (collisionScatter z) * ψ (collisionScatter z).1.1 +
        G (collisionSwap (collisionScatter z)) * ψ (collisionSwap (collisionScatter z)).1.1 := by
    intro z
    simp only [hswap, hscatter, collisionSwap_fst_fst, collisionScatter_fst]
    ring
  simp_rw [key]
  refine ⟨((h.add h₂).add h₃).add h₄, ?_⟩
  have s₂ := integral_add h h₂
  have s₃ := integral_add (h.add h₂) h₃
  have s₄ := integral_add ((h.add h₂).add h₃) h₄
  simp only [Pi.add_apply, Function.comp_apply] at s₂ s₃ s₄
  rw [s₄, s₃, s₂, e₃, e₄, e₂]
  ring

/-- **Weak form of the collision operator**, under the assumption that the integrand of
`∫ Q(g, g) ψ` is integrable in `(v, w, ω)`. -/
theorem integral_collisionOperator_mul_of_integrable {g ψ : E → ℝ}
    (h : Integrable (fun z : (E × E) × sphere (0 : E) 1 ↦ collisionKernel z *
      (g (scatter (z.2 : E) z.1).1 * g (scatter (z.2 : E) z.1).2 - g z.1.1 * g z.1.2) * ψ z.1.1)
      ((volume.prod volume).prod (volume : Measure E).toSphere)) :
    ∫ v, collisionOperator g v * ψ v =
      1 / 4 * ∫ v, ∫ w, ∫ ω : sphere (0 : E) 1, max ⟪w - v, (ω : E)⟫_ℝ 0 *
        (g (scatter (ω : E) (v, w)).1 * g (scatter (ω : E) (v, w)).2 - g v * g w) *
        (ψ v + ψ w - ψ (scatter (ω : E) (v, w)).1 - ψ (scatter (ω : E) (v, w)).2)
          ∂(volume : Measure E).toSphere := by
  obtain ⟨hi, he⟩ := integrable_and_integral_mul_eq_quarter
    (fun z ↦ by
      rw [collisionKernel_collisionSwap]
      simp only [collisionSwap_def, coe_neg_sphere, scatter_neg, scatter_swap, Prod.fst_swap,
        Prod.snd_swap]
      ring)
    (fun z ↦ by
      rw [collisionKernel_collisionScatter]
      simp only [collisionScatter_def, coe_neg_sphere, scatter_neg,
        scatter_scatter _ (norm_eq_of_mem_sphere z.2)]
      ring) h
  rw [integral_prod_prod_eq_integral_integral_integral h,
    integral_prod_prod_eq_integral_integral_integral hi] at he
  simpa only [collisionOperator_def, collisionKernel_def, integral_mul_const] using he

/-- A test function `ψ` with `ψ(v') + ψ(w') = ψ(v) + ψ(w)` in every collision is a **collision
invariant**: `∫ Q(g, g) ψ = 0`, if the integrand of this integral is integrable in `(v, w, ω)`. -/
theorem integral_collisionOperator_mul_eq_zero_of_integrable {g ψ : E → ℝ}
    (hinv : ∀ ν : E, ‖ν‖ = 1 → ∀ p : E × E,
      ψ (scatter ν p).1 + ψ (scatter ν p).2 = ψ p.1 + ψ p.2)
    (h : Integrable (fun z : (E × E) × sphere (0 : E) 1 ↦ collisionKernel z *
      (g (scatter (z.2 : E) z.1).1 * g (scatter (z.2 : E) z.1).2 - g z.1.1 * g z.1.2) * ψ z.1.1)
      ((volume.prod volume).prod (volume : Measure E).toSphere)) :
    ∫ v, collisionOperator g v * ψ v = 0 := by
  have h₀ (v w : E) (ω : sphere (0 : E) 1) :
      ψ v + ψ w - ψ (scatter (ω : E) (v, w)).1 - ψ (scatter (ω : E) (v, w)).2 = 0 := by
    linear_combination -hinv ω (norm_eq_of_mem_sphere ω) (v, w)
  simp [integral_collisionOperator_mul_of_integrable h, h₀]

section Gaussian

variable {g ψ : E → ℝ} {C K β : ℝ} {n : ℕ}

/-- **Weak form of the collision operator.** For a measurable `g` with a Gaussian bound (`β > 0`)
and a measurable `ψ` of polynomial growth, `∫ Q(g, g) ψ = ¼ ∫∫∫ ((w − v)·ω)₊ (g(v') g(w') − g(v)
g(w)) (ψ(v) + ψ(w) − ψ(v') − ψ(w'))`. -/
theorem integral_collisionOperator_mul (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) (hψm : Measurable ψ)
    (hψ : ∀ v, |ψ v| ≤ K * (1 + ‖v‖) ^ n) :
    ∫ v, collisionOperator g v * ψ v =
      1 / 4 * ∫ v, ∫ w, ∫ ω : sphere (0 : E) 1, max ⟪w - v, (ω : E)⟫_ℝ 0 *
        (g (scatter (ω : E) (v, w)).1 * g (scatter (ω : E) (v, w)).2 - g v * g w) *
        (ψ v + ψ w - ψ (scatter (ω : E) (v, w)).1 - ψ (scatter (ω : E) (v, w)).2)
          ∂(volume : Measure E).toSphere :=
  integral_collisionOperator_mul_of_integrable
    (integrable_collisionKernel_mul_sub_mul hβ hgm hg hψm hψ)

/-- **Collision invariants.** For a measurable `g` with a Gaussian bound (`β > 0`), `∫ Q(g, g) ψ =
0` for every measurable `ψ` of polynomial growth with `ψ(v') + ψ(w') = ψ(v) + ψ(w)` in every
collision. -/
theorem integral_collisionOperator_mul_eq_zero (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) (hψm : Measurable ψ)
    (hψ : ∀ v, |ψ v| ≤ K * (1 + ‖v‖) ^ n)
    (hinv : ∀ ν : E, ‖ν‖ = 1 → ∀ p : E × E,
      ψ (scatter ν p).1 + ψ (scatter ν p).2 = ψ p.1 + ψ p.2) :
    ∫ v, collisionOperator g v * ψ v = 0 :=
  integral_collisionOperator_mul_eq_zero_of_integrable hinv
    (integrable_collisionKernel_mul_sub_mul hβ hgm hg hψm hψ)

/-- **Conservation laws.** For a measurable `g` with a Gaussian bound (`β > 0`),
`∫ Q(g, g)(v) (a + ⟪b, v⟫ + c ‖v‖²) dv = 0`. -/
theorem integral_collisionOperator_mul_const_add_inner_add_mul_norm_sq_eq_zero (hβ : 0 < β)
    (hgm : Measurable g) (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2))
    (a : ℝ) (b : E) (c : ℝ) :
    ∫ v, collisionOperator g v * (a + ⟪b, v⟫_ℝ + c * ‖v‖ ^ 2) = 0 := by
  refine integral_collisionOperator_mul_eq_zero hβ hgm hg (by fun_prop)
    (abs_add_inner_add_mul_norm_sq_le a b c)
    fun ν hν p ↦ ?_
  have h₁ := congrArg (⟪b, ·⟫_ℝ) (scatter_add ν p)
  simp only [inner_add_right] at h₁
  linear_combination h₁ + c * scatter_norm_sq_add ν hν p

/-- **Conservation of mass**: `∫ Q(g, g) = 0`, for a measurable profile with a Gaussian bound (`β >
0`). -/
theorem integral_collisionOperator (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) : ∫ v, collisionOperator g v = 0 := by
  simpa using
    integral_collisionOperator_mul_const_add_inner_add_mul_norm_sq_eq_zero hβ hgm hg 1 0 0

/-- **Conservation of momentum**: `∫ Q(g, g)(v) v dv = 0`, for a measurable profile with a Gaussian
bound (`β > 0`). -/
theorem integral_collisionOperator_smul_self (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) :
    ∫ v, collisionOperator g v • v = 0 := by
  refine ext_inner_left ℝ fun b ↦ ?_
  rw [← integral_inner (integrable_collisionOperator_smul_self hβ hgm hg), inner_zero_right]
  simpa [real_inner_smul_right] using
    integral_collisionOperator_mul_const_add_inner_add_mul_norm_sq_eq_zero hβ hgm hg 0 b 0

/-- **Conservation of energy**: `∫ Q(g, g)(v) ‖v‖² dv = 0`, for a measurable profile with a Gaussian
bound (`β > 0`). -/
theorem integral_collisionOperator_mul_norm_sq (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) :
    ∫ v, collisionOperator g v * ‖v‖ ^ 2 = 0 := by
  simpa using
    integral_collisionOperator_mul_const_add_inner_add_mul_norm_sq_eq_zero hβ hgm hg 0 0 1

end Gaussian

end TauCeti.HardSphere
