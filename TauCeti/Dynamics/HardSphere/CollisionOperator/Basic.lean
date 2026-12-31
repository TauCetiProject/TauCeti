/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import TauCeti.Dynamics.HardSphere.CollisionKernel.Scatter
public import TauCeti.Dynamics.HardSphere.Maxwellian
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Measure.TemperateGrowth
import TauCeti.MeasureTheory.Integral.HaarToSphere.NormalMoment

/-!
# The Boltzmann collision operator for hard spheres

For a velocity profile `g : E → ℝ` on a finite-dimensional real inner product space, the hard-sphere
collision operator is

`Q(g, g)(v) = ∫ w, ∫ ω, ((w − v)·ω)₊ (g(v') g(w') − g(v) g(w)) dσ_S(ω) dw`,

where `(v', w') = σ_ω(v, w)` are the scattered velocities (`TauCeti.HardSphere.scatter`),
`((w − v)·ω)₊` is `TauCeti.HardSphere.collisionKernel`, and `σ_S` is the surface measure
`volume.toSphere` of the unit sphere.

## Main definitions

* `TauCeti.HardSphere.collisionOperator`: the operator `Q(g, g)`.
* `TauCeti.HardSphere.collisionGain`, `TauCeti.HardSphere.collisionLoss`: the integrals of
  `((w − v)·ω)₊ g(v') g(w')` and of `((w − v)·ω)₊ g(v) g(w)`.

## Main results

Let `g` be measurable with `|g v| ≤ C exp(−β ‖v‖² / 2)`, where `β > 0`. The convergence, the
splitting and the bound below hold for every velocity measure `volume` of temperate growth, for
instance a Haar measure or its restriction to a ball.

* `TauCeti.HardSphere.integrable_collisionKernel_mul_scatter` and
  `TauCeti.HardSphere.integrable_collisionKernel_mul`: the gain and the loss integral converge
  absolutely for every `v`. The bound `|g(v') g(w')| ≤ C² exp(−β (‖v‖² + ‖w‖²) / 2)`
  (`TauCeti.HardSphere.abs_mul_scatter_le`) follows from conservation of energy.
* `TauCeti.HardSphere.collisionOperator_eq_gain_sub_loss`: `Q(g, g)` is the gain minus the loss. By
  `TauCeti.HardSphere.collisionOperator_eq_gain_sub_loss_of_integrable` this holds for every `g` for
  which both integrals converge absolutely.
* `TauCeti.HardSphere.abs_collisionOperator_le`: `|Q(g, g)(v)| ≤ C' (1 + ‖v‖) exp(−β ‖v‖² / 2)`,
  where the explicit constant `C'` depends only on `C`, `β`, the space and its measure.
  This holds also without measurability.
* `TauCeti.HardSphere.collisionLoss_eq`: for the canonical volume of a space of dimension `d` the
  loss is `g(v) ω_{d−1} ∫ ‖w − v‖ g(w) dw`, with `ω_{d−1}` the volume of the unit ball of `ℝ^{d−1}`.
  This is an identity of Bochner integrals for every `g`; it does not claim convergence, since a
  Bochner integral is `0` when its integrand is not integrable.

`Q(g, g)` vanishes when `g(v') g(w') = g(v) g(w)` in every collision
(`TauCeti.HardSphere.collisionOperator_eq_zero_of_mul_scatter`), in particular for Maxwellians
(`TauCeti.HardSphere.collisionOperator_maxwellian`). For a measurable family of profiles it is
measurable in the parameter and the velocity
(`TauCeti.HardSphere.measurable_collisionOperator_uncurry`).

The weak form and the collision invariants are in
`TauCeti.Dynamics.HardSphere.CollisionOperator.WeakForm`.

## References

* I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann* (arXiv:1208.5753v2),
  (2.1.2) and Section 2.2.
* T. Bodineau, I. Gallagher, L. Saint-Raymond and S. Simonella, *Statistical dynamics of a hard
  sphere gas: fluctuating Boltzmann equation and large deviations* (arXiv:2008.10403), (1.2.2).
* Y. Deng, Z. Hani and X. Ma, *Long time derivation of the Boltzmann equation from hard sphere
  dynamics* (arXiv:2408.07818), (1.13).
-/

public section

open MeasureTheory Metric
open scoped InnerProductSpace

namespace TauCeti.HardSphere

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- The hard-sphere collision operator
`Q(g, g)(v) = ∫ w, ∫ ω, ((w − v)·ω)₊ (g(v') g(w') − g(v) g(w))`, where `(v', w') = σ_ω(v, w)`. -/
noncomputable def collisionOperator (g : E → ℝ) (v : E) : ℝ :=
  ∫ w, ∫ ω : sphere (0 : E) 1, collisionKernel ((v, w), ω) *
    (g (scatter (ω : E) (v, w)).1 * g (scatter (ω : E) (v, w)).2 - g v * g w)
      ∂(volume : Measure E).toSphere

/-- The gain term `∫ w, ∫ ω, ((w − v)·ω)₊ g(v') g(w')` of the collision operator. -/
noncomputable def collisionGain (g : E → ℝ) (v : E) : ℝ :=
  ∫ w, ∫ ω : sphere (0 : E) 1, collisionKernel ((v, w), ω) *
    (g (scatter (ω : E) (v, w)).1 * g (scatter (ω : E) (v, w)).2) ∂(volume : Measure E).toSphere

/-- The loss term `∫ w, ∫ ω, ((w − v)·ω)₊ g(v) g(w)` of the collision operator. -/
noncomputable def collisionLoss (g : E → ℝ) (v : E) : ℝ :=
  ∫ w, ∫ ω : sphere (0 : E) 1, collisionKernel ((v, w), ω) * (g v * g w)
    ∂(volume : Measure E).toSphere

/-- The collision operator with the kernel written as a positive part. -/
theorem collisionOperator_def (g : E → ℝ) (v : E) :
    collisionOperator g v = ∫ w, ∫ ω : sphere (0 : E) 1, max ⟪w - v, (ω : E)⟫_ℝ 0 *
      (g (scatter (ω : E) (v, w)).1 * g (scatter (ω : E) (v, w)).2 - g v * g w)
        ∂(volume : Measure E).toSphere := by
  simp only [collisionOperator, collisionKernel_def]

/-- The gain term with the kernel written as a positive part. -/
theorem collisionGain_def (g : E → ℝ) (v : E) :
    collisionGain g v = ∫ w, ∫ ω : sphere (0 : E) 1, max ⟪w - v, (ω : E)⟫_ℝ 0 *
      (g (scatter (ω : E) (v, w)).1 * g (scatter (ω : E) (v, w)).2)
        ∂(volume : Measure E).toSphere := by
  simp only [collisionGain, collisionKernel_def]

/-- The loss term with the kernel written as a positive part. -/
theorem collisionLoss_def (g : E → ℝ) (v : E) :
    collisionLoss g v = ∫ w, ∫ ω : sphere (0 : E) 1, max ⟪w - v, (ω : E)⟫_ℝ 0 * (g v * g w)
      ∂(volume : Measure E).toSphere := by
  simp only [collisionLoss, collisionKernel_def]

/-- The collision operator vanishes at a profile whose product `g(v) g(w)` does not change in a
collision. -/
theorem collisionOperator_eq_zero_of_mul_scatter {g : E → ℝ}
    (h : ∀ ν : E, ‖ν‖ = 1 → ∀ p : E × E, g (scatter ν p).1 * g (scatter ν p).2 = g p.1 * g p.2) :
    collisionOperator g = 0 := by
  funext v
  simp [collisionOperator, h _ (norm_eq_of_mem_sphere _)]

/-- **Gaussian profiles are equilibria**: `Q(g, g) = 0` for `g(v) = c exp(−β ‖v − u‖² / 2)`, for all
real `c` and `β`. -/
theorem collisionOperator_gaussian (c β : ℝ) (u : E) :
    collisionOperator (fun v ↦ c * Real.exp (-β * ‖v - u‖ ^ 2 / 2)) = 0 :=
  collisionOperator_eq_zero_of_mul_scatter (mul_exp_neg_mul_norm_sub_sq_scatter_mul c β u)

/-- **Maxwellians are equilibria**: `Q(M, M) = 0`. -/
@[simp]
theorem collisionOperator_maxwellian (β : ℝ) (u : E) : collisionOperator (maxwellian β u) = 0 :=
  collisionOperator_eq_zero_of_mul_scatter (maxwellian_scatter_mul β u)

/-- The collision operator vanishes at a constant profile. -/
@[simp]
theorem collisionOperator_const (c : ℝ) : collisionOperator (fun _ : E ↦ c) = 0 :=
  collisionOperator_eq_zero_of_mul_scatter fun _ _ _ ↦ rfl

/-- The collision operator vanishes at the zero profile. -/
@[simp]
theorem collisionOperator_zero : collisionOperator (0 : E → ℝ) = 0 :=
  collisionOperator_const 0

/-- The collision operator is homogeneous of degree two: `Q(c g, c g) = c² Q(g, g)`. -/
theorem collisionOperator_smul (c : ℝ) (g : E → ℝ) :
    collisionOperator (c • g) = c ^ 2 • collisionOperator g := by
  funext v
  simp only [collisionOperator, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr! 4
  ring

/-- The gain is nonnegative for a nonnegative profile. -/
theorem collisionGain_nonneg {g : E → ℝ} (hg : 0 ≤ g) (v : E) : 0 ≤ collisionGain g v := by
  rw [collisionGain]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (collisionKernel_nonneg _) (mul_nonneg (hg _) (hg _))

/-- The loss is nonnegative for a nonnegative profile. -/
theorem collisionLoss_nonneg {g : E → ℝ} (hg : 0 ≤ g) (v : E) : 0 ≤ collisionLoss g v := by
  rw [collisionLoss]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (collisionKernel_nonneg _) (mul_nonneg (hg _) (hg _))

/-- For a unit normal, conservation of energy gives the Gaussian bound for the product at the
scattered velocities. -/
theorem abs_mul_scatter_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : F → ℝ}
    {C β : ℝ} (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) {ν : F} (hν : ‖ν‖ = 1)
    (p : F × F) :
    |g (scatter ν p).1 * g (scatter ν p).2| ≤
      C ^ 2 * (Real.exp (-β * ‖p.1‖ ^ 2 / 2) * Real.exp (-β * ‖p.2‖ ^ 2 / 2)) := by
  refine (abs_mul_le_mul_exp_neg_mul_sq_norm_div_two hg _ _).trans_eq ?_
  simpa only [one_mul, sub_zero] using
    congrArg (fun x : ℝ ↦ C ^ 2 * x) (mul_exp_neg_mul_norm_sub_sq_scatter_mul 1 β 0 ν hν p)

private theorem collisionKernel_mul_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {v w : F} {ω : sphere (0 : F) 1} {C β a : ℝ}
    (ha : |a| ≤ C ^ 2 * (Real.exp (-β * ‖v‖ ^ 2 / 2) * Real.exp (-β * ‖w‖ ^ 2 / 2))) :
    ‖collisionKernel ((v, w), ω) * a‖ ≤ C ^ 2 * ((1 + ‖v‖) * Real.exp (-β * ‖v‖ ^ 2 / 2)) *
      ((1 + ‖w‖) * Real.exp (-β * ‖w‖ ^ 2 / 2)) := by
  have hk : collisionKernel ((v, w), ω) ≤ (1 + ‖v‖) * (1 + ‖w‖) :=
    (collisionKernel_le _).trans (by simpa only [pow_one] using norm_sub_le_one_add_norm_mul v w)
  rw [norm_mul, Real.norm_of_nonneg (collisionKernel_nonneg _), Real.norm_eq_abs]
  exact (mul_le_mul hk ha (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The integrand of the gain is dominated by a product of a function of `v` and a function of
`w`. -/
theorem norm_collisionKernel_mul_scatter_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {g : F → ℝ} {C β : ℝ}
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) (v w : F) (ω : sphere (0 : F) 1) :
    ‖collisionKernel ((v, w), ω) * (g (scatter (ω : F) (v, w)).1 * g (scatter (ω : F) (v, w)).2)‖ ≤
      C ^ 2 * ((1 + ‖v‖) * Real.exp (-β * ‖v‖ ^ 2 / 2)) *
        ((1 + ‖w‖) * Real.exp (-β * ‖w‖ ^ 2 / 2)) :=
  collisionKernel_mul_le (abs_mul_scatter_le hg (norm_eq_of_mem_sphere ω) (v, w))

/-- The integrand of the loss is dominated by a product of a function of `v` and a function of
`w`. -/
theorem norm_collisionKernel_mul_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {g : F → ℝ} {C β : ℝ}
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) (v w : F) (ω : sphere (0 : F) 1) :
    ‖collisionKernel ((v, w), ω) * (g v * g w)‖ ≤
      C ^ 2 * ((1 + ‖v‖) * Real.exp (-β * ‖v‖ ^ 2 / 2)) *
        ((1 + ‖w‖) * Real.exp (-β * ‖w‖ ^ 2 / 2)) :=
  collisionKernel_mul_le (abs_mul_le_mul_exp_neg_mul_sq_norm_div_two hg v w)

end Definitions

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- The kernels `((w − v)·ω)₊` and `((v − w)·ω)₊` give the same collision operator, since `ω` and
`−ω` scatter in the same way. The first kernel is the one of Bodineau, Gallagher, Saint-Raymond and
Simonella (arXiv:2008.10403, (1.2.2)), the second one that of Deng, Hani and Ma (arXiv:2408.07818,
(1.13)). Only the surface measure has to be invariant under `ω ↦ −ω`. -/
theorem collisionOperator_eq_integral_max_inner_sub [BorelSpace E]
    [(volume : Measure E).toSphere.IsNegInvariant] (g : E → ℝ) (v : E) :
    collisionOperator g v = ∫ w, ∫ ω : sphere (0 : E) 1, max ⟪v - w, (ω : E)⟫_ℝ 0 *
      (g (scatter (ω : E) (v, w)).1 * g (scatter (ω : E) (v, w)).2 - g v * g w)
        ∂(volume : Measure E).toSphere := by
  rw [collisionOperator_def]
  congr! 2 with w
  rw [← (Measure.measurePreserving_neg (volume : Measure E).toSphere).integral_comp
    measurableEmbedding_neg]
  simp only [coe_neg_sphere, scatter_neg, inner_neg_right, ← inner_neg_left, neg_sub]

/-- The collision operator is the gain minus the loss at every `v` at which the integrands of the
gain and of the loss are integrable in `(w, ω)`. -/
theorem collisionOperator_eq_gain_sub_loss_of_integrable [SFinite (volume : Measure E)]
    {g : E → ℝ} {v : E}
    (h₁ : Integrable (fun p : E × sphere (0 : E) 1 ↦ collisionKernel ((v, p.1), p.2) *
      (g (scatter (p.2 : E) (v, p.1)).1 * g (scatter (p.2 : E) (v, p.1)).2))
      (volume.prod (volume : Measure E).toSphere))
    (h₂ : Integrable (fun p : E × sphere (0 : E) 1 ↦ collisionKernel ((v, p.1), p.2) *
      (g v * g p.1)) (volume.prod (volume : Measure E).toSphere)) :
    collisionOperator g v = collisionGain g v - collisionLoss g v := by
  simpa only [collisionOperator, collisionGain, collisionLoss, ← mul_sub] using
    integral_integral_sub h₁ h₂

variable [SecondCountableTopology E] [BorelSpace E] [SFinite (volume : Measure E)]

/-- The collision operator of a measurable family of profiles, for instance profiles that depend on
time and position, is jointly measurable in the parameter and the velocity. -/
theorem measurable_collisionOperator_uncurry {X : Type*} [MeasurableSpace X] {g : X × E → ℝ}
    (hg : Measurable g) :
    Measurable fun p : X × E ↦ collisionOperator (fun u ↦ g (p.1, u)) p.2 := by
  have h : Measurable fun q : ((X × E) × E) × sphere (0 : E) 1 ↦
      collisionKernel ((q.1.1.2, q.1.2), q.2) *
        (g (q.1.1.1, (scatter (q.2 : E) (q.1.1.2, q.1.2)).1) *
          g (q.1.1.1, (scatter (q.2 : E) (q.1.1.2, q.1.2)).2) -
            g (q.1.1.1, q.1.1.2) * g (q.1.1.1, q.1.2)) := by
    have hs : Measurable fun q : ((X × E) × E) × sphere (0 : E) 1 ↦
        scatter (q.2 : E) (q.1.1.2, q.1.2) :=
      continuous_scatter_uncurry.measurable.comp
        (by fun_prop : Measurable fun q : ((X × E) × E) × sphere (0 : E) 1 ↦
          ((q.2 : E), (q.1.1.2, q.1.2)))
    fun_prop
  simp only [collisionOperator]
  exact h.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable

/-- The collision operator of a measurable profile is measurable. -/
@[fun_prop]
theorem _root_.Measurable.collisionOperator {g : E → ℝ} (hg : Measurable g) :
    Measurable (collisionOperator g) := by
  simpa only [Function.comp_def, id_eq] using
    (measurable_collisionOperator_uncurry (X := Unit) (hg.comp measurable_snd)).comp
      ((measurable_const (a := ())).prodMk measurable_id)

end General

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]
  [SecondCountableTopology E] [BorelSpace E] [(volume : Measure E).HasTemperateGrowth]
variable {g : E → ℝ} {C β : ℝ}

/-- A measurable function with the Gaussian bound of the gain and the loss is integrable when
multiplied by the collision kernel. -/
private theorem integrable_collisionKernel_mul_of_le (hβ : 0 < β) (v : E)
    {f : E × sphere (0 : E) 1 → ℝ} (hf : Measurable f)
    (h : ∀ p, |f p| ≤ C ^ 2 * (Real.exp (-β * ‖v‖ ^ 2 / 2) * Real.exp (-β * ‖p.1‖ ^ 2 / 2))) :
    Integrable (fun p : E × sphere (0 : E) 1 ↦ collisionKernel ((v, p.1), p.2) * f p)
      (volume.prod (volume : Measure E).toSphere) := by
  have hd :=
    (volume : Measure E).integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm_div_two hβ 1
  simp only [pow_one] at hd
  exact ((hd.comp_fst (volume : Measure E).toSphere).const_mul _).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable
    (.of_forall fun p ↦ collisionKernel_mul_le (h p))

/-- **Absolute convergence of the gain.** For a measurable profile with a Gaussian bound (`β > 0`),
the integrand of the gain at `v` is integrable in `(w, ω)`. -/
theorem integrable_collisionKernel_mul_scatter (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) (v : E) :
    Integrable (fun p : E × sphere (0 : E) 1 ↦ collisionKernel ((v, p.1), p.2) *
      (g (scatter (p.2 : E) (v, p.1)).1 * g (scatter (p.2 : E) (v, p.1)).2))
      (volume.prod (volume : Measure E).toSphere) :=
  integrable_collisionKernel_mul_of_le hβ v (by fun_prop) fun p ↦
    abs_mul_scatter_le hg (norm_eq_of_mem_sphere p.2) (v, p.1)

/-- **Absolute convergence of the loss.** For a measurable profile with a Gaussian bound (`β > 0`),
the integrand of the loss at `v` is integrable in `(w, ω)`. -/
theorem integrable_collisionKernel_mul (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) (v : E) :
    Integrable (fun p : E × sphere (0 : E) 1 ↦ collisionKernel ((v, p.1), p.2) * (g v * g p.1))
      (volume.prod (volume : Measure E).toSphere) :=
  integrable_collisionKernel_mul_of_le hβ v (by fun_prop) fun p ↦
    abs_mul_le_mul_exp_neg_mul_sq_norm_div_two hg v p.1

/-- The collision operator is the gain minus the loss, for a measurable profile with a Gaussian
bound (`β > 0`). -/
theorem collisionOperator_eq_gain_sub_loss (hβ : 0 < β) (hgm : Measurable g)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) (v : E) :
    collisionOperator g v = collisionGain g v - collisionLoss g v :=
  have := Measure.HasTemperateGrowth.sigmaFinite (volume : Measure E)
  collisionOperator_eq_gain_sub_loss_of_integrable
    (integrable_collisionKernel_mul_scatter hβ hgm hg v)
    (integrable_collisionKernel_mul hβ hgm hg v)

omit [SecondCountableTopology E] in
/-- **Gaussian bound for the collision operator.** If `|g v| ≤ C exp(−β ‖v‖² / 2)` with
`β > 0`, then `|Q(g, g)(v)| ≤ C' (1 + ‖v‖) exp(−β ‖v‖² / 2)` with an explicit constant `C'` that
depends only on `C`, `β`, the space and its measure `volume` (which also normalizes the surface
measure `volume.toSphere`). No measurability is needed. -/
theorem abs_collisionOperator_le (hβ : 0 < β)
    (hg : ∀ v, |g v| ≤ C * Real.exp (-β * ‖v‖ ^ 2 / 2)) (v : E) :
    |collisionOperator g v| ≤ 2 * C ^ 2 * (volume : Measure E).toSphere.real Set.univ *
      (∫ w : E, (1 + ‖w‖) * Real.exp (-β * ‖w‖ ^ 2 / 2)) *
        ((1 + ‖v‖) * Real.exp (-β * ‖v‖ ^ 2 / 2)) := by
  have hd :=
    (volume : Measure E).integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm_div_two hβ 1
  simp only [pow_one] at hd
  rw [collisionOperator, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hd.const_mul (2 * (C ^ 2 * ((1 + ‖v‖) *
    Real.exp (-β * ‖v‖ ^ 2 / 2))) * (volume : Measure E).toSphere.real Set.univ))
      (.of_forall fun w ↦ ?_)).trans_eq ?_
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun ω ↦ ?_)).trans_eq
      (mul_right_comm _ _ _)
    rw [mul_sub, two_mul, add_mul]
    exact (norm_sub_le _ _).trans <| add_le_add
      (norm_collisionKernel_mul_scatter_le hg v w ω) (norm_collisionKernel_mul_le hg v w ω)
  · rw [integral_const_mul]
    ring

end Gaussian

/-- **The loss term.** For the canonical volume of a real inner product space of dimension `d`, the
loss at `v` is `g(v) ω_{d−1} ∫ ‖w − v‖ g(w) dw`, where `ω_{d−1}` is the volume of the unit ball of
`ℝ^{d−1}`. This is an identity of Bochner integrals: where an integrand is not integrable, its
integral is `0`. -/
theorem collisionLoss_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (g : E → ℝ) (v : E) :
    collisionLoss g v = g v *
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))).real (ball 0 1) *
        ∫ w, ‖w - v‖ * g w) := by
  simp only [collisionLoss_def, integral_mul_const, integral_positive_inner_volume_toSphere,
    ← integral_const_mul]
  congr! 2
  ring

/-- **The loss term in `ℝ^d`**: `collisionLoss_eq` in Euclidean coordinates. -/
theorem collisionLoss_euclideanSpace {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    collisionLoss g v = g v * ((volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).real (ball 0 1) *
      ∫ w, ‖w - v‖ * g w) := by
  rw [collisionLoss_eq, finrank_euclideanSpace_fin]

end TauCeti.HardSphere
