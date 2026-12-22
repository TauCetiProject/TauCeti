/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.IntegrableSecondDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.Deriv.Norm.Sq

/-!
# Unit-speed planar arcs with integrable signed curvature

Let `γ` be a planar curve, continuous on `[a, b]` and twice differentiable with unit speed in
`(a, b)`. Its signed curvature is `k = Im (γ'' · conj γ')`, and `γ'' = i k γ'`: the acceleration
is orthogonal to the velocity. If `k` is interval integrable on `[a, b]`, so is `γ''`, and `γ'`
extends continuously to `[a, b]`. Hence `γ` is the restriction to `[a, b]` of a `C¹` curve on
the line with unit tangents on `[a, b]`. The curvature may be unbounded near the endpoints.

## Main results

* `DifferentiableAt.re_deriv_mul_conj_eq_zero_of_eventually_norm_eq_one`: a locally unit-norm
  complex-valued function is orthogonal to its derivative.
* `DifferentiableAt.norm_deriv_eq_abs_im_of_eventually_norm_eq_one`: the derivative norm is the
  absolute value of the imaginary part of its product with the conjugated function value.
* `DifferentiableOn.intervalIntegrable_deriv_deriv_of_norm_deriv_eq_one`: `γ''` is interval
  integrable if `k` is.
* `ContinuousOn.exists_contDiff_one_eqOn_Icc_of_norm_deriv_eq_one`: the `C¹` extension.
-/

public section

open Set MeasureTheory
open scoped ComplexConjugate Topology

variable {a b t : ℝ} {γ : ℝ → ℂ}

/-- A differentiable complex-valued function of locally unit norm is orthogonal to its
derivative. -/
theorem DifferentiableAt.re_deriv_mul_conj_eq_zero_of_eventually_norm_eq_one
    {v : ℝ → ℂ} (hd : DifferentiableAt ℝ v t) (hunit : ∀ᶠ s in 𝓝 t, ‖v s‖ = 1) :
    (deriv v t * conj (v t)).re = 0 := by
  have h := hd.inner_deriv_eq_zero_of_eventually_norm_eq hunit
  rw [real_inner_comm, Complex.inner] at h
  exact h

/-- For a differentiable complex-valued function of locally unit norm, the derivative norm equals
the absolute value of the imaginary part of the derivative times the conjugated function value. -/
theorem DifferentiableAt.norm_deriv_eq_abs_im_of_eventually_norm_eq_one
    {v : ℝ → ℂ} (hd : DifferentiableAt ℝ v t) (hunit : ∀ᶠ s in 𝓝 t, ‖v s‖ = 1) :
    ‖deriv v t‖ = |(deriv v t * conj (v t)).im| := by
  rw [Complex.abs_im_eq_norm.2 (hd.re_deriv_mul_conj_eq_zero_of_eventually_norm_eq_one hunit),
    norm_mul,
    RCLike.norm_conj, hunit.self_of_nhds, mul_one]

/-- The second derivative of a planar curve of unit speed with interval-integrable signed
curvature is interval integrable. -/
theorem DifferentiableOn.intervalIntegrable_deriv_deriv_of_norm_deriv_eq_one
    (hd : DifferentiableOn ℝ (deriv γ) (Ioo a b)) (hab : a ≤ b)
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hk : IntervalIntegrable (fun t ↦ (deriv (deriv γ) t * conj (deriv γ t)).im) volume a b) :
    IntervalIntegrable (deriv (deriv γ)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hk ⊢
  refine Integrable.mono' (Integrable.abs hk) (aestronglyMeasurable_deriv (deriv γ) _) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs ↦ ?_)
  have hmem := isOpen_Ioo.mem_nhds hs
  exact ((hd.differentiableAt hmem).norm_deriv_eq_abs_im_of_eventually_norm_eq_one
    (Filter.eventually_of_mem hmem hunit)).le

/-- A planar arc, continuous on `[a, b]` with differentiable unit velocity in `(a, b)` and
interval-integrable signed curvature, agrees on `[a, b]` with a `C¹` curve on the line whose
tangents on `[a, b]` are unit vectors. -/
theorem ContinuousOn.exists_contDiff_one_eqOn_Icc_of_norm_deriv_eq_one
    (hc : ContinuousOn γ (Icc a b)) (hd : DifferentiableOn ℝ (deriv γ) (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hk : IntervalIntegrable (fun t ↦ (deriv (deriv γ) t * conj (deriv γ t)).im) volume a b) :
    ∃ G : ℝ → ℂ, ContDiff ℝ 1 G ∧ EqOn G γ (Icc a b) ∧ ∀ t ∈ Icc a b, ‖deriv G t‖ = 1 := by
  rcases lt_or_ge a b with hab | hba
  swap
  · refine ⟨fun t : ℝ ↦ γ a + (t - a : ℝ), ?_, ?_, ?_⟩
    · exact contDiff_const.add (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))
    · intro t ht
      obtain rfl : t = a := le_antisymm (ht.2.trans hba) ht.1
      simp
    · intro t _
      have hG' : HasDerivAt (fun t : ℝ ↦ γ a + (t - a : ℝ)) (1 : ℂ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.sub_const (a : ℂ)).const_add (γ a)
      rw [hG'.deriv, norm_one]
  have hf : DifferentiableOn ℝ γ (Ioo a b) := fun s hs ↦
    (differentiableAt_of_deriv_ne_zero
      (norm_ne_zero_iff.mp ((hunit s hs).trans_ne one_ne_zero))).differentiableWithinAt
  obtain ⟨G, hG, hGγ⟩ := hc.exists_contDiff_one_eqOn_Icc_of_intervalIntegrable_deriv_deriv hf hd
    (hd.intervalIntegrable_deriv_deriv_of_norm_deriv_eq_one hab.le hunit hk)
  refine ⟨G, hG, hGγ, fun t ht ↦ ?_⟩
  have hcont : Continuous fun s ↦ ‖deriv G s‖ := (hG.continuous_deriv le_rfl).norm
  have hIoo : EqOn (fun s ↦ ‖deriv G s‖) (fun _ ↦ (1 : ℝ)) (Ioo a b) := fun s hs ↦ by
    simp only [(hGγ.mono Ioo_subset_Icc_self).deriv isOpen_Ioo hs, hunit s hs]
  exact hIoo.closure hcont continuous_const (by rwa [closure_Ioo hab.ne])
