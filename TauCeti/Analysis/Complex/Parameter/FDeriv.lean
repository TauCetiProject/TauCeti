/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Calculus.FDeriv.LieDeriv
import TauCeti.Analysis.Complex.Parameter.IteratedDeriv
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate

/-!
# Derivatives of holomorphic maps along vector fields

Let `g : E → F` be a holomorphic map on an open subset of a complex normed space `E`, possibly of
infinite dimension, with values in a complex normed space.

## Main results

* `TauCeti.norm_fderiv_le_div_of_forall_mem_ball_norm_le`: **Cauchy's estimate**
  `‖fderiv ℂ g c‖ ≤ C / r` if `‖g‖ ≤ C` on the ball of radius `r` about `c`. The Schwarz lemma
  (`Complex.norm_fderiv_le_div_of_mapsTo_ball`) bounds the derivative by the oscillation
  `sup ‖g - g c‖ / r` instead, which gives `2 * C / r` under the present hypothesis.
* `DifferentiableOn.lieDeriv`: the Lie derivative `y ↦ g' y (u y)` of `g` along a holomorphic vector
  field `u` is holomorphic, if `F` is complete.

Both follow from the case of one complex variable, on the lines `z ↦ y + z • v`.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **Cauchy's estimate for the Fréchet derivative.** If `g` is complex differentiable on the ball
of radius `r > 0` about `c` and bounded by `C` there, then `‖fderiv ℂ g c‖ ≤ C / r`. -/
theorem norm_fderiv_le_div_of_forall_mem_ball_norm_le {g : E → F} {c : E} {r C : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (hC : ∀ y ∈ ball c r, ‖g y‖ ≤ C) :
    ‖fderiv ℂ g c‖ ≤ C / r := by
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC c (mem_ball_self hr))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- Cauchy's estimate on the disc of radius `r / ‖v‖` of the complex line through `c` along `v`.
  have hmaps : MapsTo (fun z : ℂ ↦ c + z • v) (ball 0 (r / ‖v‖)) (ball c r) := fun z hz ↦ by
    rw [mem_ball_zero_iff, lt_div_iff₀ hv'] at hz
    simpa [norm_smul] using hz
  have hline : HasDerivAt (fun z : ℂ ↦ c + z • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add c
  -- The values are taken in the completion of `F`, where Cauchy's integral formula holds.
  let ι : F →L[ℂ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have hι (w : F) : ‖ι w‖ = ‖w‖ := UniformSpace.Completion.norm_coe w
  have hderiv : HasDerivAt (fun z : ℂ ↦ ι (g (c + z • v))) (ι (fderiv ℂ g c v)) 0 := by
    refine ι.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (HasFDerivAt.comp_hasDerivAt (0 : ℂ) ?_ hline)
    simpa using (hg.differentiableAt (ball_mem_nhds c hr)).hasFDerivAt
  have hdiff := ι.differentiable.comp_differentiableOn (hg.comp (by fun_prop) hmaps)
  have h := hdiff.norm_iteratedDeriv_le_of_forall_mem_ball_norm_le
    (div_pos hr hv') (fun z hz ↦ (hι _).trans_le (hC _ (hmaps hz))) 1
  rw [iteratedDeriv_one] at h
  replace h := hderiv.deriv ▸ h
  rw [hι] at h
  refine h.trans_eq ?_
  simp [field]

/-- The derivative `y ↦ g' y (u y)` of a holomorphic map `g` along a holomorphic vector field `u` is
holomorphic, for `g` with values in a Banach space. The domain may be infinite dimensional. -/
theorem _root_.DifferentiableOn.lieDeriv [CompleteSpace F] {g : E → F} {u : E → E} {U : Set E}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (hu : DifferentiableOn ℂ u U) :
    DifferentiableOn ℂ (lieDeriv ℂ g u) U := by
  intro y₀ hy₀
  -- Near `y₀` and for `z` in a disc, `g (y + z • u y)` is bounded and holomorphic in `y` and `z`.
  have hcont : ContinuousAt (fun p : ℂ × E ↦ p.2 + p.1 • u p.2) (0, y₀) := by
    have := (hu.continuousOn.continuousAt (hU.mem_nhds hy₀)).comp
      (f := fun p : ℂ × E ↦ p.2) (x := (0, y₀)) continuousAt_snd
    exact continuousAt_snd.add (continuousAt_fst.smul this)
  have hgood : ∀ᶠ x in 𝓝 y₀, x ∈ U ∧ ‖g x‖ ≤ ‖g y₀‖ + 1 :=
    (hU.eventually_mem hy₀).and <|
      (hg.continuousOn.continuousAt (hU.mem_nhds hy₀)).norm.eventually_le_const (by simp)
  have hev : ∀ᶠ p : ℂ × E in 𝓝 0 ×ˢ 𝓝 y₀,
      p.2 ∈ U ∧ p.2 + p.1 • u p.2 ∈ U ∧ ‖g (p.2 + p.1 • u p.2)‖ ≤ ‖g y₀‖ + 1 := by
    rw [← nhds_prod_eq]
    exact (continuousAt_snd.eventually (hU.eventually_mem hy₀)).and
      (hcont.eventually (p := fun x ↦ x ∈ U ∧ ‖g x‖ ≤ ‖g y₀‖ + 1)
        (by simpa only [zero_smul, add_zero] using hgood))
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hev
  obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff_ball.1 hP
  obtain ⟨V, hVQ, hVo, hyV⟩ := _root_.eventually_nhds_iff.1 hQ
  have key := differentiableOn_iteratedDeriv_of_eventually_norm_le (Φ := fun z y ↦ g (y + z • u y))
    hVo hr
    (fun y hy ↦ hg.comp (by fun_prop) fun z hz ↦ (hPQ (hrP z hz) (hVQ y hy)).2.1)
    (fun z hz ↦ hg.comp (differentiableOn_id.add
      ((hu.mono fun y hy ↦ (hPQ (hrP z hz) (hVQ y hy)).1).const_smul z))
      fun y hy ↦ (hPQ (hrP z hz) (hVQ y hy)).2.1)
    (fun y₁ hy₁ ↦ ⟨‖g y₀‖ + 1, (hVo.eventually_mem hy₁).mono fun y hy z hz ↦
      (hPQ (hrP z hz) (hVQ y hy)).2.2⟩) 1
  refine ((key.congr fun y hy ↦ ?_).differentiableAt (hVo.mem_nhds hyV)).differentiableWithinAt
  have hyU : y ∈ U := (hPQ (hrP 0 (mem_ball_self hr)) (hVQ y hy)).1
  have hline : HasDerivAt (fun z : ℂ ↦ y + z • u y) (u y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (u y)).const_add y
  rw [iteratedDeriv_one, lieDeriv_apply]
  refine (HasFDerivAt.comp_hasDerivAt (0 : ℂ) ?_ hline).deriv.symm
  simpa using (hg.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt

end TauCeti
