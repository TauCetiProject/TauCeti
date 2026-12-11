/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Second variation of quadratic actions

For smooth families of positions and velocities, the second derivative of a
quadratic action is the integral of the second derivative of its density.
The pointwise formula separates variation of the quadratic form, variation
of the velocity, and acceleration. The formula is nonnegative along a
family through a local minimizer of the action.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 6.14.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative of a symmetric quadratic density along a twice differentiable family
of forms, velocities and potentials, with the mixed and acceleration terms displayed. -/
theorem hasDerivAt_deriv_quadraticDensity {A : ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    {w : ℝ → E} {P : ℝ → ℝ} {r : ℝ}
    (hA : ContDiffAt ℝ 2 A r) (hw : ContDiffAt ℝ 2 w r) (hP : ContDiffAt ℝ 2 P r)
    (hsym : ∀ᶠ s in 𝓝 r, ∀ u v, A s u v = A s v u) :
    HasDerivAt (deriv fun s ↦ A s (w s) (w s) / 2 + P s)
      (deriv (deriv A) r (w r) (w r) / 2 + 2 * deriv A r (w r) (deriv w r) +
        A r (deriv w r) (deriv w r) + A r (w r) (deriv (deriv w) r) +
        deriv (deriv P) r) r := by
  have hsym' (u v : E) : deriv A r u v = deriv A r v u := by
    simpa only [deriv] using fderiv_apply_apply_comm (hsym.mono fun _ h ↦ h u v) (1 : ℝ)
  have hfirst : deriv (fun s ↦ A s (w s) (w s) / 2 + P s) =ᶠ[𝓝 r]
      fun s ↦ deriv A s (w s) (w s) / 2 + A s (w s) (deriv w s) + deriv P s := by
    filter_upwards [hA.eventually (by simp), hw.eventually (by simp),
      hP.eventually (by simp), hsym] with s hAs hws hPs hs
    have hA₁ := (hAs.differentiableAt (by norm_num)).hasDerivAt
    have hw₁ := (hws.differentiableAt (by norm_num)).hasDerivAt
    have hP₁ := (hPs.differentiableAt (by norm_num)).hasDerivAt
    calc
      _ = _ := ((hA₁.clm_apply_self hw₁ (hs _ _)).div_const 2 |>.add hP₁).deriv
      _ = _ := by
        simp only [two_nsmul]
        ring
  have hA₁ := (hA.differentiableAt (by norm_num)).hasDerivAt
  have hw₁ := (hw.differentiableAt (by norm_num)).hasDerivAt
  have hA₂ := ((hA.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hw₂ := ((hw.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hP₂ := ((hP.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  refine (((((hA₂.clm_apply hw₁).clm_apply hw₁).div_const 2).add
    ((hA₁.clm_apply hw₁).clm_apply hw₂)).add hP₂).congr_of_eventuallyEq hfirst |>.congr_deriv ?_
  simp only [add_apply, hsym' (deriv w r) (w r)]
  ring

/-- In a jointly `C²` variation of a quadratic action, the integral of the pointwise
second variation is the derivative of the first derivative of the action. -/
theorem hasDerivAt_deriv_quadraticAction
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ}
    {q w : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} {a b r : ℝ}
    (hU : IsOpen U) (hsub : {r} ×ˢ uIcc a b ⊆ U)
    (hG : ContDiffOn ℝ 2 (fun p ↦ G (p.2, q p)) U)
    (hw : ContDiffOn ℝ 2 w U) (hV : ContDiffOn ℝ 2 (fun p ↦ V (p.2, q p)) U) :
    IntervalIntegrable (fun t ↦ deriv (deriv fun s ↦
      G (t, q (s, t)) (w (s, t)) (w (s, t)) / 2 + V (t, q (s, t))) r) volume a b ∧
    HasDerivAt (deriv fun s ↦ quadraticAction G V (fun t ↦ q (s, t)) (fun t ↦ w (s, t)) a b)
      (∫ t in a..b, deriv (deriv fun s ↦
        G (t, q (s, t)) (w (s, t)) (w (s, t)) / 2 + V (t, q (s, t))) r) r := by
  have hD := (((hG.clm_apply hw).clm_apply hw).div_const (2 : ℝ)).add hV
  simpa only [quadraticAction_def] using hasDerivAt_deriv_intervalIntegral_of_contDiffOn hU hD hsub

/-- The expanded second-variation density for a symmetric, parameter-dependent quadratic
form and potential. The parameter derivatives are taken along the given variation. -/
def quadraticSecondVariationDensity (A : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (w : ℝ → E) (P : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv A) r (w r) (w r) / 2 + 2 * deriv A r (w r) (deriv w r) +
    A r (deriv w r) (deriv w r) + A r (w r) (deriv (deriv w) r) +
    deriv (deriv P) r

/-- The second-variation density in terms of derivatives of the coefficient, velocity and
potential along the variation. -/
theorem quadraticSecondVariationDensity_def (A : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (w : ℝ → E) (P : ℝ → ℝ) (r : ℝ) :
    quadraticSecondVariationDensity A w P r =
      deriv (deriv A) r (w r) (w r) / 2 + 2 * deriv A r (w r) (deriv w r) +
        A r (deriv w r) (deriv w r) + A r (w r) (deriv (deriv w) r) +
        deriv (deriv P) r := by
  rfl

/-- Along a smooth family with symmetric coefficients, the expanded density gives the actual
second variation of the action, including the acceleration term. -/
theorem hasDerivAt_deriv_quadraticAction_of_symmetric
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ}
    {q w : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} {a b r : ℝ}
    (hU : IsOpen U) (hsub : {r} ×ˢ uIcc a b ⊆ U)
    (hG : ContDiffOn ℝ 2 (fun p ↦ G (p.2, q p)) U)
    (hw : ContDiffOn ℝ 2 w U) (hV : ContDiffOn ℝ 2 (fun p ↦ V (p.2, q p)) U)
    (hsym : ∀ p ∈ U, ∀ u v, G (p.2, q p) u v = G (p.2, q p) v u) :
    IntervalIntegrable (fun t ↦ quadraticSecondVariationDensity
      (fun s ↦ G (t, q (s, t))) (fun s ↦ w (s, t)) (fun s ↦ V (t, q (s, t))) r)
      volume a b ∧
    HasDerivAt (deriv fun s ↦ quadraticAction G V (fun t ↦ q (s, t)) (fun t ↦ w (s, t)) a b)
      (∫ t in a..b, quadraticSecondVariationDensity
        (fun s ↦ G (t, q (s, t))) (fun s ↦ w (s, t)) (fun s ↦ V (t, q (s, t))) r) r := by
  have heq : EqOn (fun t ↦ deriv (deriv fun s ↦
      G (t, q (s, t)) (w (s, t)) (w (s, t)) / 2 + V (t, q (s, t))) r)
      (fun t ↦ quadraticSecondVariationDensity
        (fun s ↦ G (t, q (s, t))) (fun s ↦ w (s, t)) (fun s ↦ V (t, q (s, t))) r)
      (uIcc a b) := by
    intro t ht
    have hrt : (r, t) ∈ U := hsub ⟨mem_singleton r, ht⟩
    have hs : ContDiffAt ℝ 2 (fun s : ℝ ↦ (s, t)) r := (contDiff_prodMk_left t).contDiffAt
    have hA := ((hG (r, t) hrt).contDiffAt (hU.mem_nhds hrt)).comp r hs
    have hw' := ((hw (r, t) hrt).contDiffAt (hU.mem_nhds hrt)).comp r hs
    have hP := ((hV (r, t) hrt).contDiffAt (hU.mem_nhds hrt)).comp r hs
    have hsym' : ∀ᶠ s in 𝓝 r, ∀ u v, G (t, q (s, t)) u v = G (t, q (s, t)) v u := by
      filter_upwards [hs.continuousAt.preimage_mem_nhds (hU.mem_nhds hrt)] with s h
      exact hsym (s, t) h
    dsimp only
    rw [quadraticSecondVariationDensity_def]
    exact (hasDerivAt_deriv_quadraticDensity hA hw' hP hsym').deriv
  obtain ⟨hint, hd⟩ := hasDerivAt_deriv_quadraticAction hU hsub hG hw hV
  exact ⟨hint.congr_uIoo fun t ht ↦ heq (uIoo_subset_uIcc_self ht),
    hd.congr_deriv (intervalIntegral.integral_congr heq)⟩

/-- Nonnegativity of the expanded second variation along a family through a local minimizer
of the quadratic action. -/
theorem integral_quadraticSecondVariationDensity_nonneg
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ}
    {q w : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} {a b r : ℝ}
    (hU : IsOpen U) (hsub : {r} ×ˢ uIcc a b ⊆ U)
    (hG : ContDiffOn ℝ 2 (fun p ↦ G (p.2, q p)) U)
    (hw : ContDiffOn ℝ 2 w U) (hV : ContDiffOn ℝ 2 (fun p ↦ V (p.2, q p)) U)
    (hsym : ∀ p ∈ U, ∀ u v, G (p.2, q p) u v = G (p.2, q p) v u)
    (hmin : IsLocalMin
      (fun s ↦ quadraticAction G V (fun t ↦ q (s, t)) (fun t ↦ w (s, t)) a b) r) :
    0 ≤ ∫ t in a..b, quadraticSecondVariationDensity
      (fun s ↦ G (t, q (s, t))) (fun s ↦ w (s, t)) (fun s ↦ V (t, q (s, t))) r := by
  have hD := (((hG.clm_apply hw).clm_apply hw).div_const (2 : ℝ)).add hV
  have hc : ContinuousAt
      (fun s ↦ quadraticAction G V (fun t ↦ q (s, t)) (fun t ↦ w (s, t)) a b) r := by
    simpa only [quadraticAction_def] using
      (hasDerivAt_intervalIntegral_of_contDiffOn hU (hD.of_le (by norm_num)) hsub).2.continuousAt
  rw [← (hasDerivAt_deriv_quadraticAction_of_symmetric hU hsub hG hw hV hsym).2.deriv]
  exact deriv_deriv_nonneg_of_isLocalMin hc hmin

end TauCeti
