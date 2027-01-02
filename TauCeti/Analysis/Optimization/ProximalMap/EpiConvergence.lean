/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.ProximalMap.Basic
public import TauCeti.Topology.Semicontinuity.EpiConvergence
import Mathlib.Analysis.Convex.Mul
import TauCeti.Analysis.Convex.EpigraphOperations
import TauCeti.Analysis.Convex.GammaConvergence
import TauCeti.Topology.Instances.EReal

/-!
# Proximal maps under epi-convergence

Epi-convergence of closed proper convex functions `F n` on a finite-dimensional inner product space
gives convergence of their proximal points, of the values of the functions at them, and of the
Moreau–Yosida approximations (Moreau envelopes), also along converging base points `z n → z₀`: the
convex functions `u ↦ F n u + ‖u - z n‖² / (2η)` Γ-converge to a function whose only minimizer is
the proximal point of the limit, and almost minimizers of quasiconvex functions converge to a strict
minimizer of the Γ-limit
(`TauCeti.TendstoGamma.tendsto_of_limsup_le`).

## Main results

* `TauCeti.EpiTendsto.tendsto_prox`: proximal points converge under epi-convergence.
* `TauCeti.EpiTendsto.tendsto_moreauYosida`: so do the Moreau–Yosida approximations.
* `TauCeti.EpiTendsto.tendsto_apply_prox`: so do the values at the proximal points.
* `TauCeti.tendsto_moreauYosida_iff_tendsto_apply_prox`: when the proximal points converge, the last
  two convergences are equivalent.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer, 1998,
  Theorem 7.37 (pp. 267–269) and Theorem 12.35 (p. 552).
-/

public section

open Filter Set Topology

namespace TauCeti

/-- Along base points `z i → z₀` for which the proximal points of closed proper convex functions
`F i` converge to the proximal point of `g` at `z₀`, the Moreau–Yosida approximations of `F i` at
`z i` converge to that of `g` at `z₀` exactly when the values of `F i` at its proximal points
converge to the value of `g` at its proximal point. -/
theorem tendsto_moreauYosida_iff_tendsto_apply_prox {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {l : Filter ι} {F : ι → E → EReal} {g : E → EReal}
    {η : ℝ} {z : ι → E} {z₀ : E} (hF : ∀ᶠ i in l, ClosedProperConvex (F i))
    (hg : ClosedProperConvex g) (hη : 0 < η) (hz : Tendsto z l (𝓝 z₀))
    (hprox : Tendsto (fun i ↦ prox (F i) η (z i)) l (𝓝 (prox g η z₀))) :
    Tendsto (fun i ↦ moreauYosida (F i) η.toNNReal (z i)) l (𝓝 (moreauYosida g η.toNNReal z₀)) ↔
      Tendsto (fun i ↦ F i (prox (F i) η (z i))) l (𝓝 (g (prox g η z₀))) := by
  -- The two sequences differ by the penalties, which converge to a real limit.
  have hpen := ((hprox.sub hz).norm.pow 2).div_const (2 * η)
  rw [moreauYosida_eq_apply_prox_add hg hη,
    tendsto_congr' (hF.mono fun i hi ↦ moreauYosida_eq_apply_prox_add hi hη (z i))]
  refine ⟨fun h ↦ ?_, fun h ↦ EReal.Tendsto.add h
    ((continuous_coe_real_ereal.tendsto _).comp hpen) (.inr (EReal.coe_ne_bot _))
    (.inr (EReal.coe_ne_top _))⟩
  simpa only [Function.comp_def, EReal.coe_neg, ← sub_eq_add_neg,
    EReal.add_sub_cancel_right] using
    EReal.Tendsto.add h ((continuous_coe_real_ereal.tendsto _).comp hpen.neg)
      (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

namespace EpiTendsto

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {F : ℕ → H → EReal} {g : H → EReal} {η : ℝ} {z : ℕ → H} {z₀ : H}

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
/-- The penalized functions with converging base points Γ-converge. -/
private theorem tendstoGamma_add_sq_norm (h : EpiTendsto F g) (hz : Tendsto z atTop (𝓝 z₀)) :
    TendstoGamma (fun n u ↦ F n u + ((‖u - z n‖ ^ 2 / (2 * η) : ℝ) : EReal))
      (fun u ↦ g u + ((‖u - z₀‖ ^ 2 / (2 * η) : ℝ) : EReal)) :=
  (epiTendsto_iff.1 h).add_tendsto fun _ _ hu ↦ ((hu.sub hz).norm.pow 2).div_const _

/-- **Convergence of proximal points.** If eventually closed proper convex functions `F n`
epi-converge to a closed proper convex function `g` on a finite-dimensional real inner product
space, and `z n → z₀`, then `prox (F n) η (z n) → prox g η z₀` for every `η > 0`. -/
theorem tendsto_prox (h : EpiTendsto F g) (hF : ∀ᶠ n in atTop, ClosedProperConvex (F n))
    (hg : ClosedProperConvex g) (hη : 0 < η) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n ↦ prox (F n) η (z n)) atTop (𝓝 (prox g η z₀)) := by
  have hΓ := h.tendstoGamma_add_sq_norm (η := η) hz
  refine hΓ.tendsto_of_limsup_le (hF.mono fun n hFn ↦ ?_) (fun u hu ↦ ?_) ?_
  · have hsq : ConvexOn ℝ univ fun u ↦ ‖u - z n‖ ^ 2 / (2 * η) := by
      simpa only [div_eq_inv_mul, dist_eq_norm, smul_eq_mul, Pi.pow_apply] using
        ((convexOn_univ_dist (z n)).pow (fun _ _ ↦ dist_nonneg) 2).smul
          (inv_nonneg.2 (by positivity : 0 ≤ 2 * η))
    exact (convex_epigraph_add (g := fun u ↦ ((‖u - z n‖ ^ 2 / (2 * η) : ℝ) : EReal))
      hFn.convex_epigraph hsq.convex_epigraph_coe
      fun _ ↦ EReal.coe_ne_bot _).quasiconvexOn_of_convex_epigraph
  · -- The proximal inequality makes `prox g η z₀` a strict minimizer.
    refine lt_of_lt_of_le ?_ (apply_prox_add_le hg hη z₀ u)
    rw [← EReal.coe_toReal (apply_prox_ne_top hg hη z₀) (hg.ne_bot _), ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_lt_coe_iff]
    have hpos : 0 < ‖u - prox g η z₀‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hu)) 2
    gcongr
    linarith
  · refine (limsup_le_limsup (hF.mono fun n hFn ↦ ?_)).trans
      (hΓ.limsup_iInf_le.trans (iInf_le _ (prox g η z₀)))
    exact le_iInf (apply_prox_add_le_of_existsUnique (existsUnique_prox hFn hη (z n)))

/-- **Convergence of Moreau envelopes.** If eventually closed proper convex functions `F n`
epi-converge to a closed proper convex function `g` on a finite-dimensional real inner product
space, and `z n → z₀`, then the Moreau–Yosida approximations of `F n` at `z n` converge to that of
`g` at `z₀`, for every parameter `η > 0`. -/
theorem tendsto_moreauYosida (h : EpiTendsto F g) (hF : ∀ᶠ n in atTop, ClosedProperConvex (F n))
    (hg : ClosedProperConvex g) (hη : 0 < η) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n ↦ moreauYosida (F n) η.toNNReal (z n)) atTop
      (𝓝 (moreauYosida g η.toNNReal z₀)) := by
  rw [moreauYosida_eq_apply_prox_add hg hη]
  refine ((h.tendstoGamma_add_sq_norm (η := η) hz).isMinOn_and_tendsto_of_almostMinimizer
    (ε := fun _ ↦ 0) tendsto_const_nhds (hF.mono fun n hFn ↦ ?_)
    (h.tendsto_prox hF hg hη hz)).2.congr' <|
      hF.mono fun n hFn ↦ (moreauYosida_eq_apply_prox_add hFn hη (z n)).symm
  rw [EReal.coe_zero, add_zero]
  exact le_iInf (apply_prox_add_le_of_existsUnique (existsUnique_prox hFn hη (z n)))

/-- **Convergence of values at proximal points.** If eventually closed proper convex functions `F n`
epi-converge to a closed proper convex function `g` on a finite-dimensional real inner product
space, and `z n → z₀`, then `F n (prox (F n) η (z n)) → g (prox g η z₀)` for every `η > 0`. -/
theorem tendsto_apply_prox (h : EpiTendsto F g) (hF : ∀ᶠ n in atTop, ClosedProperConvex (F n))
    (hg : ClosedProperConvex g) (hη : 0 < η) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n ↦ F n (prox (F n) η (z n))) atTop (𝓝 (g (prox g η z₀))) :=
  (tendsto_moreauYosida_iff_tendsto_apply_prox hF hg hη hz (h.tendsto_prox hF hg hη hz)).1
    (h.tendsto_moreauYosida hF hg hη hz)

end EpiTendsto

end TauCeti
