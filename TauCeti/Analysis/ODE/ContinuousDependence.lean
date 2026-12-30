/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.Gronwall.IntegralCurve
import TauCeti.Analysis.ODE.Nonautonomous
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Persistence of an integral curve on a compact interval

If an autonomous field is locally Lipschitz along a solution, small perturbations of its
initial value admit solutions on the whole interval with a uniform Lipschitz bound on the
displacement. This also handles parameters by adjoining them as constant components.

More generally, let the field be Lipschitz near a continuous reference curve, which need not be a
solution. If an a priori estimate keeps every solution from a given initial value strictly inside a
tube of fixed radius around the curve, then that solution exists on the whole interval
(`LipschitzOnWith.exists_isIntegralCurveOn_mem_ball_of_forall_mem_closedBall`).

We use `ODE.nonautonomousSolution` for the field cut off on balls moving with the reference
curve. As long as the new solution stays in these balls, the cutoff has no effect. For the first
result the Grönwall estimate `IsIntegralCurveOn.dist_le_mul_exp` keeps it there; for the second
the a priori estimate does, by continuous induction on the interval.
-/

public section

open Metric Set TauCeti
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E} {K : ℝ≥0} {U : Set E} {p : ℝ → E} {a b r : ℝ}

/-- A field which is Lipschitz on a set containing the balls of radius `r` that move with a curve
`p` can be changed outside these balls so that its solutions exist for all time. -/
private theorem TauCeti.exists_eqOn_closedBall_isIntegralCurveOn
    (hp : ContinuousOn p (Icc a b)) (hv : LipschitzOnWith K v U)
    (hU : ∀ t ∈ Icc a b, closedBall (p t) r ⊆ U) :
    ∃ w : ℝ → E → E, (∀ t, LipschitzWith (K * 2) (w t)) ∧
      (∀ t ∈ Icc a b, EqOn (w t) v (closedBall (p t) r)) ∧
      ∀ s y, ∃ η : ℝ → E, η s = y ∧ IsIntegralCurveOn η w (Icc a b) := by
  by_cases h : a ≤ b ∧ 0 ≤ r
  swap
  · -- There is no nonempty ball, so the zero field will do.
    exact ⟨fun _ _ ↦ 0, fun _ ↦ (LipschitzWith.const 0).weaken zero_le,
      fun t ht x hx ↦ (h ⟨ht.1.trans ht.2, dist_nonneg.trans (mem_closedBall.mp hx)⟩).elim,
      fun s y ↦ ⟨fun _ ↦ y, rfl, fun t _ ↦ hasDerivWithinAt_const t _ y⟩⟩
  obtain ⟨hab, hr⟩ := h
  -- Clamp time to the interval to define a moving centre on all of ℝ.
  let c (t : ℝ) := p (projIcc a b hab t)
  have hcont : Continuous c := hp.domRestrict.comp continuous_projIcc
  have hball (t : ℝ) : closedBall (c t) r ⊆ U := hU _ (projIcc a b hab t).property
  let w (t : ℝ) := v ∘ centeredRadialRetraction (c t) r
  have hw (t : ℝ) : LipschitzWith (K * 2) (w t) :=
    (hv.mono (hball t)).comp_centeredRadialRetraction hr
  have hwc (x : E) : Continuous fun t ↦ w t x :=
    hv.continuousOn.comp_continuous
      (hcont.centeredRadialRetraction continuous_const (fun _ ↦ .inr hr) continuous_const)
      (fun t ↦ hball t (centeredRadialRetraction_mem_closedBall hr x))
  refine ⟨w, hw, fun t ht ↦ ?_, fun s y ↦ ⟨ODE.nonautonomousSolution w hwc hw s y,
    ODE.nonautonomousSolution_self _ _ _ _ _,
    (ODE.isIntegralCurve_nonautonomousSolution w hwc hw s y).isIntegralCurveOn (Icc a b)⟩⟩
  simpa only [w, c, projIcc_of_mem _ ht] using
    (hv.mono (hball t)).continuousOn.eqOn_comp_centeredRadialRetraction

/-- **Continuation inside a moving tube.** Let `v` be Lipschitz on a set containing the balls of
radius `r` that move with a continuous curve `p` over `[a, b]`. Suppose a solution of `y' = v y`
starting at `y` cannot reach the boundary of the tube: whenever it exists on `[a, c]` and stays in
the closed balls there, its value at `c` lies in the open ball. Then the solution exists on all of
`[a, b]` and stays in the open balls. -/
theorem LipschitzOnWith.exists_isIntegralCurveOn_mem_ball_of_forall_mem_closedBall
    (hv : LipschitzOnWith K v U) (hp : ContinuousOn p (Icc a b))
    (hU : ∀ t ∈ Icc a b, closedBall (p t) r ⊆ U) {y : E} (hy : y ∈ closedBall (p a) r)
    (hbound : ∀ c ∈ Icc a b, ∀ η : ℝ → E, η a = y → IsIntegralCurveOn η (fun _ ↦ v) (Icc a c) →
      (∀ t ∈ Icc a c, η t ∈ closedBall (p t) r) → η c ∈ ball (p c) r) :
    ∃ η : ℝ → E, η a = y ∧ IsIntegralCurveOn η (fun _ ↦ v) (Icc a b) ∧
      ∀ t ∈ Icc a b, η t ∈ ball (p t) r := by
  obtain ⟨w, -, hwv, hsol⟩ := exists_eqOn_closedBall_isIntegralCurveOn hp hv hU
  obtain ⟨η, hηa, hη⟩ := hsol a y
  have hcurve {c : ℝ} (hc : c ≤ b) (hmem : ∀ t ∈ Icc a c, η t ∈ closedBall (p t) r) :
      IsIntegralCurveOn η (fun _ ↦ v) (Icc a c) := fun t ht ↦ by
    have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc
    dsimp only
    rw [← hwv t (hsub ht) (hmem t ht)]
    exact (hη t (hsub ht)).mono hsub
  have hηc : ContinuousOn η (Icc a b) := hη.continuousOn
  have hdist : ContinuousOn (fun t ↦ dist (η t) (p t)) (Icc a b) :=
    continuous_dist.comp_continuousOn (hηc.prodMk hp)
  have hmem : Icc a b ⊆ {t | η t ∈ closedBall (p t) r} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ?_ (by simpa [hηa] using hy)
      fun t ht htr ↦ ?_
    · rw [inter_comm]
      exact hdist.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    · have hlt := hbound t (Ico_subset_Icc_self ht) η hηa
        (hcurve ht.2.le htr) htr
      filter_upwards [(hdist t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem ht) (gt_mem_nhds hlt)] with u hu using hu.le
  have hsub {c : ℝ} (hc : c ∈ Icc a b) : ∀ t ∈ Icc a c, η t ∈ closedBall (p t) r :=
    fun t ht ↦ hmem ⟨ht.1, ht.2.trans hc.2⟩
  exact ⟨η, hηa, hcurve le_rfl hmem,
    fun t ht ↦ hbound t ht η hηa (hcurve ht.2 (hsub ht)) (hsub ht)⟩

/-- Nearby initial values give solutions on the same compact interval. The radius and the
Lipschitz bound can be chosen uniformly in the initial time. Local Lipschitz bounds are
needed only near the image of the reference curve. -/
theorem IsIntegralCurveOn.exists_isIntegralCurveOn_dist_le_mul
    {γ : ℝ → E} (hγ : IsIntegralCurveOn γ (fun _ ↦ v) (Icc a b))
    (hv : ∀ t ∈ Icc a b, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (γ t), LipschitzOnWith K v U) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s ∈ Icc a b, ∀ y ∈ closedBall (γ s) δ,
      ∃ η : ℝ → E, η s = y ∧ IsIntegralCurveOn η (fun _ ↦ v) (Icc a b) ∧
        ∀ t ∈ Icc a b, dist (η t) (γ t) ≤ C * dist y (γ s) := by
  have hc := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  obtain ⟨K, r, hr, hK⟩ := hc.exists_lipschitzOnWith_cthickening
    (f := v) (by rintro _ ⟨t, ht, rfl⟩; exact hv t ht)
  let C := Real.exp (((K * 2 : ℝ≥0) : ℝ) * (b - a))
  have hC : 0 < C := Real.exp_pos _
  refine ⟨C, hC, r / C, div_pos hr hC, fun s hs y hy ↦ ?_⟩
  obtain ⟨w, hw, heq, hsol⟩ := exists_eqOn_closedBall_isIntegralCurveOn hγ.continuousOn hK
    fun t ht ↦ closedBall_subset_cthickening (mem_image_of_mem γ ht) r
  have hγw : IsIntegralCurveOn γ w (Icc a b) := fun t ht ↦ by
    rw [heq t ht (mem_closedBall_self hr.le)]
    exact hγ t ht
  -- The comparison on the extended field keeps the perturbed curve inside the tube.
  obtain ⟨η, hηs, hη⟩ := hsol s y
  have hd (t : ℝ) (ht : t ∈ Icc a b) : dist (η t) (γ t) ≤ C * dist y (γ s) := by
    refine (hη.dist_le_mul_exp hγw (fun t _ ↦ hw t) hs ht).trans ?_
    rw [mul_comm C, hηs]
    unfold C
    gcongr
    exact abs_sub_le_iff.mpr ⟨sub_le_sub ht.2 hs.1, sub_le_sub hs.2 ht.1⟩
  refine ⟨η, hηs, fun t ht ↦ ?_, hd⟩
  have hmem : η t ∈ closedBall (γ t) r :=
    mem_closedBall.mpr ((hd t ht).trans ((le_div_iff₀' hC).mp (mem_closedBall.mp hy)))
  dsimp only
  rw [← heq t ht hmem]
  exact hη t ht
