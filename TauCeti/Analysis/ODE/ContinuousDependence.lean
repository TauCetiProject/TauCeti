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

We use `ODE.nonautonomousSolution` for the field cut off on balls moving with the reference
curve. The Grönwall estimate `IsIntegralCurveOn.dist_le_mul_exp` keeps the new solution in
these balls, where the cutoff has no effect.
-/

public section

open Metric Set TauCeti
open scoped NNReal Topology

/-- Nearby initial values give solutions on the same compact interval. The radius and the
Lipschitz bound can be chosen uniformly in the initial time. Local Lipschitz bounds are
needed only near the image of the reference curve. -/
theorem IsIntegralCurveOn.exists_isIntegralCurveOn_dist_le_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : E → E} {γ : ℝ → E} {a b : ℝ} (hγ : IsIntegralCurveOn γ (fun _ ↦ v) (Icc a b))
    (hv : ∀ t ∈ Icc a b, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (γ t), LipschitzOnWith K v U) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s ∈ Icc a b, ∀ y ∈ closedBall (γ s) δ,
      ∃ η : ℝ → E, η s = y ∧ IsIntegralCurveOn η (fun _ ↦ v) (Icc a b) ∧
        ∀ t ∈ Icc a b, dist (η t) (γ t) ≤ C * dist y (γ s) := by
  have hc := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  obtain ⟨K, U, hU, hK⟩ := hc.exists_mem_nhdsSet_lipschitzOnWith
    (f := v) (by rintro _ ⟨t, ht, rfl⟩; exact hv t ht)
  obtain ⟨r, hr, hsub⟩ := (hasBasis_nhdsSet_cthickening hc).mem_iff.mp hU
  let C := Real.exp (((K * 2 : ℝ≥0) : ℝ) * (b - a))
  have hC : 0 < C := Real.exp_pos _
  refine ⟨C, hC, r / C, div_pos hr hC, fun s hs y hy ↦ ?_⟩
  -- Clamp time to the interval to define a moving centre on all of ℝ.
  let c (t : ℝ) := γ (projIcc a b (hs.1.trans hs.2) t)
  have hcont : Continuous c := hγ.continuousOn.domRestrict.comp continuous_projIcc
  have hball (t : ℝ) : closedBall (c t) r ⊆ U :=
    (closedBall_subset_cthickening (mem_image_of_mem γ
      (projIcc a b (hs.1.trans hs.2) t).property) r).trans hsub
  let w (t : ℝ) := v ∘ centeredRadialRetraction (c t) r
  have hw (t : ℝ) : LipschitzWith (K * 2) (w t) :=
    (hK.mono (hball t)).comp_centeredRadialRetraction hr.le
  have hwc (x : E) : Continuous fun t ↦ w t x :=
    hK.continuousOn.comp_continuous
      (hcont.centeredRadialRetraction continuous_const (fun _ ↦ .inr hr.le) continuous_const)
      (fun t ↦ hball t (centeredRadialRetraction_mem_closedBall hr.le x))
  have heq (t : ℝ) (ht : t ∈ Icc a b) : EqOn (w t) v (closedBall (γ t) r) := by
    simpa only [w, c, projIcc_of_mem _ ht] using
      (hK.mono (hball t)).continuousOn.eqOn_comp_centeredRadialRetraction
  have hγw : IsIntegralCurveOn γ w (Icc a b) := fun t ht ↦ by
    rw [heq t ht (mem_closedBall_self hr.le)]
    exact hγ t ht
  -- The comparison on the extended field keeps the perturbed curve inside the tube.
  let η := ODE.nonautonomousSolution w hwc hw s y
  have hη : IsIntegralCurveOn η w (Icc a b) :=
    (ODE.isIntegralCurve_nonautonomousSolution w hwc hw s y).isIntegralCurveOn (Icc a b)
  have hηs : η s = y := ODE.nonautonomousSolution_self _ _ _ _ _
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
