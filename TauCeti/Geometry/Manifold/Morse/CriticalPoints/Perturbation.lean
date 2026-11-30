/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Critical points under scaling and small perturbations

This file records how the critical set of a real function `f` on a manifold changes when `f` is
scaled, or perturbed by a small multiple `ε • g` of another function.

* Scaling by a nonzero constant does not change the critical set
  (`TauCeti.criticalPoints_const_smul`).
* **Regular points are stable under `C¹`-small perturbations.** On a boundaryless manifold, if
  `f` and `g` are `C¹` near a compact set `K` which contains no critical point of `f`, then `K`
  contains no critical point of `f + ε • g` for all `ε` near `0`
  (`IsCompact.eventually_disjoint_criticalPoints_add_smul`). In the chart at a regular point `x`
  of `f`, the derivative of `f + ε • g` is `df + ε • dg`, which is jointly continuous in `ε` and
  the point and nonzero at `(0, x)` (`TauCeti.eventually_notMem_criticalPoints_add_smul`); the
  compactness of `K` makes the smallness of `ε` uniform.

The stability statement is what controls a perturbation away from the critical set of `f`: when
a Morse–Bott function is perturbed into a Morse function by small multiples of Morse functions
on its critical submanifolds, no new critical point appears away from these submanifolds.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℝ}

/-- Scaling a function by a nonzero constant does not change its critical points. -/
@[simp]
theorem criticalPoints_const_smul {c : ℝ} (hc : c ≠ 0) :
    criticalPoints I (c • f) = criticalPoints I f := by
  ext x
  rw [mem_criticalPoints, mem_criticalPoints, mvfderiv_const_smul_field, smul_eq_zero,
    or_iff_right hc]

variable [I.Boundaryless] [IsManifold I 1 M]

/-- **A regular point stays regular under small perturbations.** On a boundaryless manifold, if
`x` is not a critical point of `f`, and `f` and `g` are `C¹` at `x`, then for every pair `(ε, y)`
near `(0, x)` the point `y` is not a critical point of `f + ε • g`. -/
theorem eventually_notMem_criticalPoints_add_smul {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g x) (hx : x ∉ criticalPoints I f) :
    ∀ᶠ p : ℝ × M in 𝓝 (0, x), p.2 ∉ criticalPoints I (f + p.1 • g) := by
  set e := extChartAt I x
  have hF := hf.contDiffAt_comp_extChartAt_symm
  have hG := hg.contDiffAt_comp_extChartAt_symm
  have h0 : fderiv ℝ (f ∘ e.symm) (e x) ≠ 0 := by
    rwa [mem_criticalPoints,
      mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero (mem_extChartAt_source x)] at hx
  -- In the chart at `x`, the derivative of `f + ε • g` is `dF + ε • dG`, jointly continuous in
  -- `ε` and the point, and nonzero at `(0, e x)`.
  have hne : ∀ᶠ q : ℝ × E in 𝓝 (0, e x),
      fderiv ℝ (f ∘ e.symm) q.2 + q.1 • fderiv ℝ (g ∘ e.symm) q.2 ≠ 0 := by
    have hcont : ContinuousAt (fun q : ℝ × E ↦
        fderiv ℝ (f ∘ e.symm) q.2 + q.1 • fderiv ℝ (g ∘ e.symm) q.2) (0, e x) :=
      ((hF.fderiv_right (m := 0) le_rfl).continuousAt.comp (x := (0, e x))
        continuousAt_snd).add (continuousAt_fst.smul
          ((hG.fderiv_right (m := 0) le_rfl).continuousAt.comp (x := (0, e x)) continuousAt_snd))
    exact hcont.eventually_ne (by simpa using h0)
  have hdiff : ∀ᶠ z in 𝓝 (e x),
      DifferentiableAt ℝ (f ∘ e.symm) z ∧ DifferentiableAt ℝ (g ∘ e.symm) z := by
    filter_upwards [hF.eventually (by simp), hG.eventually (by simp)] with z hFz hGz
    exact ⟨hFz.differentiableAt one_ne_zero, hGz.differentiableAt one_ne_zero⟩
  have hmap : Tendsto (fun p : ℝ × M ↦ (p.1, e p.2)) (𝓝 (0, x)) (𝓝 (0, e x)) :=
    (continuousAt_fst.prodMk
      ((continuousAt_extChartAt x).comp (x := (0, x)) continuousAt_snd)).tendsto
  filter_upwards [hmap.eventually hne, (hmap.eventually (hdiff.prod_inr_nhds 0)),
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x)]
    with ⟨ε, y⟩ hy hdy hys
  obtain ⟨hFy, hGy⟩ := hdy
  rw [mem_criticalPoints, mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero hys,
    Pi.add_comp, Pi.smul_comp, fderiv_add hFy (hGy.const_smul ε), fderiv_const_smul hGy]
  exact hy

/-- **Regular points on a compact set stay regular under small perturbations.** On a boundaryless
manifold, if `f` and `g` are `C¹` at every point of a compact set `K` which contains no critical
point of `f`, then for every `ε` near `0` the set `K` contains no critical point of `f + ε • g`. -/
theorem _root_.IsCompact.eventually_disjoint_criticalPoints_add_smul {K : Set M}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hg : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ) 1 g x) (hfK : Disjoint K (criticalPoints I f)) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Disjoint K (criticalPoints I (f + ε • g)) := by
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun ε y ↦ y ∉ criticalPoints I (f + ε • g)) fun x hx ↦
      eventually_notMem_criticalPoints_add_smul (hf x hx) (hg x hx) (disjoint_left.1 hfK hx)]
    with ε hε
  exact disjoint_left.2 hε

end TauCeti
