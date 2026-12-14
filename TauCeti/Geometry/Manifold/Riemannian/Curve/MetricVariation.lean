/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic

/-!
# Squared speed in a varying Riemannian metric

Joint regularity of a metric family gives joint regularity of a curve family's squared
speed. The metric time and the curve-family parameters can be independent `C¹` maps.

The squared-speed argument follows the Chow–Liao–Qin formalization
`pathLength_timeDeriv_of_ricciFlow` (Apache-2.0), whose original notice is:

DifferentialGeometry
Copyright 2026 The DifferentialGeometry contributors

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {n : ℕ∞ω} {g : ℝ → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
  {c : ℝ → ℝ → M} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {s : P → ℝ} {q : P → ℝ × ℝ} {z : P}

/-- The squared speed of a `C²` family of curves is jointly `C¹` in a jointly
`C¹` metric under `C¹` reparametrizations of metric time and the curve-family parameters. -/
theorem _root_.ContMDiffAt.contDiffAt_movingMetric_speed_sq
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ c p.1 p.2) (q z))
    (hs : ContDiffAt ℝ 1 s z) (hq : ContDiffAt ℝ 1 q z)
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (s z, c (q z).1 (q z).2)) :
    ContDiffAt ℝ 1 (fun p : P ↦ (g (s p)).inner (c (q p).1 (q p).2)
      (curveVelocity I (c (q p).1) (q p).2) (curveVelocity I (c (q p).1) (q p).2)) z := by
  have hbase : ContMDiffAt 𝓘(ℝ, P) (𝓘(ℝ, ℝ).prod I) 1
      (fun p : P ↦ (s p, c (q p).1 (q p).2)) z :=
    hs.contMDiffAt.prodMk ((hc.of_le (by norm_num)).comp z hq.contMDiffAt)
  have hv := (hc.contMDiffAt_curveVelocity_snd (m := 1) (by norm_num)).comp z hq.contMDiffAt
  have h := (hg.comp z hbase).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ) hv hv
  exact (contMDiffAt_totalSpace_iff.mp h).2.contDiffAt

end Bundle.ContMDiffRiemannianMetric
