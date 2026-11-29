/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Cone
import TauCeti.Topology.Algebra.Support

/-!
# Ambient test functions in cone coordinates

An ambient test function can be pulled back along `(r,x) ↦ r • f x` through the vertex, using
the whole real radial coordinate. For a unit-length link on a compact source the pullback of
a compactly supported function is compactly supported on the full product.
-/

public section

open Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.Cone

variable {M F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An ambient test pulled back to the whole radial line has compact support for a compact
unit-length link. No continuity of the link is needed for this support bound. -/
theorem hasCompactSupport_ambientTest [TopologicalSpace M] [R1Space M] [CompactSpace M]
    {f : M → F} (hf : ∀ x, ‖f x‖ = 1)
    {ζ : F → ℝ} (hζ : HasCompactSupport ζ) :
    HasCompactSupport fun p : ℝ × M ↦ ζ (p.1 • f p.2) := by
  obtain ⟨R, hR⟩ := hζ.isCompact.isBounded.subset_closedBall (0 : F)
  refine HasCompactSupport.comp_of_forall_mem_imp_mem
    (T := tsupport ζ) (K := closedBall (0 : ℝ) R ×ˢ univ)
    ((isCompact_closedBall _ _).prod isCompact_univ) (fun p hp ↦ ⟨?_, mem_univ _⟩)
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz)
  have hb := hR hp
  rw [mem_closedBall, dist_zero_right, norm_smul, hf p.2, mul_one] at hb
  rwa [mem_closedBall, dist_zero_right]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth ambient and link functions give a smooth cone test on the full radial product,
including radius zero. -/
theorem contMDiff_ambientTest {f : M → F} {ζ : F → ℝ} {k : ℕ∞ω}
    (hf : ContMDiff I 𝓘(ℝ, F) k f) (hζ : ContDiff ℝ k ζ) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) k (fun p : ℝ × M ↦ ζ (p.1 • f p.2)) :=
  hζ.contMDiff.comp (contMDiff_fst.smul (hf.comp contMDiff_snd))

end TauCeti.Manifold.Cone
