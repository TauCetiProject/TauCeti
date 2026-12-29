/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

/-!
# Bilinear forms in the chart frame

The coefficients of a smooth family of bilinear forms in a chart frame are smooth over the domain of
the frame, even if the forms are degenerate.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace Riemannian.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {k : ℕ∞ω} [IsManifold I (k + 1) M]

/-- A smooth family of bilinear forms along `b`, evaluated on the chart frame at `α`, has smooth
scalar coefficients within the parameter set at each `p` with `b p` in the domain of the frame. -/
theorem contMDiffWithinAt_bilinearForm_chartLocalFrame
    {b : P → M} {s : Set P} {p : P} {α : M}
    (hp : b p ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    {B : ∀ q : P, TangentSpace I (b q) →L[ℝ] TangentSpace I (b q) →L[ℝ] ℝ}
    (hB : ContMDiffWithinAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (b q) (B q)) s p)
    (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffWithinAt IP 𝓘(ℝ) k
      (fun q ↦ B q (chartLocalFrame (I := I) α i (b q)) (chartLocalFrame (I := I) α j (b q)))
      s p := by
  have hb : ContMDiffWithinAt IP I k b s p :=
    (contMDiffWithinAt_totalSpace_iff.mp hB).1
  have hnhds := (trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hp
  have hframe (l : Fin (Module.finrank ℝ E)) :=
    ((contMDiffOn_chartLocalFrame (I := I) (n := k) α l).contMDiffAt
      hnhds).comp_contMDiffWithinAt p hb
  exact hB.clm_bundle_apply₂_trivial (F₁ := E) (F₂ := E) (hframe i) (hframe j)

end Riemannian.Tensor
