/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Regularity of the Laplace–Beltrami operator on an open set

The Laplace–Beltrami operator is a differential operator: its value at a point depends only on
the germ of the function there (`TauCeti.Manifold.laplaceBeltrami_congr_of_eventuallyEq`). Hence
the global regularity statement `TauCeti.Manifold.contMDiff_laplaceBeltrami` localises: on a
Hausdorff smooth manifold modelled on a finite-dimensional space, the Laplacian of a function
which is `C^(n + 2)` on an open set `U` is `C^n` on `U`. The proof replaces the function near
each point of `U` by a globally `C^(n + 2)` function with the same germ
(`ContMDiffOn.exists_contMDiffMap_eventuallyEq`).

## Main results

* `TauCeti.Manifold.contMDiffOn_laplaceBeltrami`: the Laplacian of a function which is
  `C^(n + 2)` on an open set is `C^n` there.
* `TauCeti.Manifold.continuousOn_laplaceBeltrami`: the Laplacian of a function which is `C²` on
  an open set is continuous there.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- For a `C^k` Riemannian metric on a smooth manifold, the Laplace–Beltrami operator of a function
which is `C^(n + 2)` on an open set `U` is `C^n` on `U` when `n + 1 ≤ k`. -/
theorem contMDiffOn_laplaceBeltrami {n : ℕ∞} {k : ℕ∞ω}
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)] (hk : n + 1 ≤ k)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) (n + 2) f U) :
    ContMDiffOn I 𝓘(ℝ) n (laplaceBeltrami I f) U := by
  intro x hx
  obtain ⟨g, hg⟩ := hf.exists_contMDiffMap_eventuallyEq (hU.mem_nhds hx)
  have hg2 : ContMDiff I 𝓘(ℝ) ((n : ℕ∞ω) + 2) g := by exact_mod_cast g.contMDiff
  have hΔ : laplaceBeltrami I g =ᶠ[𝓝 x] laplaceBeltrami I f := by
    filter_upwards [hg.eventuallyEq_nhds] with y hy
    exact laplaceBeltrami_congr_of_eventuallyEq I (hg2.contMDiffAt.of_le le_add_self) hy
  exact ((contMDiff_laplaceBeltrami (m := ∞) (by simp) hk
    hg2).contMDiffAt.congr_of_eventuallyEq hΔ.symm).contMDiffWithinAt

/-- For a `C¹` Riemannian metric on a smooth manifold, the Laplace–Beltrami operator of a function
which is `C²` on an open set `U` is continuous on `U`. -/
theorem continuousOn_laplaceBeltrami {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) 2 f U) : ContinuousOn (laplaceBeltrami I f) U :=
  (contMDiffOn_laplaceBeltrami (n := 0) (k := 1) (by simp) hU (by simpa using hf)).continuousOn

end TauCeti.Manifold
