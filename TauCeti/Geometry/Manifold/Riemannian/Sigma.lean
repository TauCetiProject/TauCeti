/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Sigma

/-!
# Riemannian metrics on disjoint unions

Metrics of the same regularity on manifolds with a common model give a componentwise
metric of that regularity on their disjoint union.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {ι E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I 1 (M i)] {n : ℕ∞ω}

/-- The metric on a disjoint union whose restriction to each component is the given metric. -/
noncomputable def sigmaTangentSpace
    (g : ∀ i, ContMDiffRiemannianMetric I n E (TangentSpace I : M i → Type _)) :
    ContMDiffRiemannianMetric I n E (TangentSpace I : (Σ i, M i) → Type _) where
  inner x := (g x.1).inner x.2
  symm x := (g x.1).symm x.2
  pos x := (g x.1).pos x.2
  isVonNBounded x := (g x.1).isVonNBounded x.2
  contMDiff := by
    rintro ⟨i, x⟩
    let b (z : Σ j, M j) : TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ :=
      (g z.1).inner z.2
    -- Expose the defining bilinear field as `b` so `contMDiffAt_section_iff` can rewrite it.
    change ContMDiffAt _ _ _ (fun z ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) z (b z)) ⟨i, x⟩
    rw [contMDiffAt_section_iff (s := b), TauCeti.contMDiffAt_sigma_iff]
    refine ((contMDiffAt_section_iff x).mp ((g i).contMDiff x)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
    have hySigma : (⟨i, y⟩ : Σ j, M j) ∈ (chartAt H (⟨i, x⟩ : Σ j, M j)).source := by
      rw [ChartedSpace.sigma_chartAt_source]
      exact mem_image_of_mem _ hy
    ext v w
    simp only [Function.comp_apply, trivializationAt_bilinearForm_apply hySigma,
      trivializationAt_bilinearForm_apply hy, TauCeti.Manifold.tangentCoordChange_sigmaMk]
    -- At `⟨i, y⟩`, the section `b` evaluates to the bilinear field of `g i` at `y`.
    rfl

/-- The disjoint-union metric is the given metric on each component. -/
@[simp]
theorem sigmaTangentSpace_inner_mk
    (g : ∀ i, ContMDiffRiemannianMetric I n E (TangentSpace I : M i → Type _))
    (i : ι) (x : M i) : (sigmaTangentSpace g).inner ⟨i, x⟩ = (g i).inner x := by
  rfl

end Bundle.ContMDiffRiemannianMetric
