/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.PosDef
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram.Family

/-!
# Compact ellipticity of inverse chart Gram matrices

The inverse chart Gram coefficient matrix is uniformly elliptic on a compact subset of the
chart domain where a metric family is jointly continuous. This supplies quantitative ellipticity
constants for coordinate expressions involving inverse metric coefficients.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Riemannian.Tensor TauCeti.PDE
open scoped Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {P : Type*} [TopologicalSpace P]

/-- A continuous family of inverse chart Gram matrices is uniformly elliptic on any compact
set in the chart domain on which the family is jointly continuous. -/
theorem exists_uniformlyEllipticOn_chartInvGramMatrix_family
    (g : P → ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) (α : M)
    {K : Set (P × M)} (hK : IsCompact K)
    (hg : ContinuousOn
      (fun p : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) K)
    (hchart : ∀ p ∈ K, p.2 ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ lam Lam : ℝ, UniformlyEllipticOn K (fun p ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g p.1).toRiemannianMetric⟩
      chartInvGramMatrix (I := I) α p.2) lam Lam := by
  refine exists_uniformlyEllipticOn_of_isCompact_of_posDef hK
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      continuousOn_chartInvGramMatrix_family g hg α hchart i j) ?_
  intro p hp
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g p.1).toRiemannianMetric⟩
  rw [chartInvGramMatrix_def]
  exact (posDef_chartGramMatrix (I := I) α (hchart p hp)).inv

end TauCeti.Manifold
