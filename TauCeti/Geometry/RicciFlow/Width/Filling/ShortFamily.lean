/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Length
public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.RiemannianExpCone

/-!
# Filling width bounds for short loop families

On a compact manifold, a uniform positive length threshold makes the width of every
family of C¹ short loops less than a prescribed positive area budget.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 18.28.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Function Manifold Metric Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M]

include I in
/-- On a compact manifold, families of regular loops below a uniform length threshold have
filling width less than a prescribed positive budget. The parameter space can be arbitrary. -/
theorem exists_pos_familyFillingWidth_lt_of_short_loops
    {P : Type*} [TopologicalSpace P] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ F : C(P, contractibleLoops M),
      (∀ p, ContMDiff (𝓡 1) I 1 ((F p).val : sphere (0 : ℂ) 1 → M)) →
      (∀ p, eVariationOn ((F p).val ∘ unitToCircle) univ < δ) →
      familyFillingWidth I F < ε := by
  obtain ⟨η, hη₀, hη⟩ := exists_between hε
  obtain ⟨δ, hδ, hfill⟩ := exists_fillingArea_lt_of_short_loop (I := I) (M := M) hη₀
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  refine ⟨δ, hδ, fun F hs hshort ↦ (familyFillingWidth_le_iff.2 fun p ↦ ?_).trans_lt hη⟩
  have hlen := eVariationOn_comp_unitToCircle_eq_pathELength (hs p)
  let γ : sphere (0 : ℂ) 1 → M := (F p).val
  let A := Complex.orthonormalBasisOneI.repr.symm
  have h := hfill γ (hs p) (hlen ▸ hshort p)
  have heq : ((F p).val : Circle → M) ∘ EuclideanSpace.sphereHomeomorphCircle =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        γ ⟨A x, mem_sphere_zero_iff_norm.2 ((A.norm_map x).trans
          (mem_sphere_zero_iff_norm.1 x.property))⟩ := by
    funext x
    exact congrArg γ (Subtype.ext (EuclideanSpace.coe_sphereHomeomorphCircle_apply x))
  exact (congrArg (fillingArea I) heq).le.trans
    ((fillingArea_comp_linearIsometryEquiv γ A).le.trans h.le)

end TauCeti.Manifold
