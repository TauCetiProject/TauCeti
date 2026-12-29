/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ExponentialDichotomy
public import TauCeti.Geometry.Manifold.VectorField.HyperbolicZero.Embedded
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Descent

/-!
# Embedded stable and unstable manifolds of a negative gradient

At a nondegenerate critical point of a `C^(n+1)` function, the stable and unstable sets for
the complete negative gradient flow of a `C^n` Riemannian metric are embedded `C^n`
submanifolds. The unstable dimension is the Morse index, and the stable dimension is its
complement. This includes `n = 1` and requires no special form of the metric near the point.

The exponential bounds from `TauCeti.Geometry.Manifold.Riemannian.Gradient.ExponentialDichotomy`
give the dimensions of the local graphs. Strict decrease of the function along nonconstant
orbits gives global embeddedness by the trapping argument of
`TauCeti.Geometry.Manifold.VectorField.HyperbolicZero.Embedded`.
-/

public section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.IsManifoldNondegenerateCriticalPoint

open TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} {x : M}

variable [T2Space M] {n : ℕ} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
  (h : IsManifoldNondegenerateCriticalPoint I f x) (hn : 1 ≤ n)
  (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) (hc : IsCompleteVectorField (-mgradient I f))

include h

private theorem embedded_neg_mgradient :
    let φ := globalFlow (-mgradient I f)
      ((contMDiff_neg_mgradient hf).of_le (by exact_mod_cast hn)) hc
    (∀ y ∈ φ.stableSet x, IsEmbeddedSubmanifoldAt I n (finrank ℝ E - manifoldMorseIndex I f x)
      (φ.stableSet x) y) ∧
    (∀ y ∈ φ.unstableSet x, IsEmbeddedSubmanifoldAt I n (manifoldMorseIndex I f x)
      (φ.unstableSet x) y) := by
  intro φ
  have : IsManifold I n M := IsManifold.of_le (n := n + 1) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := n + 1) (by exact_mod_cast Nat.succ_le_succ hn)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n)
  have hV := contMDiff_neg_mgradient (n := n) hf
  have hgrad := (contMDiff_mgradient (n := n) hf).mdifferentiable
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn) x
  have hx : (-mgradient I f) x = 0 := by
    rw [Pi.neg_apply, neg_eq_zero, mgradient_eq_zero_iff]
    exact (isManifoldNondegenerateCriticalPoint_iff_criticalHessian.mp h).2.1
  have hlt (y : M) (t : ℝ) (ht : 0 < t) (hne : φ t y ≠ y) : f (φ t y) < f y :=
    ContMDiff.apply_globalFlow_lt_of_smul_neg_mgradient _ hc
      (fun _ _ ↦ ⟨1, zero_le_one, (one_smul ℝ _).symm⟩) ht hne
  let A := (vectorFieldChartDerivative I (-mgradient I f) x).toContinuousLinearMap
  obtain ⟨P, hP, hAP, hds, hdu, K, α, -, hα, hs, hu⟩ :=
    h.exists_stableProjection_exponential_bounds_neg_mgradient hgrad
  rw [← hds, ← hdu]
  exact ⟨fun _ hy ↦ A.isEmbeddedSubmanifoldAt_stableSet_globalFlow P hs hu hα hP hAP hn hV hc
      hx (LinearMap.coe_toContinuousLinearMap _) hf.continuous hlt hy,
    fun _ hy ↦ A.isEmbeddedSubmanifoldAt_unstableSet_globalFlow P hs hu hα hP hAP hn hV hc
      hx (LinearMap.coe_toContinuousLinearMap _) hf.continuous hlt hy⟩

/-- The stable set of a nondegenerate critical point for the complete negative gradient
flow is an embedded submanifold of codimension the Morse index. -/
theorem isEmbeddedSubmanifoldAt_stableSet_globalFlow_neg_mgradient {y : M}
    (hy : y ∈ (globalFlow (-mgradient I f)
      ((contMDiff_neg_mgradient hf).of_le (by exact_mod_cast hn)) hc).stableSet x) :
    IsEmbeddedSubmanifoldAt I n (finrank ℝ E - manifoldMorseIndex I f x)
      ((globalFlow (-mgradient I f)
        ((contMDiff_neg_mgradient hf).of_le (by exact_mod_cast hn)) hc).stableSet x) y :=
  (h.embedded_neg_mgradient hn hf hc).1 y hy

/-- The unstable set of a nondegenerate critical point for the complete negative gradient
flow is an embedded submanifold of dimension the Morse index. -/
theorem isEmbeddedSubmanifoldAt_unstableSet_globalFlow_neg_mgradient {y : M}
    (hy : y ∈ (globalFlow (-mgradient I f)
      ((contMDiff_neg_mgradient hf).of_le (by exact_mod_cast hn)) hc).unstableSet x) :
    IsEmbeddedSubmanifoldAt I n (manifoldMorseIndex I f x)
      ((globalFlow (-mgradient I f)
        ((contMDiff_neg_mgradient hf).of_le (by exact_mod_cast hn)) hc).unstableSet x) y :=
  (h.embedded_neg_mgradient hn hf hc).2 y hy

end TauCeti.IsManifoldNondegenerateCriticalPoint
