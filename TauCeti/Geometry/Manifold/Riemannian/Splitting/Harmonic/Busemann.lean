/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Splitting.Busemann
public import TauCeti.Geometry.Manifold.Riemannian.Splitting.Harmonic.Basic
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace

/-!
# Splitting by a smooth harmonic Busemann function

On a complete Riemannian manifold, a smooth harmonic Busemann function has a
parallel unit gradient if Ricci curvature is nonnegative in its gradient direction. Its zero
level has a complete induced metric, and the Busemann function is the real coordinate of a
Riemannian product isometry. Smoothness and harmonicity are assumed here;
connectedness follows from the ray and the Riemannian length metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 2.3 and Lemma 2.14.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace Isometry

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] {γ : Ici (0 : ℝ) → M}

/-- A complete Riemannian manifold splits as the real line times the actual zero level of a
smooth harmonic Busemann function when Ricci curvature is nonnegative in its gradient
direction. The product isometry identifies the Busemann function with the real coordinate. -/
theorem hasRiemannianZeroLevelProduct_of_laplaceBeltrami_busemann_eq_zero
    [CompleteSpace M]
    (hγ : Isometry γ) (hb : ContMDiff I 𝓘(ℝ) ∞ (busemann γ))
    (hh : laplaceBeltrami I (busemann γ) = 0)
    (hr : ∀ x, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
      (mgradient I (busemann γ) x) (mgradient I (busemann γ) x)) :
    hb.HasRiemannianZeroLevelProduct
      (fun x ↦ hγ.inner_mgradient_busemann_self_eq_one (hb.mdifferentiable (by simp) x)) := by
  let : Nonempty M := ⟨γ ⟨0, le_rfl⟩⟩
  let : IsLengthSpace M := isLengthSpace I
  let : PathConnectedSpace M := IsLengthSpace.pathConnectedSpace
  exact hb.hasRiemannianZeroLevelProduct_of_laplaceBeltrami_eq_zero
    (fun x ↦ hγ.inner_mgradient_busemann_self_eq_one (hb.mdifferentiable (by simp) x)) hh hr

end Isometry
