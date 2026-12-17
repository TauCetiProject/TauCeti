/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.LieDerivative

/-!
# Lie differentiation along a gradient

The Lie derivative of the metric along the gradient of a smooth function is twice its
Hessian. The Hessian pairs one Levi-Civita derivative of the gradient with a tangent
vector, and symmetry identifies the two terms in the metric Lie derivative.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Lie derivative of the metric along a smooth gradient is twice its Hessian. -/
theorem lieDerivative_mgradient_apply {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : (X : Π y : M, TangentSpace I y) = mgradient I f) (y : M) (u z : TangentSpace I y) :
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := (TangentSpace I : M → Type _))).lieDerivative X y u z =
      2 * hessian I f y u z := by
  let D := leviCivitaConnection I M (mgradient I f)
  calc
    _ = inner ℝ (D y u) z + inner ℝ u (D y z) := by
      have h := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_lieDerivative_apply X y u z
      simpa only [hX, D] using h
    _ = hessian I f y u z + hessian I f y z u := congrArg₂ (· + ·)
      (I.hessian_eq_inner_leviCivitaConnection_mgradient f y u z).symm
      ((real_inner_comm _ _).trans
        (I.hessian_eq_inner_leviCivitaConnection_mgradient f y z u).symm)
    _ = _ := by rw [hessian_symm y ((hf.of_le (by simp)).contMDiffAt) z u, ← two_mul]

end TauCeti.Manifold
