/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Regularity of the covariant derivative of the gradient

The gradient of a `C^(n+2)` function has a `C^n` covariant derivative on an open set,
on a `C^(n+2)` Riemannian manifold with a `C^(n+1)` metric.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {n m k : ℕ∞ω} [IsManifold I m M]
  [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]

/-- The Levi–Civita covariant derivative `∇ grad f` of the gradient of a function that is
`C^(n+2)` on an open set is `C^n` there, on a `C^(n+2)` manifold with a `C^(n+1)` metric. -/
theorem contMDiffOn_leviCivitaConnection_mgradient (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) {f : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) (n + 2) f U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ (TangentSpace I y →L[ℝ] TangentSpace I y)) y
          (leviCivitaConnection I M (mgradient I f) y)) U := by
  have h2 : n + 1 + 1 = n + 2 := by rw [add_assoc, one_add_one_eq_two]
  have : IsManifold I (n + 1 + 1) M := IsManifold.of_le (n := m) (h2 ▸ hm)
  have : IsContMDiffRiemannianBundle I (n + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hk
  have hG : CMDiff[U] (n + 1) (T% (mgradient I f)) := fun y hy ↦
    (contMDiffAt_mgradient (n := n + 1)
      (by simpa only [h2] using hf.contMDiffAt (hU.mem_nhds hy))).contMDiffWithinAt
  exact contMDiffOn_leviCivitaConnection (I := I) hU hm hk hG

end TauCeti.Manifold
