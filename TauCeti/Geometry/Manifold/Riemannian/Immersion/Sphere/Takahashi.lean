/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Laplacian

/-!
# Takahashi's equation for an isometric immersion

For a positive-dimensional Riemannian manifold of dimension `m` isometrically immersed in
Euclidean space, the mean curvature equation `H = -c f` is equivalent to the scalar equations
`Δ ⟪f, e⟫ = -(m c) ⟪f, e⟫` for all constant ambient vectors `e`. The round-sphere coefficient
in Takahashi's theorem is `c = 1 / r²` for a sphere of radius `r` centered at the origin.

Adapted from Giada Franz's [formalization in ColdingMinicozziTheory][source].

[source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/0895ff4e70ad4a59bc671ad8a4c1f46634e395e0/ForTauCeti/Geometry/Manifold/Riemannian/Immersion/Sphere/Takahashi.lean

## References

* T. Takahashi, *Minimal immersions of Riemannian manifolds*, J. Math. Soc. Japan 18 (1966),
  380–385, Theorem 3.
-/

public section

open Bundle Manifold Module
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

open CovariantDerivative Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : M → F}

/-- An isometric immersion of positive dimension `m` into a Euclidean space satisfies
`H = -c f` iff every linear coordinate of `f` satisfies `Δ ⟪f, e⟫ = -(m c) ⟪f, e⟫`. -/
theorem immersionMeanCurvatureVector_eq_neg_smul_iff
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    (hm : finrank ℝ E ≠ 0) (c : ℝ) :
    (∀ x, (immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x : F) =
      -c • f x) ↔
      ∀ (e : F) (x : M), laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x =
        -((finrank ℝ E : ℝ) * c) * ⟪f x, e⟫_ℝ := by
  let Hf (x : M) : F := immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x
  change (∀ x, Hf x = -c • f x) ↔ _
  have hcoord (x : M) (e : F) : laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x =
      finrank ℝ E * ⟪Hf x, e⟫_ℝ :=
    laplaceBeltrami_inner_eq_finrank_mul_inner_immersionMeanCurvatureVector (hf x) hg e
  simp_rw [hcoord]
  constructor
  · intro h e x
    rw [h x, real_inner_smul_left]
    ring
  · intro h x
    apply ext_inner_right ℝ
    intro e
    rw [real_inner_smul_left]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.2 hm : (finrank ℝ E : ℝ) ≠ 0)
    rw [h e x]
    ring

end TauCeti
