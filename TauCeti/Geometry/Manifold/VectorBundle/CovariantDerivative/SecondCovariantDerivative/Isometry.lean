/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.Pullback

/-!
# Naturality of the second covariant derivative under local isometries

Let `f : M → N` be a local Riemannian isometry, `V'` a vector bundle over `N` with a smooth
connection `∇'` and `V` a vector bundle over `M` with a smooth connection `∇`. Let
`A x : V' (f x) → V x` be fibrewise linear maps that intertwine the connections: for every smooth
section `τ` of `V'`, the section `f^* τ = (x ↦ A x (τ (f x)))` satisfies

`∇ (f^* τ) x = A x ∘ ∇' τ (f x) ∘ df_x`.

Then the second covariant derivatives built with the Levi-Civita connections of `M` and `N` are
intertwined as well (`TauCeti.IsLocalRiemannianIsometry.secondCovariantDerivative_comp`):

`∇²(f^* σ)(u, v) = A x (∇'²σ(df_x u, df_x v))`.

The typical case is a group acting on a Riemannian manifold by isometries and on a bundle by
fibrewise linear maps, with an invariant connection: for `f = (g⁻¹ • ·)` and `A = Φ g`, the
section `f^* σ` is the section `σ` moved by `g`. The scalar case, a function `u` on `N` with the
trivial connections, is the naturality of the Hessian
(`TauCeti.IsLocalRiemannianIsometry.hessian_comp`).

## Main results

* `TauCeti.IsLocalRiemannianIsometry.secondCovariantDerivative_comp`: the second covariant
  derivative of a pulled-back section is the pullback of the second covariant derivative.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Proposition 5.13 (naturality of the Levi-Civita connection) and Chapter 4 (the second covariant
  derivative).
-/

public section

open Bundle FiberBundle Manifold VectorField CovariantDerivative
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.IsLocalRiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 E' (fun y : N ↦ TangentSpace J y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {V' : N → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ y, AddCommGroup (V' y)] [∀ y, Module ℝ (V' y)]
  [∀ y, TopologicalSpace (V' y)] [∀ y, IsTopologicalAddGroup (V' y)]
  [∀ y, ContinuousSMul ℝ (V' y)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  (cov' : _root_.CovariantDerivative J F' V') [ContMDiffCovariantDerivative cov' ∞]
  {f : M → N}

/-- **The second covariant derivative is natural under local Riemannian isometries.** Let
`f : M → N` be a local Riemannian isometry and `A x : V' (f x) → V x` fibrewise linear maps
intertwining smooth connections `∇` on `V` and `∇'` on `V'`: on every smooth section `τ` of `V'`,
`∇ (x ↦ A x (τ (f x))) x = A x ∘ ∇' τ (f x) ∘ df_x`. Then for a smooth section `σ` of `V'` whose
pullback `f^* σ = (x ↦ A x (σ (f x)))` is smooth, the second covariant derivatives built with the
Levi-Civita connections satisfy `∇²(f^* σ)(u, v) = A x (∇'²σ(df_x u, df_x v))`. -/
theorem secondCovariantDerivative_comp (hf : IsLocalRiemannianIsometry I J f)
    (A : ∀ x, V' (f x) →L[ℝ] V x)
    (hA : ∀ τ : Π y : N, V' y, CMDiff ∞ (T% τ) → ∀ x,
      cov (fun z ↦ A z (τ (f z))) x = A x ∘L cov' τ (f x) ∘L mfderiv I J f x)
    {σ : Π y : N, V' y} (hσ : CMDiff ∞ (T% σ)) (hAσ : CMDiff ∞ (T% fun x ↦ A x (σ (f x))))
    (x : M) (u v : TangentSpace I x) :
    cov.secondCovariantDerivative (leviCivitaConnection I M) (fun z ↦ A z (σ (f z))) x u v =
      A x (cov'.secondCovariantDerivative (leviCivitaConnection J N) σ (f x)
        (mfderiv I J f x u) (mfderiv I J f x v)) := by
  -- Extend `v` as the pullback of a smooth vector field `W` on `N`.
  obtain ⟨W, hW, rfl, -⟩ :=
    VectorField.exists_contMDiff_mpullback_apply_eq (hf.isInvertible_mfderiv x) v
  have hσ' : CMDiff (∞ + 1) (T% σ) := by simpa using hσ
  -- The section `τ = (y ↦ ∇'_{W y} σ)` of `V'` is smooth.
  have hτ : CMDiff ∞ (T% fun y ↦ cov' σ y (W y)) := cov'.contMDiff_apply hW hσ'
  -- `∇_{f^* W} (f^* σ)` is the pullback of `τ`.
  have hpull : (fun z ↦ cov (fun z ↦ A z (σ (f z))) z (mpullback I J f W z)) =
      fun z ↦ A z (cov' σ (f z) (W (f z))) := by
    funext z
    rw [hA σ hσ z, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hf.mfderiv_apply_mpullback]
  rw [secondCovariantDerivative_apply cov _ hAσ x (hf.contMDiff_mpullback hW) u,
    hf.mfderiv_apply_mpullback, secondCovariantDerivative_apply cov' _ hσ (f x) hW,
    hpull, hA _ hτ x, hA σ hσ x]
  simp only [ContinuousLinearMap.comp_apply, map_sub,
    hf.mfderiv_leviCivitaConnection_mpullback (hW.mdifferentiableAt (by simp))]

end TauCeti.IsLocalRiemannianIsometry
