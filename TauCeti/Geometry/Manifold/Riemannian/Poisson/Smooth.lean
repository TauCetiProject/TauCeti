/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Solvability
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H2
import TauCeti.Geometry.Manifold.DifferentialOperator.SelfAdjointLaplaceType

/-!
# Smooth solutions of the Poisson equation on a closed Riemannian manifold

Let `M` be a compact manifold without boundary modelled on `ℝⁿ`, with a smooth Riemannian metric,
its Laplace–Beltrami operator `Δ = div grad` (`TauCeti.smoothLaplaceBeltrami`) and its Riemannian
volume `dV`. This file shows that for a smooth function `f` the Poisson equation `Δu = f` has a
smooth solution `u` exactly when `f` is `L²`-orthogonal to the harmonic functions:

`(∃ u, Δu = f) ↔ ∀ v, Δv = 0 → ∫ v f dV = 0`

(`TauCeti.exists_smoothLaplaceBeltrami_eq_iff`). The condition is necessary by Green's second
identity, `∫ (Δv) u dV = ∫ v Δu dV` (`TauCeti.isFormalTranspose_smoothLaplaceBeltrami`).
It is sufficient by the solvability of elliptic equations on a compact manifold
(`TauCeti.IsClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero`), applied to the
complexification of `-Δ`, an elliptic classical pseudodifferential operator of order `2`
(`TauCeti.isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami`) that is formally
self-adjoint for `dV` (`TauCeti.integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami`): a
complex harmonic function has harmonic real and imaginary parts, and the real part of a complex
smooth solution solves the real equation.

On a connected manifold the harmonic functions are the constants, and the condition is `∫ f dV = 0`.
The weak form of this statement, for `f ∈ L²(M)` and weak solutions in `H¹(M)`, is
`TauCeti.Manifold.SobolevH1.exists_forall_dirichletForm_eq_iff`; the statement here produces a
smooth solution of a smooth equation, as needed to solve `Δu = f` with forms built from `u`.

## Main results

* `TauCeti.exists_smoothLaplaceBeltrami_eq_iff`: `Δu = f` has a smooth solution exactly when `f`
  is orthogonal to the harmonic functions.

## References

* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), Theorem 4.7.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

attribute [local instance] Manifold.SobolevH1.instIsContinuousRiemannianBundleOfContMDiffInfty

/-- **Smooth solvability of the Poisson equation.** On a compact manifold without boundary with a
smooth Riemannian metric, the equation `Δu = f` for the Laplace–Beltrami operator `Δ` and a smooth
function `f` has a smooth solution `u` exactly when `∫ v f dV = 0` for every smooth harmonic
function `v`, `dV` being the Riemannian volume. -/
theorem exists_smoothLaplaceBeltrami_eq_iff (f : C^∞⟮I₀, M; ℝ⟯) :
    (∃ u, smoothLaplaceBeltrami I₀ M u = f) ↔
      ∀ v, smoothLaplaceBeltrami I₀ M v = 0 → ∫ x, v x * f x ∂riemannianVolume I₀ M = 0 := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · -- By Green's second identity `∫ (Δv) u dV = ∫ v Δu dV`.
    rintro ⟨u, rfl⟩ v hv
    have hgreen := isFormalTranspose_smoothLaplaceBeltrami.integral_mul_eq (I := I₀) (M := M)
      (f := v) (g := u) (.inl (isClosed_tsupport _).isCompact)
    rw [← hgreen, hv]
    simp
  have hint (g : C^∞⟮I₀, M; ℝ⟯) : Integrable (fun x ↦ g x * f x) (riemannianVolume I₀ M) :=
    (g.contMDiff.continuous.mul f.contMDiff.continuous).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  -- The complexification of `-f` is orthogonal to the complex harmonic functions `v`, since the
  -- real and imaginary parts of `v` are harmonic.
  have hcompat (v : C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯)
      (hv : ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami I₀ M) v = 0) :
      ∫ x, ⟪v x, ContMDiffMap.ofReal (-f) x⟫_ℂ ∂riemannianVolume I₀ M = 0 := by
    have hv' := DFunLike.congr_fun hv
    have hre : smoothLaplaceBeltrami I₀ M v.re = 0 := by
      ext x
      simpa using congrArg Complex.re (hv' x)
    have him : smoothLaplaceBeltrami I₀ M v.im = 0 := by
      ext x
      simpa using congrArg Complex.im (hv' x)
    -- `∫ ⟪v, -f⟫ dV = -∫ (Re v) f dV + i ∫ (Im v) f dV`.
    have hpt (x : M) : ⟪v x, ContMDiffMap.ofReal (-f) x⟫_ℂ =
        ((-(v.re x * f x) : ℝ) : ℂ) + ((v.im x * f x : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    simp_rw [hpt]
    rw [integral_add (hint v.re).neg.ofReal ((hint v.im).ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, integral_neg, hf _ hre, hf _ him]
    simp
  -- Solve `-Δ u = -f` for complex functions, and take the real part.
  obtain ⟨u, hu⟩ := (isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami
    |>.exists_eq_iff_forall_integral_inner_eq_zero hasSmoothPositiveDensity_riemannianVolume
      integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami
      (ContMDiffMap.ofReal (-f))).2 hcompat
  refine ⟨u.re, ContMDiffMap.ext fun x ↦ ?_⟩
  simpa using congrArg Complex.re (DFunLike.congr_fun hu x)

end TauCeti
