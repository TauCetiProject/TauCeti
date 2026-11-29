/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.HessianEquation
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Comparison
import Mathlib.Topology.Order.Compact

/-!
# Comparison of complex Hessian equation constants

At a maximum of the difference of two admissible potentials, their relative spectra are
ordered coordinatewise. The admissible function preserves this order and the common positive
density cancels. On a compact manifold, using the maximum of each difference identifies the
two constants.
-/

public section

open Complex Filter Module Set
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {χ : RoughForm 𝓘(ℝ, E) X ℝ 2}
  {Γ : Set (Fin (finrank ℂ E) → ℝ)} {f : (Fin (finrank ℂ E) → ℝ) → ℝ}
  {φ ψ F : X → ℝ} {c c' : ℝ}

namespace IsAdmissiblePotential

/-- At a local maximum of `ψ - φ`, the constant for `ψ` is at most the constant for `φ`. -/
theorem constant_le_of_isLocalMax_sub
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hψ : IsAdmissiblePotential κ χ Γ ψ)
    (hφ_eq : ∀ x, f (relEigenvalueFunction E κ χ φ x) = c * Real.exp (F x))
    (hψ_eq : ∀ x, f (relEigenvalueFunction E κ χ ψ x) = c' * Real.exp (F x))
    (hf : IsAdmissiblePair Γ f)
    (hΓ : ∀ μ ∈ Γ, ∀ d, (∀ i, 0 < d i) → μ + d ∈ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    {x : X} (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hmax : IsLocalMax (ψ - φ) x) : c' ≤ c := by
  have h := hκ.apply_relEigenvalueFunction_le_of_isLocalMax_sub hχ
    hφ.contMDiff.contMDiffAt hψ.contMDiff.contMDiffAt hmax hf hΓ
    (hψ.mem_cone x)
  rw [hψ_eq x, hφ_eq x] at h
  exact (mul_le_mul_iff_of_pos_right (Real.exp_pos (F x))).mp h

/-- Two admissible solutions with the same data on a compact manifold have the same constant
when the admissible cone is stable under strictly positive increments. -/
theorem constant_eq_of_add_mem [CompactSpace X] [Nonempty X]
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hψ : IsAdmissiblePotential κ χ Γ ψ)
    (hφ_eq : ∀ x, f (relEigenvalueFunction E κ χ φ x) = c * Real.exp (F x))
    (hψ_eq : ∀ x, f (relEigenvalueFunction E κ χ ψ x) = c' * Real.exp (F x))
    (hf : IsAdmissiblePair Γ f)
    (hΓ : ∀ μ ∈ Γ, ∀ d, (∀ i, 0 < d i) → μ + d ∈ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) : c = c' := by
  have hmax (w : X → ℝ) (hw : Continuous w) : ∃ x, IsLocalMax w x := by
    obtain ⟨x, _, hx⟩ :=
      isCompact_univ.exists_isMaxOn univ_nonempty hw.continuousOn
    exact ⟨x, hx.isLocalMax univ_mem⟩
  obtain ⟨x, hx⟩ := hmax (ψ - φ) (hψ.contMDiff.continuous.sub
    hφ.contMDiff.continuous)
  obtain ⟨y, hy⟩ := hmax (φ - ψ) (hφ.contMDiff.continuous.sub
    hψ.contMDiff.continuous)
  exact le_antisymm (hψ.constant_le_of_isLocalMax_sub hφ hψ_eq hφ_eq hf hΓ hκ (hχ y) hy)
    (hφ.constant_le_of_isLocalMax_sub hψ hφ_eq hψ_eq hf hΓ hκ (hχ x) hx)

/-- Two admissible solutions for the same admissible pair with convex cone have the same
constant on a compact complex manifold. -/
theorem constant_eq [CompactSpace X] [Nonempty X]
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hψ : IsAdmissiblePotential κ χ Γ ψ)
    (hφ_eq : ∀ x, f (relEigenvalueFunction E κ χ φ x) = c * Real.exp (F x))
    (hψ_eq : ∀ x, f (relEigenvalueFunction E κ χ ψ x) = c' * Real.exp (F x))
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) : c = c' :=
  hφ.constant_eq_of_add_mem hψ hφ_eq hψ_eq hf
    (fun _ hμ _ hd ↦ hf.isAdmissibleCone.add_mem_of_convex_of_forall_pos hconv hμ hd) hκ hχ

end IsAdmissiblePotential

namespace IsNormalizedSolution

/-- At a local maximum of `ψ - φ`, the constant for `ψ` is at most the constant for `φ`. -/
theorem constant_le_of_isLocalMax_sub
    (hφ : IsNormalizedSolution κ χ Γ f F c φ)
    (hψ : IsNormalizedSolution κ χ Γ f F c' ψ)
    (hf : IsAdmissiblePair Γ f)
    (hΓ : ∀ μ ∈ Γ, ∀ d, (∀ i, 0 < d i) → μ + d ∈ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    {x : X} (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hmax : IsLocalMax (ψ - φ) x) : c' ≤ c :=
  hφ.admissible.constant_le_of_isLocalMax_sub hψ.admissible hφ.equation hψ.equation hf hΓ hκ hχ hmax

/-- Two normalized solutions with the same data on a compact manifold have the same constant
when the admissible cone is stable under strictly positive increments. -/
theorem constant_eq_of_add_mem [CompactSpace X]
    (hφ : IsNormalizedSolution κ χ Γ f F c φ)
    (hψ : IsNormalizedSolution κ χ Γ f F c' ψ)
    (hf : IsAdmissiblePair Γ f)
    (hΓ : ∀ μ ∈ Γ, ∀ d, (∀ i, 0 < d i) → μ + d ∈ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) : c = c' := by
  let : Nonempty X := ⟨hφ.exists_eq_zero.choose⟩
  exact hφ.admissible.constant_eq_of_add_mem hψ.admissible hφ.equation hψ.equation hf hΓ hκ hχ

/-- Two normalized solutions for the same admissible pair with convex cone have the same
constant on a compact complex manifold. -/
theorem constant_eq [CompactSpace X]
    (hφ : IsNormalizedSolution κ χ Γ f F c φ)
    (hψ : IsNormalizedSolution κ χ Γ f F c' ψ)
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) : c = c' := by
  let : Nonempty X := ⟨hφ.exists_eq_zero.choose⟩
  exact hφ.admissible.constant_eq hψ.admissible hφ.equation hψ.equation hf hconv hκ hχ

end IsNormalizedSolution

end TauCeti
