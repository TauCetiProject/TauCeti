/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.ODE.BoundaryValue.Rellich
public import TauCeti.Analysis.ODE.BoundaryValue.Symmetric
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv

/-!
# The eigenbasis of the asymptotic operator of a chord

Let `X` be a finite-dimensional real inner product space with a skew-adjoint invertible operator
`J`, such as `ℂⁿ` with multiplication by `i`, and let `F₀` and `F₁` be subspaces of `X` isotropic
for `ω(u, v) = ⟪J u, v⟫`, such as two Lagrangian subspaces. For a `J`-symmetric coefficient `A`,
the operator

`B = J (d/dt - A) : (w, w') ↦ J (w' - A w)`

from the Sobolev space `TauCeti.PathSobolev.H1 F₀ F₁` of paths on `[0, 1]` with `w 0 ∈ F₀` and
`w 1 ∈ F₁` to `L²((0, 1], X)` is the asymptotic operator of the stationary Floer strip over a
chord from `F₀` to `F₁`, written in a unitary trivialization. This file shows that it is
diagonalizable with real eigenvalues bounded away from `0` when the chord is nondegenerate. It is
the strip counterpart of `TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul`
for loops.

Suppose that `w' - A w` is invertible, which for a continuous coefficient is the nondegeneracy of
the chord (`TauCeti.PathSobolev.isInvertible_boundaryValueOperator_iff`). Then `B` is invertible,
and its inverse followed by the value map `H1 F₀ F₁ → L²` is a compact (Rellich,
`TauCeti.PathSobolev.isCompactOperator_valueL`), symmetric
(`TauCeti.PathSobolev.inner_compLpL_comp_boundaryValueOperator_valueL`) and injective operator `K`
on `L²`. The spectral theorem for compact self-adjoint operators
(`ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero`) gives a Hilbert basis of
`L²((0, 1], X)` of eigenvectors of `K` with nonzero eigenvalues `μ`. They are the values of
elements of `H1 F₀ F₁`, which are eigenvectors of `B` with eigenvalues `λ = μ⁻¹`, and
`|λ| ≥ (‖K‖ + 1)⁻¹`. For `A = 0` and `J² = -1` an eigenvector of `B` for `λ` solves
`w' = -λ J w`, so when `F₀ ∩ F₁ = 0` and `dim F₀ + dim F₁ = dim X` it is a classical solution
(`TauCeti.PathSobolev.exists_hasDerivAt_and_valueL_ae_eq_of_derivL_eq`).

## Main results

* `TauCeti.PathSobolev.exists_hilbertBasis_compLpL_comp_boundaryValueOperator_eq_smul`: the
  orthonormal eigenbasis of `J (d/dt - A)` at a nondegenerate chord.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547 (the operator `J d/dt` with Lagrangian boundary conditions and its spectrum).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33 (the self-adjoint operators `J (d/dt) + S(t)` with Lagrangian boundary
  conditions).
-/

public section

noncomputable section

open Module.End MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

universe u

namespace TauCeti

namespace PathSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {F₀ F₁ : Submodule ℝ X}

/-- **The orthonormal eigenbasis of the asymptotic operator of a nondegenerate chord.** Let `J` be
skew-adjoint and invertible, let `F₀` and `F₁` be isotropic for `⟪J ·, ·⟫`, let the coefficient
`A` be `J`-symmetric, and let `w ↦ w' - A w` be invertible from `H1 F₀ F₁` onto `L²`. Then
`L²((0, 1], X)` has a Hilbert basis `b` of eigenvectors of `B = J (d/dt - A)`: each `b i` is the
value of some `x i ∈ H1 F₀ F₁` with `B (x i) = λ i • b i`, and the real eigenvalues satisfy
`c ≤ |λ i|` for a constant `c > 0`. -/
theorem exists_hilbertBasis_compLpL_comp_boundaryValueOperator_eq_smul [FiniteDimensional ℝ X]
    {J : X →L[ℝ] X} (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
    (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    {A : Lp (X →L[ℝ] X) ∞ μ₁}
    (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫)
    (hA : (boundaryValueOperator F₀ F₁ A).IsInvertible) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (Lp X 2 μ₁)) (x : ι → H1 F₀ F₁) (lam : ι → ℝ) (c : ℝ),
      0 < c ∧ ∀ i, valueL F₀ F₁ (x i) = b i ∧ c ≤ |lam i| ∧
        ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)) (x i) = lam i • b i := by
  have := FiniteDimensional.completeSpace ℝ X
  set B : H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁ := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)
    with hBdef
  obtain ⟨e, he⟩ := (hJinv.compLpL 2 μ₁).comp hA
  -- `R = B⁻¹`, and `K = R` followed by the value map is compact.
  set R : Lp X 2 μ₁ →L[ℝ] H1 F₀ F₁ := (e.symm : Lp X 2 μ₁ →L[ℝ] H1 F₀ F₁) with hR
  set K : Lp X 2 μ₁ →L[ℝ] Lp X 2 μ₁ := (valueL F₀ F₁).comp R with hK
  have hBR (y : Lp X 2 μ₁) : B (R y) = y := by
    rw [hBdef, ← he, hR]
    exact e.apply_symm_apply y
  have hKc : IsCompactOperator K := isCompactOperator_valueL.comp_clm R
  have hKs : (K : Lp X 2 μ₁ →ₗ[ℝ] Lp X 2 μ₁).IsSymmetric := fun y z ↦ by
    have h := inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm (R y) (R z)
    rw [← hBdef, hBR, hBR] at h
    simpa [hK] using h.symm
  have hKi : LinearMap.ker (K : Lp X 2 μ₁ →ₗ[ℝ] Lp X 2 μ₁) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun y hy ↦ ?_
    rw [← hBR y, show R y = 0 from valueL_injective (by simpa [hK] using hy), map_zero]
  obtain ⟨s, b, nu, hb, hnu0, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hKc hKs hKi
  -- An eigenvector `y` of `K` for `μ ≠ 0` is the value of `μ⁻¹ R y`, an eigenvector of `B` for
  -- `μ⁻¹`, and `|μ| ≤ ‖K‖` since `‖y‖ = 1`.
  refine ⟨s, b, fun i ↦ (nu i)⁻¹ • R i, fun i ↦ (nu i)⁻¹, (‖K‖ + 1)⁻¹, by positivity,
    fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · have h : K i = nu i • (i : Lp X 2 μ₁) := (hev i).apply_eq_smul
    rw [hK, ContinuousLinearMap.comp_apply] at h
    rw [hb, map_smul, h, smul_smul, inv_mul_cancel₀ (hnu0 i), one_smul]
  · have h : K i = nu i • (i : Lp X 2 μ₁) := (hev i).apply_eq_smul
    have hn : ‖(i : Lp X 2 μ₁)‖ = 1 := by
      rw [← hb]
      exact b.orthonormal.1 i
    have hle : |nu i| ≤ ‖K‖ := by
      simpa [h, norm_smul, hn] using K.le_opNorm i
    rw [abs_inv]
    exact inv_anti₀ (abs_pos.2 (hnu0 i)) (by linarith)
  · rw [map_smul, hBR, hb]

end PathSobolev

end TauCeti
