/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Decomposition
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.ExteriorSquare
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Ordered eigenvalues of the curvature operator and of the Ricci endomorphism

For an algebraic curvature tensor `r` on a finite-dimensional real inner product space `V`, the
curvature operator `curvatureEndomorphism r` on `⋀[ℝ]^2 V` and the Ricci endomorphism
`ricciEndomorphism r` on `V` are symmetric, so each has a decreasing list of eigenvalues. This
file names the two lists, as functions on the space of algebraic curvature tensors, and proves
that they are continuous and invariant under pullback along linear isometric equivalences, in
particular under the orthogonal group of `V`.

Continuity is Weyl's perturbation bound for symmetric operators
(`LinearMap.IsSymmetric.continuous_eigenvalues`): both operators depend linearly on `r`.
Invariance holds because the pulled-back operators are conjugate to the original ones
(`LinearMap.IsSymmetric.eigenvalues_eq_of_comp_eq`).

## Main definitions

* `TauCeti.FourTensor.curvatureOperatorEigenvalues`: the decreasing eigenvalues of the curvature
  operator of an algebraic curvature tensor.
* `TauCeti.FourTensor.ricciEigenvalues`: the decreasing eigenvalues of its Ricci endomorphism.

## Main results

* `TauCeti.FourTensor.continuous_curvatureOperatorEigenvalues`,
  `TauCeti.FourTensor.continuous_ricciEigenvalues`: the ordered eigenvalues are continuous.
* `TauCeti.FourTensor.curvatureOperatorEigenvalues_algebraicCurvaturePullback`,
  `TauCeti.FourTensor.ricciEigenvalues_algebraicCurvaturePullback`: they are invariant under
  linear isometric equivalences.

## References

* R. Bhatia, *Matrix Analysis*, Springer (1997), Chapter III (Weyl's perturbation bound).
* B. Chow, P. Lu, L. Ni, *Hamilton's Ricci Flow*, AMS (2006), Section 6.3 (the curvature operator
  and its eigenvalues).
-/

public section

open Module
open scoped RealInnerProductSpace

namespace TauCeti.FourTensor

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {m n : ℕ}

/-- The curvature operator of an element of the space of algebraic curvature tensors is
symmetric. -/
theorem isSymmetric_curvatureEndomorphism_coe (r : algebraicCurvatureSubmodule V) :
    (curvatureEndomorphism r.val).IsSymmetric :=
  (mem_algebraicCurvatureSubmodule.mp r.property).isSymmetric_curvatureEndomorphism

/-- The Ricci endomorphism of an element of the space of algebraic curvature tensors is
symmetric. -/
theorem isSymmetric_ricciEndomorphism_coe (r : algebraicCurvatureSubmodule V) :
    (ricciEndomorphism r.val).IsSymmetric :=
  (mem_algebraicCurvatureSubmodule.mp r.property).isSymmetric_ricciEndomorphism

/-- The eigenvalues of the curvature operator of an algebraic curvature tensor, in decreasing
order. -/
noncomputable def curvatureOperatorEigenvalues (hm : finrank ℝ (⋀[ℝ]^2 V) = m)
    (r : algebraicCurvatureSubmodule V) : Fin m → ℝ :=
  (isSymmetric_curvatureEndomorphism_coe r).eigenvalues hm

/-- The eigenvalues of the Ricci endomorphism of an algebraic curvature tensor, in decreasing
order. -/
noncomputable def ricciEigenvalues (hn : finrank ℝ V = n) (r : algebraicCurvatureSubmodule V) :
    Fin n → ℝ :=
  (isSymmetric_ricciEndomorphism_coe r).eigenvalues hn

/-- Definition of `curvatureOperatorEigenvalues`. -/
theorem curvatureOperatorEigenvalues_def (hm : finrank ℝ (⋀[ℝ]^2 V) = m)
    (r : algebraicCurvatureSubmodule V) :
    curvatureOperatorEigenvalues hm r = (isSymmetric_curvatureEndomorphism_coe r).eigenvalues hm :=
  (rfl)

/-- Definition of `ricciEigenvalues`. -/
theorem ricciEigenvalues_def (hn : finrank ℝ V = n) (r : algebraicCurvatureSubmodule V) :
    ricciEigenvalues hn r = (isSymmetric_ricciEndomorphism_coe r).eigenvalues hn :=
  (rfl)

/-- The ordered eigenvalues of the curvature operator are decreasing. -/
theorem curvatureOperatorEigenvalues_antitone (hm : finrank ℝ (⋀[ℝ]^2 V) = m)
    (r : algebraicCurvatureSubmodule V) : Antitone (curvatureOperatorEigenvalues hm r) :=
  LinearMap.IsSymmetric.eigenvalues_antitone _ hm

/-- The ordered eigenvalues of the Ricci endomorphism are decreasing. -/
theorem ricciEigenvalues_antitone (hn : finrank ℝ V = n) (r : algebraicCurvatureSubmodule V) :
    Antitone (ricciEigenvalues hn r) :=
  LinearMap.IsSymmetric.eigenvalues_antitone _ hn

/-- The ordered eigenvalues of the curvature operator depend continuously on the algebraic
curvature tensor. -/
theorem continuous_curvatureOperatorEigenvalues (hm : finrank ℝ (⋀[ℝ]^2 V) = m) :
    Continuous (curvatureOperatorEigenvalues (V := V) hm) := by
  let L : FourTensor V →ₗ[ℝ] (⋀[ℝ]^2 V) →L[ℝ] ⋀[ℝ]^2 V :=
    (LinearMap.toContinuousLinearMap : ((⋀[ℝ]^2 V) →ₗ[ℝ] ⋀[ℝ]^2 V) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      curvatureEndomorphism
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) L
  have hc : Continuous fun r : algebraicCurvatureSubmodule V =>
      LinearMap.toContinuousLinearMap (curvatureEndomorphism r.val) := hL.comp continuous_subtypeVal
  exact LinearMap.IsSymmetric.continuous_eigenvalues isSymmetric_curvatureEndomorphism_coe hc hm

/-- The ordered eigenvalues of the Ricci endomorphism depend continuously on the algebraic
curvature tensor. -/
theorem continuous_ricciEigenvalues (hn : finrank ℝ V = n) :
    Continuous (ricciEigenvalues (V := V) hn) := by
  let L : FourTensor V →ₗ[ℝ] (V) →L[ℝ] V :=
    (LinearMap.toContinuousLinearMap : ((V) →ₗ[ℝ] V) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      ricciEndomorphism
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) L
  have hc : Continuous fun r : algebraicCurvatureSubmodule V =>
      LinearMap.toContinuousLinearMap (ricciEndomorphism r.val) := hL.comp continuous_subtypeVal
  exact LinearMap.IsSymmetric.continuous_eigenvalues isSymmetric_ricciEndomorphism_coe hc hn

/-- The ordered eigenvalues of the curvature operator are invariant under pullback along a linear
isometric equivalence, in particular under the orthogonal group. -/
theorem curvatureOperatorEigenvalues_algebraicCurvaturePullback (e : W ≃ₗᵢ[ℝ] V)
    (hm : finrank ℝ (⋀[ℝ]^2 V) = m) (hm' : finrank ℝ (⋀[ℝ]^2 W) = m)
    (r : algebraicCurvatureSubmodule V) :
    curvatureOperatorEigenvalues hm'
        (algebraicCurvaturePullback e.toLinearIsometry.toContinuousLinearMap r) =
      curvatureOperatorEigenvalues hm r :=
  LinearMap.IsSymmetric.eigenvalues_eq_of_comp_eq (isSymmetric_curvatureEndomorphism_coe _) hm'
    (isSymmetric_curvatureEndomorphism_coe r) hm
    (f := exteriorPower.map 2 e.toLinearIsometry.toLinearMap)
    ((exteriorPower.map 2 e.toLinearIsometry.toLinearMap).isometryOfInner
      (exteriorPower.inner_map_map e.toLinearIsometry)).injective
    (by rw [coe_algebraicCurvaturePullback]
        exact e.map_comp_curvatureEndomorphism_compContinuousLinearMap r.val)

/-- The ordered eigenvalues of the Ricci endomorphism are invariant under pullback along a linear
isometric equivalence, in particular under the orthogonal group. -/
theorem ricciEigenvalues_algebraicCurvaturePullback (e : W ≃ₗᵢ[ℝ] V) (hn : finrank ℝ V = n)
    (hn' : finrank ℝ W = n) (r : algebraicCurvatureSubmodule V) :
    ricciEigenvalues hn'
        (algebraicCurvaturePullback e.toLinearIsometry.toContinuousLinearMap r) =
      ricciEigenvalues hn r :=
  LinearMap.IsSymmetric.eigenvalues_eq_of_comp_eq (isSymmetric_ricciEndomorphism_coe _) hn'
    (isSymmetric_ricciEndomorphism_coe r) hn (f := e.toLinearIsometry.toLinearMap) e.injective
    (by rw [coe_algebraicCurvaturePullback]
        exact e.comp_ricciEndomorphism_compContinuousLinearMap r.val)

end TauCeti.FourTensor
