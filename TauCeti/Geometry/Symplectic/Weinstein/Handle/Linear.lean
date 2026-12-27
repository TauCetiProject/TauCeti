/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Basic
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Linear
public import TauCeti.Geometry.Symplectic.Weinstein.Handle.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Morse.SpectralSplitting
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.ExponentialDichotomy.StableSubspace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Hyperbolic linear Liouville fields are Weinstein handles

Let `ω` be a linear symplectic form on a finite-dimensional real inner product space `E` and
`x ↦ A x` a linear Liouville field of `ω`. If `A` has a Lyapunov form, a symmetric operator `S` with
`c ‖v‖² ≤ ⟪S (A v), v⟫` for some `c > 0`, then the field is gradient-like for the quadratic function
`φ x = ⟪S x, x⟫ / 2` and the flat metric, since `dφ(A x) = ⟪S (A x), x⟫`. So it is a Weinstein
handle at the origin (`TauCeti.SymplecticForm.IsLinearLiouvilleField.isWeinsteinHandleAt`). Its
index, the number of negative eigenvalues of `S`, is the dimension of the stable subspace of `A` by
the inertia theorem of Ostrowski and Schneider.

An operator on a finite-dimensional space has a Lyapunov form exactly when it is hyperbolic, that
is, has no eigenvalue on the imaginary axis
(`ContinuousLinearMap.hasLyapunovForm_iff_forall_eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul`).

## References

* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Chapter 11.
-/

public section

open Bundle Module
open scoped InnerProductSpace Manifold

namespace TauCeti.SymplecticForm.IsLinearLiouvilleField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ω : SymplecticForm E} {A : E →L[ℝ] E}

/-- **A linear Liouville field with a Lyapunov form is a Weinstein handle** at the origin, for the
flat metric. The index is the dimension of the stable subspace, the core of the handle. -/
theorem isWeinsteinHandleAt (h : ω.IsLinearLiouvilleField A) (hA : A.HasLyapunovForm) :
    IsWeinsteinHandleAt ω.constSmooth (ω.linearPrimitive A) (fun x : E ↦ A x) 0
      (finrank ℝ A.stableSubspace) := by
  obtain ⟨S, hS, c, hc, hcS⟩ := ContinuousLinearMap.hasLyapunovForm_iff.1 hA
  obtain ⟨α, hα, hgap⟩ :=
    ContinuousLinearMap.exists_pos_forall_mul_norm_le_norm_apply_of_forall_le_inner hS hc hcS
  have hSinv : S.IsInvertible := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
    rfl).2 (ContinuousLinearMap.hasLyapunovForm_of_isSymmetric hS hα hgap).injective
  refine ⟨ω.isNondegenerate_constSmooth, h.mextDeriv_linearPrimitive,
    ω.constSmooth_interior_continuousLinearMap A, map_zero A, fun x ↦ ⟪S x, x⟫_ℝ / 2,
    ((S.contDiff.inner ℝ contDiff_id).div_const 2).contMDiff.contMDiffAt,
    isManifoldNondegenerateCriticalPoint_modelSpace_iff.2
      (hS.isNondegenerateCriticalPoint_inner_apply_self_div_two hSinv), ?_,
    c / (‖A‖ ^ 2 + ‖S‖ ^ 2 + 1), by positivity, .of_forall fun x ↦ ?_⟩
  · rw [manifoldMorseIndex_modelSpace, hS.morseIndex_inner_apply_self_div_two,
      ContinuousLinearMap.finrank_stableSubspace_eq_finrank_pointSpectralSubspace_Iio hS hc hcS]
  have hd (v : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun y : E ↦ ⟪S y, y⟫_ℝ / 2) x v = ⟪S x, v⟫_ℝ := by
    rw [mvfderiv_eq_fderiv_apply, (hS.hasGradientAt_inner_apply_self_div_two x).hasFDerivAt.fderiv]
    exact InnerProductSpace.toDual_apply_apply ..
  let Z : TangentSpace 𝓘(ℝ, E) x := A x
  have hZ : ‖Z‖ ≤ ‖A‖ * ‖x‖ := by
    rw [norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply]
    exact A.le_opNorm x
  have hφ : ‖mvfderiv 𝓘(ℝ, E) (fun y : E ↦ ⟪S y, y⟫_ℝ / 2) x‖ ≤ ‖S‖ * ‖x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hd, norm_tangentSpace_vectorSpace]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg _))
  calc c / (‖A‖ ^ 2 + ‖S‖ ^ 2 + 1) *
        (‖Z‖ ^ 2 + ‖mvfderiv 𝓘(ℝ, E) (fun y : E ↦ ⟪S y, y⟫_ℝ / 2) x‖ ^ 2)
      ≤ c / (‖A‖ ^ 2 + ‖S‖ ^ 2 + 1) * ((‖A‖ * ‖x‖) ^ 2 + (‖S‖ * ‖x‖) ^ 2) := by gcongr
    _ = c * ‖x‖ ^ 2 * ((‖A‖ ^ 2 + ‖S‖ ^ 2) / (‖A‖ ^ 2 + ‖S‖ ^ 2 + 1)) := by ring
    _ ≤ c * ‖x‖ ^ 2 := by
      refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 ?_)
      linarith
    _ ≤ ⟪S (A x), x⟫_ℝ := hcS x
    _ = mvfderiv 𝓘(ℝ, E) (fun y : E ↦ ⟪S y, y⟫_ℝ / 2) x Z := by
      rw [hd, hS.apply_clm, real_inner_comm]

end TauCeti.SymplecticForm.IsLinearLiouvilleField
