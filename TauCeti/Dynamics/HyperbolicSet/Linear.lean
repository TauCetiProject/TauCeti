/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Uniqueness
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Hyperbolic fixed points of linear maps

For a real inner product space `F`, viewed as a manifold with its canonical Riemannian metric, a
continuous linear automorphism `A` is a `C¹` diffeomorphism (`A.toContDiffDiffeomorph 1`) whose
derivative is `A` at every point. The fixed point `0` is a hyperbolic set when `F` splits into
`A`-invariant complementary subspaces on which the forward and backward iterates of `A` contract at
a uniform exponential rate
(`ContinuousLinearEquiv.isHyperbolicSet_singleton_zero_toContDiffDiffeomorph`).
No nonempty set is hyperbolic when `A` has a real eigenvalue `±1`
(`ContinuousLinearEquiv.not_isHyperbolicSet_toContDiffDiffeomorph_of_apply_eq_smul`): the orbit
of an eigenvector under `A` and `A⁻¹` has constant norm. For every hyperbolic splitting of a set
for `A`, a vector is stable exactly when its forward orbit under `A` is bounded; if the set is also
mapped into itself by `A⁻¹`, a vector is unstable exactly when its backward orbit is bounded
(`ContinuousLinearEquiv.mem_stable_iff_exists_bound_norm_iterate`,
`ContinuousLinearEquiv.mem_unstable_iff_exists_bound_norm_iterate`).

These are partial linear instances of the criterion that a fixed point `p` of a diffeomorphism `f`
is hyperbolic exactly when `Df_p` has no eigenvalue of modulus `1`: the first produces a
hyperbolic set from an invariant splitting with exponential bounds, the second rules out
hyperbolicity for a real eigenvalue `±1`. Non-real eigenvalues of modulus `1` and the spectral form
of the criterion are not covered here. The diagonal maps `diag(2, 1/2)` and `diag(2, 1)` of `ℝ²`
are worked out in `TauCeti/Examples/Dynamics/HyperbolicSet/Linear/`.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Function Set TauCeti
open scoped Manifold ContDiff

namespace ContinuousLinearEquiv

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The norm of the derivative of an iterate of the diffeomorphism of `A`, applied to a tangent
vector, is the norm of the iterate of `A` applied to that vector. -/
theorem norm_mfderiv_iterate_toContDiffDiffeomorph_apply (A : F ≃L[ℝ] F) (n : ℕ∞ω) (k : ℕ)
    (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    ‖mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (⇑(A.toContDiffDiffeomorph n))^[k] x v‖ = ‖(⇑A)^[k] v‖ := by
  rw [coe_toContDiffDiffeomorph, ← coe_coe, ContinuousLinearMap.norm_mfderiv_iterate_apply,
    coe_coe]

/-- The norm of the derivative of an iterate of the inverse of the diffeomorphism of `A`, applied
to a tangent vector, is the norm of the iterate of `A⁻¹` applied to that vector. -/
theorem norm_mfderiv_iterate_toContDiffDiffeomorph_symm_apply (A : F ≃L[ℝ] F) (n : ℕ∞ω) (k : ℕ)
    (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    ‖mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (⇑(A.toContDiffDiffeomorph n).symm)^[k] x v‖ =
      ‖(⇑A.symm)^[k] v‖ := by
  rw [coe_toContDiffDiffeomorph_symm, ← coe_coe, ContinuousLinearMap.norm_mfderiv_iterate_apply,
    coe_coe]

/-- **The stable subspace of a linear map.** For every hyperbolic splitting of a set for `A`, a
vector is stable exactly when its forward orbit under `A` is bounded. -/
theorem mem_stable_iff_exists_bound_norm_iterate (A : F ≃L[ℝ] F) {Λ : Set F}
    (S : HyperbolicSplitting 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) Λ) (x : Λ)
    (v : TangentSpace 𝓘(ℝ, F) (x : F)) :
    v ∈ S.stable x ↔ ∃ B : ℝ, ∀ n : ℕ, ‖(⇑A)^[n] v‖ ≤ B := by
  simp only [S.mem_stable_iff_exists_bound_norm_mfderiv_iterate,
    norm_mfderiv_iterate_toContDiffDiffeomorph_apply]

/-- **The unstable subspace of a linear map.** For every hyperbolic splitting of a set mapped into
itself by `A⁻¹`, a vector is unstable exactly when its backward orbit under `A` is bounded. -/
theorem mem_unstable_iff_exists_bound_norm_iterate (A : F ≃L[ℝ] F) {Λ : Set F}
    (S : HyperbolicSplitting 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) Λ) (hΛ : MapsTo A.symm Λ Λ)
    (x : Λ) (v : TangentSpace 𝓘(ℝ, F) (x : F)) :
    v ∈ S.unstable x ↔ ∃ B : ℝ, ∀ n : ℕ, ‖(⇑A.symm)^[n] v‖ ≤ B := by
  simp only [S.mem_unstable_iff_exists_bound_norm_mfderiv_iterate
    (by rwa [coe_toContDiffDiffeomorph_symm]),
    norm_mfderiv_iterate_toContDiffDiffeomorph_symm_apply]

/-- **Hyperbolic linear fixed points.** If `F` splits into complementary `A`-invariant subspaces
`E^s` and `E^u` with `‖Aⁿ v‖ ≤ C λⁿ ‖v‖` on `E^s` and `‖A⁻ⁿ v‖ ≤ C λⁿ ‖v‖` on `E^u`, for some
`C > 0` and `0 < λ < 1`, then the fixed point `0` is a hyperbolic set of `A`. -/
theorem isHyperbolicSet_singleton_zero_toContDiffDiffeomorph (A : F ≃L[ℝ] F)
    {S U : Submodule ℝ F} (hSU : IsCompl S U) (hS : S.map (A : F →ₗ[ℝ] F) = S)
    (hU : U.map (A : F →ₗ[ℝ] F) = U) {C r : ℝ} (hC : 0 < C) (hr0 : 0 < r) (hr1 : r < 1)
    (hs : ∀ n : ℕ, ∀ v ∈ S, ‖(⇑A)^[n] v‖ ≤ C * r ^ n * ‖v‖)
    (hu : ∀ n : ℕ, ∀ v ∈ U, ‖(⇑A.symm)^[n] v‖ ≤ C * r ^ n * ‖v‖) :
    IsHyperbolicSet 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) {0} := by
  -- The canonical metric of `F` is analytic (`IsContMDiffRiemannianBundle.vectorSpace`), hence
  -- continuous.
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := ω)
    (F := F) (V := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)
  refine .mk isCompact_singleton (by simp) ?_
  exact
    { C := C
      rate := r
      stable _ := S
      unstable _ := U
      mapsTo := by simp [MapsTo]
      C_pos := hC
      rate_pos := hr0
      rate_lt_one := hr1
      isCompl _ := hSU
      map_stable x := by rw [mfderiv_toContDiffDiffeomorph]; exact hS
      map_unstable x := by rw [mfderiv_toContDiffDiffeomorph]; exact hU
      norm_stable_le x n v hv := by
        rw [norm_mfderiv_iterate_toContDiffDiffeomorph_apply, norm_tangentSpace_vectorSpace,
          NormedSpace.fromTangentSpace_apply]
        exact hs n v hv
      norm_unstable_le x n v hv := by
        rw [norm_mfderiv_iterate_toContDiffDiffeomorph_symm_apply, norm_tangentSpace_vectorSpace,
          NormedSpace.fromTangentSpace_apply]
        exact hu n v hv }

/-- **A real eigenvalue `±1` prevents hyperbolicity.** If `A v = c v` for some `v ≠ 0` and
`|c| = 1`, then no nonempty set is a hyperbolic set of `A`: at every point the derivative orbit of
`v` under `A` and `A⁻¹` has constant norm. -/
theorem not_isHyperbolicSet_toContDiffDiffeomorph_of_apply_eq_smul (A : F ≃L[ℝ] F)
    {Λ : Set F} (hΛ : Λ.Nonempty) {v : F} (hv : v ≠ 0) {c : ℝ} (hc : |c| = 1) (hAv : A v = c • v) :
    ¬ IsHyperbolicSet 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) Λ := by
  intro h
  obtain ⟨x, hx⟩ := hΛ
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hA : Module.End.HasEigenvector (A : F →ₗ[ℝ] F) c v :=
    Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hAv, hv⟩
  have hA' : Module.End.HasEigenvector (A.symm : F →ₗ[ℝ] F) c⁻¹ v :=
    Module.End.hasEigenvector_iff.2
      ⟨Module.End.mem_eigenspace_iff.2 (by simp [A.symm_apply_eq, hAv, smul_smul, hc0]), hv⟩
  have hfwd (n : ℕ) : (⇑A)^[n] v = c ^ n • v := by
    simpa [FunLike.coe_pow_eq_iterate] using hA.pow_apply n
  have hbwd (n : ℕ) : (⇑A.symm)^[n] v = c⁻¹ ^ n • v := by
    simpa [FunLike.coe_pow_eq_iterate] using hA'.pow_apply n
  refine hv (h.eq_zero_of_forall_norm_mfderiv_iterate_le hx (v := v) (B := ‖v‖)
    (fun n ↦ ?_) (fun n ↦ ?_))
  · rw [norm_mfderiv_iterate_toContDiffDiffeomorph_apply _ _ n x v, hfwd]
    simp [norm_smul, hc]
  · rw [norm_mfderiv_iterate_toContDiffDiffeomorph_symm_apply _ _ n x v, hbwd]
    simp [norm_smul, hc]

end ContinuousLinearEquiv
