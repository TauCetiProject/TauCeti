/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Uniqueness
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Bounded orbits and hyperbolic fixed points of linear maps

A tangent vector over a hyperbolic set whose forward and backward derivative orbits are both
bounded is zero (`TauCeti.HyperbolicSplitting.eq_zero_of_forall_norm_mfderiv_iterate_le`,
`TauCeti.IsHyperbolicSet.eq_zero_of_forall_norm_mfderiv_iterate_le`): it is stable and unstable
by the characterisation of the splitting. In particular a set containing a point with such a
nonzero vector is not hyperbolic.

For a real inner product space `F`, viewed as a manifold with its canonical Riemannian metric
(continuous: `TauCeti.instIsContinuousRiemannianBundleTangentSpaceVectorSpace`), a continuous
linear automorphism `A` is a `C¹` diffeomorphism (`TauCeti.linearDiffeomorph`) whose derivative is
`A` at every point. The fixed point `0` is a hyperbolic set when `F` splits into `A`-invariant
complementary subspaces on which the forward and backward iterates of `A` contract at a uniform
exponential rate (`TauCeti.isHyperbolicSet_singleton_zero_linearDiffeomorph`), and it is not
hyperbolic when `A` has a real eigenvalue `±1`
(`TauCeti.not_isHyperbolicSet_singleton_zero_linearDiffeomorph`).

These are the linear case of the fixed-point criterion of §7.1 of the
HyperbolicDynamicsAndThermodynamicFormalism roadmap. The Checks `diag(2, 1/2)` and `diag(2, 1)` on
`ℝ²` are in `TauCeti/Examples/Dynamics/HyperbolicSet/Linear.lean`.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold

namespace TauCeti

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

/-- **A vector with bounded two-sided derivative orbit vanishes.** Over a set mapped into itself
by `f⁻¹`, a tangent vector whose forward and backward derivative orbits are bounded lies in both
`E^s` and `E^u`, so it is zero. -/
theorem HyperbolicSplitting.eq_zero_of_forall_norm_mfderiv_iterate_le
    (S : HyperbolicSplitting I f Λ) (hf : MapsTo f.symm Λ Λ) (x : Λ)
    {v : TangentSpace I (x : M)} {B : ℝ} (hfwd : ∀ n : ℕ, ‖mfderiv I I (⇑f)^[n] x v‖ ≤ B)
    (hbwd : ∀ n : ℕ, ‖mfderiv I I (⇑f.symm)^[n] x v‖ ≤ B) : v = 0 :=
  (Submodule.disjoint_def.1 (S.isCompl x).disjoint) v
    ((S.mem_stable_iff_exists_bound_norm_mfderiv_iterate x v).2 ⟨B, hfwd⟩)
    ((S.mem_unstable_iff_exists_bound_norm_mfderiv_iterate hf x v).2 ⟨B, hbwd⟩)

/-- Over a hyperbolic set, a tangent vector whose forward and backward derivative orbits are
bounded is zero. -/
theorem IsHyperbolicSet.eq_zero_of_forall_norm_mfderiv_iterate_le [IsManifold I 1 M]
    (h : IsHyperbolicSet I f Λ) {x : M} (hx : x ∈ Λ) {v : TangentSpace I x} {B : ℝ}
    (hfwd : ∀ n : ℕ, ‖mfderiv I I (⇑f)^[n] x v‖ ≤ B)
    (hbwd : ∀ n : ℕ, ‖mfderiv I I (⇑f.symm)^[n] x v‖ ≤ B) : v = 0 :=
  h.nonempty_hyperbolicSplitting.some.eq_zero_of_forall_norm_mfderiv_iterate_le h.mapsTo_symm
    ⟨x, hx⟩ hfwd hbwd

end General

section Linear

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The canonical Riemannian metric of a real inner product space varies continuously. -/
instance instIsContinuousRiemannianBundleTangentSpaceVectorSpace :
    IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  ⟨⟨(riemannianMetricVectorSpace F).inner, (riemannianMetricVectorSpace F).contMDiff.continuous,
    fun _ _ _ ↦ rfl⟩⟩

/-- A continuous linear automorphism of a real inner product space, as a `C¹` diffeomorphism. -/
@[expose]
def linearDiffeomorph (A : F ≃L[ℝ] F) : F ≃ₘ^1⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F where
  toEquiv := A.toLinearEquiv.toEquiv
  contMDiff_toFun := A.contDiff.contMDiff
  contMDiff_invFun := A.symm.contDiff.contMDiff

@[simp]
theorem coe_linearDiffeomorph (A : F ≃L[ℝ] F) : ⇑(linearDiffeomorph A) = ⇑(A : F →L[ℝ] F) :=
  rfl

@[simp]
theorem coe_linearDiffeomorph_symm (A : F ≃L[ℝ] F) :
    ⇑(linearDiffeomorph A).symm = ⇑(A.symm : F →L[ℝ] F) :=
  rfl

/-- The derivative of an iterate of a continuous linear map is the corresponding power. -/
theorem mfderiv_iterate_continuousLinearMap (A : F →L[ℝ] F) (n : ℕ) (x : F) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (⇑A)^[n] x = A ^ n := by
  rw [← FunLike.coe_pow_eq_iterate, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

/-- The norm of a tangent vector of an inner product space is its norm in the space. -/
theorem norm_tangentSpace_eq (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    ‖v‖ = @norm F _ v :=
  norm_tangentSpace_vectorSpace

/-- The derivative of an iterate of a continuous linear map, applied to a tangent vector. -/
theorem mfderiv_iterate_continuousLinearMap_apply (A : F →L[ℝ] F) (n : ℕ) (x : F)
    (v : TangentSpace 𝓘(ℝ, F) x) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (⇑A)^[n] x v = (⇑A)^[n] v := by
  rw [mfderiv_iterate_continuousLinearMap]
  exact congrFun (FunLike.coe_pow_eq_iterate A n) v

/-- The norm of the derivative of an iterate of a continuous linear map, applied to a tangent
vector, is the norm of the iterate in the space. -/
theorem norm_mfderiv_iterate_continuousLinearMap_apply (A : F →L[ℝ] F) (n : ℕ) (x : F)
    (v : TangentSpace 𝓘(ℝ, F) x) :
    ‖mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (⇑A)^[n] x v‖ = @norm F _ ((⇑A)^[n] v) :=
  (norm_tangentSpace_eq _ _).trans (congrArg _ (mfderiv_iterate_continuousLinearMap_apply A n x v))

/-- **Hyperbolic linear fixed points.** If `F` splits into complementary `A`-invariant subspaces
`E^s` and `E^u` with `‖Aⁿ v‖ ≤ C λⁿ ‖v‖` on `E^s` and `‖A⁻ⁿ v‖ ≤ C λⁿ ‖v‖` on `E^u`, for some
`C > 0` and `0 < λ < 1`, then the fixed point `0` is a hyperbolic set of `A`. -/
theorem isHyperbolicSet_singleton_zero_linearDiffeomorph (A : F ≃L[ℝ] F)
    {S U : Submodule ℝ F} (hSU : IsCompl S U) (hS : S.map (A : F →ₗ[ℝ] F) = S)
    (hU : U.map (A : F →ₗ[ℝ] F) = U) {C r : ℝ} (hC : 0 < C) (hr0 : 0 < r) (hr1 : r < 1)
    (hs : ∀ n : ℕ, ∀ v ∈ S, ‖(⇑A)^[n] v‖ ≤ C * r ^ n * ‖v‖)
    (hu : ∀ n : ℕ, ∀ v ∈ U, ‖(⇑A.symm)^[n] v‖ ≤ C * r ^ n * ‖v‖) :
    IsHyperbolicSet 𝓘(ℝ, F) (linearDiffeomorph A) {0} := by
  have hd (x : F) : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (linearDiffeomorph A) x = (A : F →L[ℝ] F) := by
    rw [coe_linearDiffeomorph, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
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
      map_stable x := by rw [hd]; exact hS
      map_unstable x := by rw [hd]; exact hU
      norm_stable_le x n v hv := by
        rw [coe_linearDiffeomorph, norm_mfderiv_iterate_continuousLinearMap_apply,
          norm_tangentSpace_eq]
        exact hs n v hv
      norm_unstable_le x n v hv := by
        rw [coe_linearDiffeomorph_symm, norm_mfderiv_iterate_continuousLinearMap_apply,
          norm_tangentSpace_eq]
        exact hu n v hv }

/-- **A real eigenvalue `±1` prevents hyperbolicity.** If `A v = c v` for some `v ≠ 0` and
`|c| = 1`, then the fixed point `0` is not a hyperbolic set of `A`: the orbit of `v` under `A`
and `A⁻¹` has constant norm. -/
theorem not_isHyperbolicSet_singleton_zero_linearDiffeomorph (A : F ≃L[ℝ] F) {v : F}
    (hv : v ≠ 0) {c : ℝ} (hc : |c| = 1) (hAv : A v = c • v) :
    ¬ IsHyperbolicSet 𝓘(ℝ, F) (linearDiffeomorph A) {0} := by
  intro h
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hAv' : A.symm v = c⁻¹ • v := by
    rw [A.symm_apply_eq, map_smul, hAv, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hfwd (n : ℕ) : (⇑A)^[n] v = c ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, map_smul, hAv, smul_smul, pow_succ]
  have hbwd (n : ℕ) : (⇑A.symm)^[n] v = c⁻¹ ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, map_smul, hAv', smul_smul, pow_succ]
  refine hv (h.eq_zero_of_forall_norm_mfderiv_iterate_le (x := 0) rfl (v := v) (B := ‖v‖)
    (fun n ↦ ?_) (fun n ↦ ?_))
  · rw [coe_linearDiffeomorph]
    refine (norm_mfderiv_iterate_continuousLinearMap_apply (A : F →L[ℝ] F) n 0 v).trans_le ?_
    change ‖(⇑A)^[n] v‖ ≤ ‖v‖
    rw [hfwd, norm_smul, norm_pow, Real.norm_eq_abs, hc, one_pow, one_mul]
  · rw [coe_linearDiffeomorph_symm]
    refine (norm_mfderiv_iterate_continuousLinearMap_apply (A.symm : F →L[ℝ] F) n 0 v).trans_le ?_
    change ‖(⇑A.symm)^[n] v‖ ≤ ‖v‖
    rw [hbwd, norm_smul, norm_pow, Real.norm_eq_abs, abs_inv, hc, inv_one, one_pow, one_mul]

end Linear

end TauCeti
