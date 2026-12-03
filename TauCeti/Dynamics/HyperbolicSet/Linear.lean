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
of an eigenvector under `A` and `A⁻¹` has constant norm.

These are partial linear instances of the criterion that a fixed point `p` of a diffeomorphism `f`
is hyperbolic exactly when `Df_p` has no eigenvalue of modulus `1`: the first produces a
hyperbolic set from an invariant splitting with exponential bounds, the second rules out
hyperbolicity for a real eigenvalue `±1`. More generally, a vector `v ≠ 0` with bounded
two-sided orbit rules out hyperbolicity
(`ContinuousLinearEquiv.not_isHyperbolicSet_toContDiffDiffeomorph_of_forall_norm_iterate_le`), so
a linear isometry of a nonzero space has no nonempty hyperbolic set
(`ContinuousLinearEquiv.not_isHyperbolicSet_toContDiffDiffeomorph_of_norm_map`); this covers the
non-real eigenvalues of modulus `1` of isometries, such as those of rotations. For an arbitrary
`A`, an eigenvalue `e^{iθ}` of the complexification with eigenvector `u + i v` is a pair `u`, `v`,
not both zero, on which `A` acts by the rotation by `θ`:
`A u = cos θ • u - sin θ • v` and `A v = sin θ • u + cos θ • v`. The orbits of `u` and `v` then
stay in the plane they span with norm at most `‖u‖ + ‖v‖`, so no nonempty set is hyperbolic
(`ContinuousLinearEquiv.not_isHyperbolicSet_toContDiffDiffeomorph_of_apply_eq_rotation`); this
is the necessity half of the criterion for every eigenvalue of modulus `1`, real (`θ = 0` or `π`)
or not. The converse, that a spectrum off the unit circle gives the splitting, is not covered
here. The diagonal maps `diag(2, 1/2)` and `diag(2, 1)` of `ℝ²` are worked out in
`TauCeti/Examples/Dynamics/HyperbolicSet/Linear.lean`, the rotations of the plane in
`TauCeti/Examples/Dynamics/HyperbolicSet/Rotation.lean`.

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

/-- The norm of the derivative of an iterate of `A`, applied to a tangent vector, is the norm of
the iterate in `F`. -/
private theorem norm_mfderiv_iterate_apply (A : F ≃L[ℝ] F) (n : ℕ) (x : F)
    (v : TangentSpace 𝓘(ℝ, F) x) :
    ‖mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (⇑A)^[n] x v‖ = ‖(⇑A)^[n] v‖ := by
  rw [← coe_coe, norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply,
    ContinuousLinearMap.mfderiv_iterate_apply]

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
        rw [coe_toContDiffDiffeomorph, norm_mfderiv_iterate_apply,
          norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply]
        exact hs n v hv
      norm_unstable_le x n v hv := by
        rw [coe_toContDiffDiffeomorph_symm, norm_mfderiv_iterate_apply,
          norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply]
        exact hu n v hv }

/-- **A bounded two-sided orbit prevents hyperbolicity.** If some `v ≠ 0` has
`‖Aⁿ v‖ ≤ B` and `‖A⁻ⁿ v‖ ≤ B` for every `n`, then no nonempty set is a hyperbolic set of `A`: at
every point the derivative orbit of `v` is bounded in both directions. -/
theorem not_isHyperbolicSet_toContDiffDiffeomorph_of_forall_norm_iterate_le (A : F ≃L[ℝ] F)
    {Λ : Set F} (hΛ : Λ.Nonempty) {v : F} (hv : v ≠ 0) {B : ℝ}
    (hfwd : ∀ n : ℕ, ‖(⇑A)^[n] v‖ ≤ B) (hbwd : ∀ n : ℕ, ‖(⇑A.symm)^[n] v‖ ≤ B) :
    ¬ IsHyperbolicSet 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) Λ := by
  intro h
  obtain ⟨x, hx⟩ := hΛ
  refine hv (h.eq_zero_of_forall_norm_mfderiv_iterate_le hx (v := v) (B := B)
    (fun n ↦ ?_) (fun n ↦ ?_))
  · rw [coe_toContDiffDiffeomorph, norm_mfderiv_iterate_apply A n x v]
    exact hfwd n
  · rw [coe_toContDiffDiffeomorph_symm, norm_mfderiv_iterate_apply A.symm n x v]
    exact hbwd n

/-- **A real eigenvalue `±1` prevents hyperbolicity.** If `A v = c v` for some `v ≠ 0` and
`|c| = 1`, then no nonempty set is a hyperbolic set of `A`: at every point the derivative orbit of
`v` under `A` and `A⁻¹` has constant norm. -/
theorem not_isHyperbolicSet_toContDiffDiffeomorph_of_apply_eq_smul (A : F ≃L[ℝ] F)
    {Λ : Set F} (hΛ : Λ.Nonempty) {v : F} (hv : v ≠ 0) {c : ℝ} (hc : |c| = 1) (hAv : A v = c • v) :
    ¬ IsHyperbolicSet 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) Λ := by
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
  refine A.not_isHyperbolicSet_toContDiffDiffeomorph_of_forall_norm_iterate_le hΛ hv (B := ‖v‖)
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [hfwd]
    simp [norm_smul, hc]
  · rw [hbwd]
    simp [norm_smul, hc]

/-- **Linear isometries have no hyperbolic sets.** If `A` preserves norms and `F ≠ 0`, then no
nonempty set is a hyperbolic set of `A`: every orbit of `A` and of `A⁻¹` has constant norm. This
covers the eigenvalues of modulus `1` that are not real, such as those of a rotation of the
plane. -/
theorem not_isHyperbolicSet_toContDiffDiffeomorph_of_norm_map [Nontrivial F] (A : F ≃L[ℝ] F)
    (hA : ∀ v, ‖A v‖ = ‖v‖) {Λ : Set F} (hΛ : Λ.Nonempty) :
    ¬ IsHyperbolicSet 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) Λ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hA' (w : F) : ‖A.symm w‖ = ‖w‖ := by rw [← hA, apply_symm_apply]
  exact A.not_isHyperbolicSet_toContDiffDiffeomorph_of_forall_norm_iterate_le hΛ hv
    (fun n ↦ (congr_fun (iterate_invariant (g := norm) (funext hA) n) v).le)
    (fun n ↦ (congr_fun (iterate_invariant (g := norm) (funext hA') n) v).le)

/-- The iterates of a linear map acting on `u`, `v` by the rotation by `θ`. -/
private theorem iterate_apply_eq_rotation (L : F →ₗ[ℝ] F) {u v : F} {θ : ℝ}
    (hu : L u = Real.cos θ • u - Real.sin θ • v) (hv : L v = Real.sin θ • u + Real.cos θ • v)
    (n : ℕ) :
    (⇑L)^[n] u = Real.cos (n * θ) • u - Real.sin (n * θ) • v ∧
      (⇑L)^[n] v = Real.sin (n * θ) • u + Real.cos (n * θ) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih.1, ih.2, _root_.map_sub, _root_.map_add]
    simp only [_root_.map_smul, hu, hv]
    simp only [Nat.cast_succ, add_mul, one_mul, Real.cos_add, Real.sin_add]
    constructor <;> module

/-- Under a rotation by `θ` of `u`, `v`, the iterates of `u` and `v` have norm at most
`‖u‖ + ‖v‖`. -/
private theorem norm_iterate_le_of_apply_eq_rotation (L : F →ₗ[ℝ] F) {u v : F} {θ : ℝ}
    (hu : L u = Real.cos θ • u - Real.sin θ • v) (hv : L v = Real.sin θ • u + Real.cos θ • v)
    (n : ℕ) : ‖(⇑L)^[n] u‖ ≤ ‖u‖ + ‖v‖ ∧ ‖(⇑L)^[n] v‖ ≤ ‖u‖ + ‖v‖ := by
  obtain ⟨h₁, h₂⟩ := iterate_apply_eq_rotation L hu hv n
  have hc := Real.abs_cos_le_one (n * θ)
  have hs := Real.abs_sin_le_one (n * θ)
  have hu0 := norm_nonneg u
  have hv0 := norm_nonneg v
  rw [h₁, h₂]
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr <;> nlinarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr <;> nlinarith

/-- **An eigenvalue of modulus `1` prevents hyperbolicity.** If `A` acts on vectors `u`, `v`, not
both zero, by the rotation by `θ` (`A u = cos θ • u - sin θ • v`, `A v = sin θ • u + cos θ • v`,
that is, `A (u + i v) = e^{iθ} (u + i v)` on the complexification), then no nonempty set is a
hyperbolic set of `A`: the orbits of `u` and `v` under `A` and `A⁻¹`, which rotates by `-θ`, are
bounded by `‖u‖ + ‖v‖`. -/
theorem not_isHyperbolicSet_toContDiffDiffeomorph_of_apply_eq_rotation (A : F ≃L[ℝ] F)
    {Λ : Set F} (hΛ : Λ.Nonempty) {u v : F} (huv : u ≠ 0 ∨ v ≠ 0) {θ : ℝ}
    (hu : A u = Real.cos θ • u - Real.sin θ • v) (hv : A v = Real.sin θ • u + Real.cos θ • v) :
    ¬ IsHyperbolicSet 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) Λ := by
  -- `A⁻¹` rotates `u`, `v` by `-θ`.
  have hu' : A.symm u = Real.cos (-θ) • u - Real.sin (-θ) • v := by
    rw [A.symm_apply_eq, Real.cos_neg, Real.sin_neg, map_sub, map_smul, map_smul, hu, hv]
    linear_combination (norm := module) (Real.cos_sq_add_sin_sq θ).symm • u
  have hv' : A.symm v = Real.sin (-θ) • u + Real.cos (-θ) • v := by
    rw [A.symm_apply_eq, Real.cos_neg, Real.sin_neg, map_add, map_smul, map_smul, hu, hv]
    linear_combination (norm := module) (Real.cos_sq_add_sin_sq θ).symm • v
  have hf := norm_iterate_le_of_apply_eq_rotation (A : F →ₗ[ℝ] F) hu hv
  have hb := norm_iterate_le_of_apply_eq_rotation (A.symm : F →ₗ[ℝ] F) hu' hv'
  rcases huv with h | h
  · exact A.not_isHyperbolicSet_toContDiffDiffeomorph_of_forall_norm_iterate_le hΛ h
      (fun n ↦ (hf n).1) (fun n ↦ (hb n).1)
  · exact A.not_isHyperbolicSet_toContDiffDiffeomorph_of_forall_norm_iterate_le hΛ h
      (fun n ↦ (hf n).2) (fun n ↦ (hb n).2)

end ContinuousLinearEquiv
