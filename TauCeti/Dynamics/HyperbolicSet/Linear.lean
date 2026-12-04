/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Uniqueness
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Analysis.Normed.Module.RotationIterate
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Hyperbolic fixed points of linear maps

For a real inner product space `F`, viewed as a manifold with its canonical Riemannian metric, a
continuous linear automorphism `A` is a `C¹` diffeomorphism (`A.toContDiffDiffeomorph 1`) whose
derivative is `A` at every point. The fixed point `0` is a hyperbolic set when `F` splits into
`A`-invariant complementary subspaces on which the forward and backward iterates of `A` contract at
a uniform exponential rate
(`ContinuousLinearEquiv.isHyperbolicSet_singleton_zero_toContDiffDiffeomorph`, with the explicit
splitting `ContinuousLinearEquiv.hyperbolicSplittingSingletonZero`). An eigenline for a nonzero
eigenvalue `c` is invariant, and `A` multiplies norms on it by `|c|`
(`ContinuousLinearEquiv.map_span_singleton_of_apply_eq_smul`,
`ContinuousLinearEquiv.norm_iterate_of_mem_span_singleton`).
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
`TauCeti/Examples/Dynamics/HyperbolicSet/Linear/`, the rotations of the plane in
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

section Eigenline

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The line spanned by an eigenvector `v` of `A` for a nonzero eigenvalue `c` is `A`-invariant. -/
theorem map_span_singleton_of_apply_eq_smul (A : E ≃L[ℝ] E) {c : ℝ} (hc : c ≠ 0) {v : E}
    (hv : A v = c • v) : (ℝ ∙ v).map (A : E →ₗ[ℝ] E) = ℝ ∙ v := by
  rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv, hv,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

/-- On the line spanned by an eigenvector `v` of `A` with eigenvalue `c`, the iterate `Aⁿ`
multiplies norms by `|c|ⁿ`. -/
theorem norm_iterate_of_mem_span_singleton (A : E ≃L[ℝ] E) {c : ℝ} {v : E} (hv : A v = c • v)
    (n : ℕ) {w : E} (hw : w ∈ ℝ ∙ v) : ‖(⇑A)^[n] w‖ = |c| ^ n * ‖w‖ := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have h : (⇑A)^[n] (a • v) = c ^ n • a • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, map_smul, map_smul, hv, smul_comm a c, pow_succ,
        mul_smul]
  rw [h, norm_smul, norm_pow, Real.norm_eq_abs]

end Eigenline

/-- **The hyperbolic splitting of a linear fixed point.** If `F` splits into complementary
`A`-invariant subspaces `E^s` and `E^u` with `‖Aⁿ v‖ ≤ C λⁿ ‖v‖` on `E^s` and
`‖A⁻ⁿ v‖ ≤ C λⁿ ‖v‖` on `E^u`, for some `C > 0` and `0 < λ < 1`, these subspaces form a
hyperbolic splitting of the fixed point `0` of `A` with constant `C` and rate `λ`. -/
@[expose, simps]
def hyperbolicSplittingSingletonZero (A : F ≃L[ℝ] F) {S U : Submodule ℝ F} (hSU : IsCompl S U)
    (hS : S.map (A : F →ₗ[ℝ] F) = S) (hU : U.map (A : F →ₗ[ℝ] F) = U) {C r : ℝ} (hC : 0 < C)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hs : ∀ n : ℕ, ∀ v ∈ S, ‖(⇑A)^[n] v‖ ≤ C * r ^ n * ‖v‖)
    (hu : ∀ n : ℕ, ∀ v ∈ U, ‖(⇑A.symm)^[n] v‖ ≤ C * r ^ n * ‖v‖) :
    HyperbolicSplitting 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) {0} where
  C := C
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
    exact hu n v hv

/-- **Hyperbolic linear fixed points.** If `F` splits into complementary `A`-invariant subspaces
`E^s` and `E^u` with `‖Aⁿ v‖ ≤ C λⁿ ‖v‖` on `E^s` and `‖A⁻ⁿ v‖ ≤ C λⁿ ‖v‖` on `E^u`, for some
`C > 0` and `0 < λ < 1`, then the fixed point `0` is a hyperbolic set of `A`.
`ContinuousLinearEquiv.hyperbolicSplittingSingletonZero` gives the explicit splitting. -/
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
  exact .mk isCompact_singleton (by simp)
    (A.hyperbolicSplittingSingletonZero hSU hS hU hC hr0 hr1 hs hu)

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
  · rw [norm_mfderiv_iterate_toContDiffDiffeomorph_apply _ _ n x v]
    exact hfwd n
  · rw [norm_mfderiv_iterate_toContDiffDiffeomorph_symm_apply _ _ n x v]
    exact hbwd n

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
  have hf := norm_iterate_le_of_apply_eq_rotation A hu hv
  have hb := norm_iterate_le_of_apply_eq_rotation A.symm hu' hv'
  rcases huv with h | h
  · exact A.not_isHyperbolicSet_toContDiffDiffeomorph_of_forall_norm_iterate_le hΛ h
      (fun n ↦ (hf n).1) (fun n ↦ (hb n).1)
  · exact A.not_isHyperbolicSet_toContDiffDiffeomorph_of_forall_norm_iterate_le hΛ h
      (fun n ↦ (hf n).2) (fun n ↦ (hb n).2)

/-- **A real eigenvalue `±1` prevents hyperbolicity.** If `A v = c v` for some `v ≠ 0` and
`|c| = 1`, then no nonempty set is a hyperbolic set of `A`: at every point the derivative orbit of
`v` under `A` and `A⁻¹` has constant norm. -/
theorem not_isHyperbolicSet_toContDiffDiffeomorph_of_apply_eq_smul (A : F ≃L[ℝ] F)
    {Λ : Set F} (hΛ : Λ.Nonempty) {v : F} (hv : v ≠ 0) {c : ℝ} (hc : |c| = 1) (hAv : A v = c • v) :
    ¬ IsHyperbolicSet 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) Λ := by
  obtain ⟨θ, hcos, hsin⟩ : ∃ θ, Real.cos θ = c ∧ Real.sin θ = 0 := by
    rcases (abs_eq zero_le_one).1 hc with rfl | rfl
    exacts [⟨0, by simp⟩, ⟨Real.pi, by simp⟩]
  exact A.not_isHyperbolicSet_toContDiffDiffeomorph_of_apply_eq_rotation hΛ (Or.inl hv) (v := 0)
    (θ := θ) (by simp [hAv, hcos, hsin]) (by simp [hsin])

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

end ContinuousLinearEquiv
