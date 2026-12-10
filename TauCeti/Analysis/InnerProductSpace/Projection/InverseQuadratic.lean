/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Coercive
public import TauCeti.Analysis.InnerProductSpace.Compression

/-!
# Minimizing an inverse quadratic form over a subspace

For a self-adjoint coercive operator, the minimum of its inverse quadratic form over a
translate of a closed subspace is the inverse quadratic form of the compression of the
operator to the orthogonal complement, evaluated at the orthogonal projection.
If a coercive operator on a closed subspace has a unit eigenvector at the positive
coercivity constant, its inverse quadratic form on projections of unit vectors has greatest
value the reciprocal of that constant
(`Submodule.isGreatest_re_inner_ringInverse_orthogonalProjectionOnto`).

## References

* J. Xu, L. Zikatanov, *Algebraic multigrid methods*, Acta Numerica 26 (2017), 591–721,
  Lemma 5.2, p. 619.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- The inverse quadratic form of a self-adjoint coercive operator, minimized over
translations by a closed subspace, is given by the inverse compression to the orthogonal
complement. -/
theorem isLeast_re_inner_ringInverse_sub (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪A z, z⟫_𝕜)
    (K : Submodule 𝕜 E) [CompleteSpace K] (v : E) :
    IsLeast (Set.range fun w : K => RCLike.re ⟪Ring.inverse A (v - w), v - w⟫_𝕜)
      (RCLike.re ⟪Ring.inverse (A.compression Kᗮ.subtypeL) (Kᗮ.orthogonalProjectionOnto v),
        Kᗮ.orthogonalProjectionOnto v⟫_𝕜) := by
  let B := A.compression Kᗮ.subtypeL
  let p := Kᗮ.orthogonalProjectionOnto v
  let y := Ring.inverse B p
  have hB : ∀ z : Kᗮ, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪B z, z⟫_𝕜 := by
    intro z
    dsimp only [B]
    simp only [compression_apply, adjoint_inner_left, Submodule.subtypeL_apply]
    exact hcoer z
  have hy : B y = p := apply_ringInverse_apply (B.isUnit_of_coercive hc hB) p
  have hp : Kᗮ.orthogonalProjectionOnto (A y) = p := by
    simpa only [B, compression_apply, Submodule.adjoint_subtypeL, Submodule.subtypeL_apply] using hy
  have hw : v - A y ∈ K := by
    have hh : v - A y ∈ Kᗮᗮ := Kᗮ.orthogonalProjectionOnto_eq_zero_iff.mp (by
      simp only [map_sub, hp, p, sub_self])
    simpa only [K.orthogonal_orthogonal] using hh
  have hAy : Ring.inverse A (A y) = (y : E) :=
    ringInverse_apply_apply (A.isUnit_of_coercive hc hcoer) y
  have hinv : adjoint (Ring.inverse A) = Ring.inverse A := by
    rw [← ringInverse_adjoint, isSelfAdjoint_iff'.mp hA]
  have hval : RCLike.re ⟪(y : E), A y⟫_𝕜 = RCLike.re ⟪y, p⟫_𝕜 := by
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hp]
  refine ⟨⟨⟨v - A y, hw⟩, ?_⟩, ?_⟩
  · simp only [sub_sub_cancel, hAy, hval, y, p, B]
  · rintro _ ⟨w, rfl⟩
    -- The residual differs from the minimizing residual only by an element of K.
    let d := v - A y - (w : E)
    have hd : d ∈ K := K.sub_mem hw w.property
    have horth : ⟪(y : E), d⟫_𝕜 = 0 := (K.mem_orthogonal' _).mp y.property d hd
    have hcross : ⟪Ring.inverse A d, A y⟫_𝕜 = 0 := by
      rw [← adjoint_inner_right, hinv, hAy, inner_eq_zero_symm]
      exact horth
    have hnon := A.mul_norm_sq_le_re_inner_inverse_apply hc hcoer d
    rw [← ringInverse_eq_inverse] at hnon
    have hn : 0 ≤ RCLike.re ⟪Ring.inverse A d, d⟫_𝕜 :=
      (by positivity : 0 ≤ c / (‖A‖ + 1) ^ 2 * ‖d‖ ^ 2).trans hnon
    have heq : v - (w : E) = A y + d := by dsimp [d]; abel
    dsimp only
    rw [heq, map_add, inner_add_left]
    simp only [inner_add_right, hAy, horth, hcross, add_zero, zero_add, map_add, hval]
    exact le_add_of_nonneg_right hn

omit [CompleteSpace E] in
/-- If a coercive operator on a closed subspace has a unit eigenvector with eigenvalue
equal to its positive coercivity constant, the maximum of the inverse quadratic form
on projections of unit vectors is the reciprocal of that constant. -/
theorem _root_.Submodule.isGreatest_re_inner_ringInverse_orthogonalProjectionOnto
    (K : Submodule 𝕜 E) [CompleteSpace K] (B : K →L[𝕜] K) {a : ℝ} (ha : 0 < a)
    (hcoer : ∀ z : K, a * ‖z‖ ^ 2 ≤ RCLike.re ⟪B z, z⟫_𝕜)
    {u : K} (hu : ‖u‖ = 1) (hBu : B u = (a : 𝕜) • u) :
    IsGreatest ((fun v : E => RCLike.re ⟪Ring.inverse B (K.orthogonalProjectionOnto v),
      K.orthogonalProjectionOnto v⟫_𝕜) '' {v : E | ‖v‖ = 1}) a⁻¹ := by
  have hInvu : Ring.inverse B u = (a⁻¹ : 𝕜) • u := by
    have h := ringInverse_apply_apply (B.isUnit_of_coercive ha hcoer) u
    rw [hBu, map_smul] at h
    calc
      Ring.inverse B u = (a⁻¹ : 𝕜) • ((a : 𝕜) • Ring.inverse B u) := by
        rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast ha.ne'), one_smul]
      _ = _ := by rw [h]
  have hu' : (u : E) ∈ {v : E | ‖v‖ = 1} := by simpa only [Set.mem_ofPred_eq, Submodule.norm_coe]
  refine ⟨⟨(u : E), hu', ?_⟩, ?_⟩
  · simp only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, hInvu, inner_smul_left,
      inner_self_eq_norm_sq_to_K, hu, ← RCLike.ofReal_inv, RCLike.conj_ofReal,
      one_pow, RCLike.ofReal_one, mul_one, RCLike.ofReal_re]
  · rintro _ ⟨v, hv : ‖v‖ = 1, rfl⟩
    let p := K.orthogonalProjectionOnto v
    have hp : ‖p‖ ≤ 1 := by simpa only [p, hv] using K.norm_orthogonalProjectionOnto_apply_le v
    have h1 := B.norm_ringInverse_apply_le_of_coercive ha hcoer p
    have h2 := (RCLike.re_le_norm ⟪Ring.inverse B p, p⟫_𝕜).trans
      (norm_inner_le_norm (Ring.inverse B p) p)
    have h3 : ‖Ring.inverse B p‖ ≤ a⁻¹ := h1.trans (by rw [← one_div]; gcongr)
    exact h2.trans ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans (by simpa using h3))

end ContinuousLinearMap
