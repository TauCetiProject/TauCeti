/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Minimizing an inverse quadratic form over a subspace

For a self-adjoint coercive operator, the minimum of its inverse quadratic form over a
translate of a closed subspace of a Hilbert space is the inverse quadratic form of the
compression of the operator to the orthogonal complement, evaluated at the orthogonal
projection.
For arbitrary subspaces the corresponding infimum is unchanged by closure.
For a positive operator on a closed subspace with a sharp positive coercivity constant,
the supremum of its inverse quadratic form on projected unit vectors is the reciprocal of
that constant (`Submodule.sSup_re_inner_ringInverse_orthogonalProjectionOnto`).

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
translations by a closed subspace of a Hilbert space, is given by the inverse compression
to the orthogonal complement. -/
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
    simpa only [B, compression_apply_inner, Submodule.subtypeL_apply, Submodule.norm_coe]
      using hcoer (z : E)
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

/-- The infimum over translations by an arbitrary subspace agrees with the minimum
over its closure, so is given by the inverse compression to the orthogonal complement. -/
theorem sInf_re_inner_ringInverse_sub (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪A z, z⟫_𝕜)
    (K : Submodule 𝕜 E) (v : E) :
    sInf (Set.range fun w : K => RCLike.re ⟪Ring.inverse A (v - w), v - w⟫_𝕜) =
      RCLike.re ⟪Ring.inverse (A.compression Kᗮ.subtypeL) (Kᗮ.orthogonalProjectionOnto v),
        Kᗮ.orthogonalProjectionOnto v⟫_𝕜 := by
  let f : E → ℝ := fun w => RCLike.re ⟪Ring.inverse A (v - w), v - w⟫_𝕜
  have hf : Continuous f :=
    RCLike.continuous_re.comp (((Ring.inverse A).continuous.comp
      (continuous_const.sub continuous_id)).inner (continuous_const.sub continuous_id))
  have h := A.isLeast_re_inner_ringInverse_sub hA hc hcoer Kᗮᗮ v
  let g (S : Submodule 𝕜 E) :=
    RCLike.re ⟪Ring.inverse (A.compression Sᗮ.subtypeL) (Sᗮ.orthogonalProjectionOnto v),
      Sᗮ.orthogonalProjectionOnto v⟫_𝕜
  have he : g Kᗮᗮ = g K := by
    let P (S : Submodule 𝕜 E) [CompleteSpace S] :=
      RCLike.re ⟪Ring.inverse (A.compression S.subtypeL) (S.orthogonalProjectionOnto v),
        S.orthogonalProjectionOnto v⟫_𝕜
    change P Kᗮᗮᗮ = P Kᗮ
    generalize_proofs h₁ h₂
    congr 1
    exact Kᗮ.orthogonal_orthogonal
  change IsLeast (Set.range fun w : Kᗮᗮ => f w) (g Kᗮᗮ) at h
  rw [he] at h
  have hsub : f '' (K : Set E) ⊆ f '' (Kᗮᗮ : Set E) :=
    Set.image_mono K.le_orthogonal_orthogonal
  have hclosure : f '' (Kᗮᗮ : Set E) ⊆ closure (f '' (K : Set E)) := by
    rw [K.orthogonal_orthogonal_eq_closure]
    exact image_closure_subset_closure_image hf
  have hrange (S : Submodule 𝕜 E) : f '' (S : Set E) = Set.range (fun w : S => f w) := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.property, rfl⟩
  have hGLB := (isGLB_iff_of_subset_of_subset_closure hsub hclosure).mpr
    (show IsGLB (f '' (Kᗮᗮ : Set E)) _ from by
      rw [hrange]
      exact h.isGLB)
  change sInf (Set.range fun w : K => f w) = g K
  rw [← hrange]
  exact hGLB.csInf_eq ⟨f 0, ⟨0, K.zero_mem, rfl⟩⟩

omit [CompleteSpace E] in
/-- The product of the positive quadratic form and its inverse on a unit vector
is at least one. -/
private theorem one_le_re_inner_mul_re_inner_ringInverse (B : E →L[𝕜] E)
    (hB : B.IsPositive) (hunit : IsUnit B) (u : E) (hu : ‖u‖ = 1)
    (hq : 0 < RCLike.re ⟪B u, u⟫_𝕜) :
    1 ≤ RCLike.re ⟪B u, u⟫_𝕜 * RCLike.re ⟪Ring.inverse B u, u⟫_𝕜 := by
  let x := Ring.inverse B u
  let q := RCLike.re ⟪B u, u⟫_𝕜
  have hx : B x = u := apply_ringInverse_apply hunit u
  have hcross : ⟪B u, x⟫_𝕜 = ⟪u, u⟫_𝕜 := by rw [hB.inner_left_eq_inner_right, hx]
  have hreal : RCLike.re ⟪u, x⟫_𝕜 = RCLike.re ⟪x, u⟫_𝕜 := by
    rw [← inner_conj_symm, RCLike.conj_re]
  have h := hB.re_inner_nonneg_left ((q : 𝕜) • x - u)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, hx, hcross,
    inner_smul_real_left, inner_smul_real_right, map_sub, RCLike.smul_re,
    inner_self_eq_norm_sq, hu, one_pow, hreal] at h
  change 1 ≤ q * RCLike.re ⟪x, u⟫_𝕜
  have h' : 0 ≤ q * (q * RCLike.re ⟪x, u⟫_𝕜 - 1) := by
    change 0 ≤ q * (q * RCLike.re ⟪x, u⟫_𝕜 - 1) - (q * 1 - q) at h
    linarith
  linarith [nonneg_of_mul_nonneg_right h' hq]

omit [CompleteSpace E] in
/-- For a positive operator on a closed subspace with sharp positive coercivity constant
`a`, the supremum of its inverse quadratic form on projected unit vectors is `a⁻¹`. -/
theorem _root_.Submodule.sSup_re_inner_ringInverse_orthogonalProjectionOnto
    (K : Submodule 𝕜 E) [CompleteSpace K] (B : K →L[𝕜] K) (hB : B.IsPositive)
    {a : ℝ} (ha : 0 < a)
    (hcoer : ∀ z : K, a * ‖z‖ ^ 2 ≤ RCLike.re ⟪B z, z⟫_𝕜)
    (hsharp : ∀ b > a, ∃ u : K, ‖u‖ = 1 ∧ RCLike.re ⟪B u, u⟫_𝕜 < b) :
    sSup ((fun v : E => RCLike.re ⟪Ring.inverse B (K.orthogonalProjectionOnto v),
      K.orthogonalProjectionOnto v⟫_𝕜) '' {v : E | ‖v‖ = 1}) = a⁻¹ := by
  obtain ⟨u, hu, -⟩ := hsharp (a + 1) (by linarith)
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_,
    ⟨(u : E), by simpa only [Set.mem_ofPred_eq, Submodule.norm_coe] using hu, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨v, hv : ‖v‖ = 1, rfl⟩
    let p := K.orthogonalProjectionOnto v
    have hp : ‖p‖ ≤ 1 := by simpa only [p, hv] using K.norm_orthogonalProjectionOnto_apply_le v
    have h1 := B.norm_ringInverse_apply_le_of_coercive ha hcoer p
    have h2 := (RCLike.re_le_norm ⟪Ring.inverse B p, p⟫_𝕜).trans
      (norm_inner_le_norm (Ring.inverse B p) p)
    have h3 : ‖Ring.inverse B p‖ ≤ a⁻¹ := h1.trans (by rw [← one_div]; gcongr)
    exact h2.trans ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans (by simpa using h3))
  · intro r hr
    let t := max r (a⁻¹ / 2)
    have ht : 0 < t := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hta : t < a⁻¹ := max_lt hr (by have := inv_pos.mpr ha; linarith)
    obtain ⟨z, hz, hq⟩ := hsharp t⁻¹ ((lt_inv_comm₀ ht ha).mp hta)
    have hpos : 0 < RCLike.re ⟪B z, z⟫_𝕜 := by
      have := hcoer z
      rw [hz, one_pow, mul_one] at this
      exact ha.trans_le this
    have hcs := one_le_re_inner_mul_re_inner_ringInverse B hB
      (B.isUnit_of_coercive ha hcoer) z hz hpos
    have hlt : t < RCLike.re ⟪Ring.inverse B z, z⟫_𝕜 := by
      apply (mul_lt_mul_iff_right₀ hpos).mp
      calc
        RCLike.re ⟪B z, z⟫_𝕜 * t < t⁻¹ * t := mul_lt_mul_of_pos_right hq ht
        _ = 1 := inv_mul_cancel₀ ht.ne'
        _ ≤ _ := hcs
    refine ⟨_, ⟨(z : E), by simpa only [Set.mem_ofPred_eq, Submodule.norm_coe] using hz, rfl⟩, ?_⟩
    simp only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact (le_max_left _ _).trans_lt hlt

end ContinuousLinearMap
