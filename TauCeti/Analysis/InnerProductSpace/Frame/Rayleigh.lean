/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Frame.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Inner

/-!
# Rayleigh maximizers of a finite frame operator

A finite family spans a finite-dimensional space even in an incomplete ambient space.
Restricting to that span gives the eigenvalue criterion and existence of a maximizer on
the unit sphere. The zero frame is handled separately.
-/

public section

noncomputable section

open Metric
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- The frame operator maps every vector into the span of the family. -/
private theorem frameOperator_mem_span (z : ι → E) (x : E) :
    frameOperator 𝕜 z x ∈ Submodule.span 𝕜 (Set.range z) := by
  rw [← range_synthesisMap (𝕜 := 𝕜) z, frameOperator_def]
  exact ⟨analysisMap 𝕜 z x, rfl⟩

/-- Restriction of the frame operator `frameOperator 𝕜 z` to the finite-dimensional span of `z`. -/
private def frameOperatorRestrict (z : ι → E) :
    Submodule.span 𝕜 (Set.range z) →ₗ[𝕜] Submodule.span 𝕜 (Set.range z) :=
  (frameOperator 𝕜 z).restrict fun x _ ↦ frameOperator_mem_span z x

private theorem isSymmetric_frameOperatorRestrict (z : ι → E) :
    (frameOperatorRestrict (𝕜 := 𝕜) z).IsSymmetric :=
  (isSymmetric_frameOperator z).restrict_invariant _

private theorem coe_frameOperatorRestrict_apply (z : ι → E) (x : Submodule.span 𝕜 (Set.range z)) :
    (frameOperatorRestrict z x : E) = frameOperator 𝕜 z x :=
  rfl

private theorem frameOperator_apply_eigenvectorBasis (z : ι → E)
    [FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range z))]
    (i : Fin (Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range z)))) :
    let h := isSymmetric_frameOperatorRestrict (𝕜 := 𝕜) z
    frameOperator 𝕜 z (h.eigenvectorBasis rfl i : E) =
      (h.eigenvalues rfl i : 𝕜) • (h.eigenvectorBasis rfl i : E) := by
  let h := isSymmetric_frameOperatorRestrict (𝕜 := 𝕜) z
  simpa only [coe_frameOperatorRestrict_apply, Submodule.coe_smul_of_tower] using
    congrArg Subtype.val (h.apply_eigenvectorBasis rfl i)

private theorem re_inner_frameOperator_starProjection {z : ι → E} {K : Submodule 𝕜 E}
    [K.HasOrthogonalProjection] (hz : ∀ i, z i ∈ K) (w : E) :
    RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜 =
      RCLike.re ⟪frameOperator 𝕜 z (K.starProjection w), K.starProjection w⟫_𝕜 := by
  rw [re_inner_frameOperator_apply_self, re_inner_frameOperator_apply_self]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.inner_starProjection_right_of_mem (hz i)]

/-- Scaling invariance of the Rayleigh bound from a unit-sphere maximizer of a frame operator. -/
theorem re_inner_frameOperator_le_of_isMaxOn {z : ι → E} {μ : E}
    (hmax : IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜) (sphere 0 1) μ) (x : E) :
    RCLike.re ⟪frameOperator 𝕜 z x, x⟫_𝕜 ≤
      RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜 * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hu : u ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
      inv_mul_cancel₀ hx0.ne']
  have hle : RCLike.re ⟪frameOperator 𝕜 z u, u⟫_𝕜 ≤ RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜 :=
    hmax hu
  have hscale : RCLike.re ⟪frameOperator 𝕜 z u, u⟫_𝕜 =
      (‖x‖ ^ 2)⁻¹ * RCLike.re ⟪frameOperator 𝕜 z x, x⟫_𝕜 := by
    simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
      ← RCLike.ofReal_mul, RCLike.re_ofReal_mul, sq, mul_inv]
  rw [hscale, inv_mul_le_iff₀ (pow_pos hx0 2), mul_comm] at hle
  exact hle

/-- A point in the unit ball attaining a positive Rayleigh bound lies in the span of `z`. -/
theorem mem_span_of_re_inner_frameOperator_pos {z : ι → E} {μ : E} (hμ : ‖μ‖ ≤ 1)
    (hle : ∀ x : E, RCLike.re ⟪frameOperator 𝕜 z x, x⟫_𝕜 ≤
      RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜 * ‖x‖ ^ 2)
    (hpos : 0 < RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜) :
    μ ∈ Submodule.span 𝕜 (Set.range z) := by
  set V := Submodule.span 𝕜 (Set.range z)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range z)
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have hz : ∀ i, z i ∈ V := fun i ↦ Submodule.subset_span (Set.mem_range_self i)
  have hVproj := (re_inner_frameOperator_starProjection hz μ).symm
  have h1 := hle (V.starProjection μ)
  rw [hVproj] at h1
  have hv_ge : 1 ≤ ‖V.starProjection μ‖ ^ 2 := by nlinarith
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜)
    (V.starProjection μ) (μ - V.starProjection μ)
    (Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem μ)
      (V.sub_starProjection_mem_orthogonal μ))
  rw [add_sub_cancel, ← sq, ← sq, ← sq] at hpyth
  have hμsq : ‖μ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg μ]
  have hsub0 : μ - V.starProjection μ = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
  rw [sub_eq_zero.1 hsub0]
  exact V.starProjection_apply_mem μ

/-- Forward direction of `isMaxOn_re_inner_frameOperator_sphere_iff`: a point in the unit ball
dominating the form on the sphere satisfies the top eigenvalue equation. -/
private theorem isMaxOn_re_inner_frameOperator_imp {z : ι → E} {μ : E} (hμ : ‖μ‖ ≤ 1)
    (hmax : IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜) (sphere 0 1) μ) :
    ∃ c : ℝ, frameOperator 𝕜 z μ = (c : 𝕜) • μ ∧
      ∀ (c' : ℝ) (ν : E), ν ≠ 0 → frameOperator 𝕜 z ν = (c' : 𝕜) • ν → c' ≤ c := by
  set c : ℝ := RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜
  have hle := re_inner_frameOperator_le_of_isMaxOn hmax
  refine ⟨c, ?_, fun c' ν hν hνe ↦ le_of_mul_le_mul_right
    (LinearMap.re_inner_eq_of_apply_eq_smul hνe ▸ hle ν) (pow_pos (norm_pos_iff.2 hν) 2)⟩
  have hc0 : 0 ≤ c := by
    rw [show c = ∑ i, ‖⟪z i, μ⟫_𝕜‖ ^ 2 from re_inner_frameOperator_apply_self z μ]; positivity
  rcases hc0.eq_or_lt with hc | hc
  · have hsum : ∑ i, ‖⟪z i, μ⟫_𝕜‖ ^ 2 = 0 := by
      rw [← re_inner_frameOperator_apply_self]; exact hc.symm
    have hzero (i : ι) : ⟪z i, μ⟫_𝕜 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hsum i (Finset.mem_univ i)))
    simp [frameOperator_apply, hzero, ← hc]
  · set V := Submodule.span 𝕜 (Set.range z)
    have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range z)
    have hμV : μ ∈ V := mem_span_of_re_inner_frameOperator_pos hμ hle hc
    have hμeq : ‖μ‖ = 1 := by
      have hsq : 1 ≤ ‖μ‖ ^ 2 := le_of_mul_le_mul_left (by simpa only [mul_one] using hle μ) hc
      nlinarith [norm_nonneg μ]
    have hSV := isSymmetric_frameOperatorRestrict (𝕜 := 𝕜) z
    set b := hSV.eigenvectorBasis rfl
    exact congrArg Subtype.val <| LinearMap.apply_eq_smul_of_re_inner_eq_of_eigenbasis
      (frameOperatorRestrict (𝕜 := 𝕜) z) b (hSV.apply_eigenvectorBasis rfl) (s := Set.univ)
      (c := c) (fun i _ ↦ by
        have hbe : frameOperator 𝕜 z (b i : E) = (hSV.eigenvalues rfl i : 𝕜) • (b i : E) :=
          frameOperator_apply_eigenvectorBasis (𝕜 := 𝕜) z i
        have hbi := hle (b i : E)
        rw [LinearMap.re_inner_eq_of_apply_eq_smul hbe, Submodule.norm_coe, b.orthonormal.left i,
          one_pow, mul_one, mul_one] at hbi
        exact hbi)
      (by simp) (x := ⟨μ, hμV⟩) (by
        rw [Submodule.coe_inner, coe_frameOperatorRestrict_apply]
        simp only [← Submodule.norm_coe, hμeq, one_pow, mul_one, c])

/-- Backward direction of `isMaxOn_re_inner_frameOperator_sphere_iff`: a top eigenvector of norm at
least one dominates the frame quadratic form on the unit sphere. -/
private theorem isMaxOn_re_inner_frameOperator_of_eigenvector {z : ι → E} {μ : E} (hμ : 1 ≤ ‖μ‖)
    {c : ℝ} (heig : frameOperator 𝕜 z μ = (c : 𝕜) • μ)
    (htop : ∀ (c' : ℝ) (ν : E), ν ≠ 0 → frameOperator 𝕜 z ν = (c' : 𝕜) • ν → c' ≤ c) :
    IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜) (sphere 0 1) μ := by
  have hμval := LinearMap.re_inner_eq_of_apply_eq_smul heig
  have hc0 : 0 ≤ c := by
    apply nonneg_of_mul_nonneg_left (b := ‖μ‖ ^ 2) _ (by nlinarith)
    rw [← hμval, re_inner_frameOperator_apply_self]
    positivity
  set V := Submodule.span 𝕜 (Set.range z)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range z)
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have hSV := isSymmetric_frameOperatorRestrict (𝕜 := 𝕜) z
  set b := hSV.eigenvectorBasis rfl
  refine isMaxOn_iff.2 fun w hw ↦ ?_
  have hproj : RCLike.re ⟪frameOperator 𝕜 z (V.starProjection w), V.starProjection w⟫_𝕜 ≤
      c * ‖V.starProjection w‖ ^ 2 := by
    rw [Submodule.starProjection_apply, ← coe_frameOperatorRestrict_apply, ← Submodule.coe_inner,
      Submodule.norm_coe]
    exact LinearMap.re_inner_le_of_eigenbasis (frameOperatorRestrict (𝕜 := 𝕜) z) b
      (hSV.apply_eigenvectorBasis rfl) (s := Set.univ) (fun i _ ↦
        htop (hSV.eigenvalues rfl i) (b i : E) (fun h ↦ b.orthonormal.ne_zero i (Subtype.ext h))
          (frameOperator_apply_eigenvectorBasis (𝕜 := 𝕜) z i)) (by simp)
  have hnorm : ‖V.starProjection w‖ ^ 2 ≤ 1 := by
    have hle := (V.norm_starProjection_apply_le w).trans_eq (mem_sphere_zero_iff_norm.1 hw)
    nlinarith [norm_nonneg (V.starProjection w)]
  have hz : ∀ i, z i ∈ V := fun i ↦ Submodule.subset_span (Set.mem_range_self i)
  rw [hμval, re_inner_frameOperator_starProjection hz w]
  exact hproj.trans (mul_le_mul_of_nonneg_left (by nlinarith) hc0)

/-- **Rayleigh characterization for finite-family frame operators.** On any inner product space
(not necessarily finite-dimensional or complete), a unit vector `μ` maximizes
`w ↦ Re ⟪frameOperator 𝕜 z w, w⟫` over the unit sphere iff `μ` is an eigenvector of
`frameOperator 𝕜 z` for its largest eigenvalue. -/
theorem isMaxOn_re_inner_frameOperator_sphere_iff (z : ι → E) {μ : E} (hμ : ‖μ‖ = 1) :
    IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜) (sphere 0 1) μ ↔
      ∃ c : ℝ, frameOperator 𝕜 z μ = (c : 𝕜) • μ ∧
        ∀ (c' : ℝ) (ν : E), ν ≠ 0 → frameOperator 𝕜 z ν = (c' : 𝕜) • ν → c' ≤ c :=
  ⟨isMaxOn_re_inner_frameOperator_imp hμ.le, fun ⟨_, heig, htop⟩ ↦
    isMaxOn_re_inner_frameOperator_of_eigenvector hμ.ge heig htop⟩

/-- **Existence of a unit maximizer for a finite-family frame operator.** In any nontrivial inner
product space, the quadratic form of `frameOperator 𝕜 z` attains its maximum on the unit sphere. -/
theorem exists_isMaxOn_re_inner_frameOperator_sphere [Nontrivial E] (z : ι → E) :
    ∃ μ ∈ sphere (0 : E) 1,
      IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜) (sphere 0 1) μ := by
  set V := Submodule.span 𝕜 (Set.range z)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range z)
  rcases eq_or_ne (Module.finrank 𝕜 V) 0 with h0 | h0
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hzero (w : E) : frameOperator 𝕜 z w = 0 :=
      (Submodule.mem_bot 𝕜).1 (Submodule.finrank_eq_zero.1 h0 ▸ frameOperator_mem_span z w)
    exact ⟨(‖x‖ : 𝕜)⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx),
      isMaxOn_iff.2 fun w _ ↦ by simp [hzero]⟩
  · have hpos : 0 < Module.finrank 𝕜 V := Nat.pos_of_ne_zero h0
    have hSV := isSymmetric_frameOperatorRestrict (𝕜 := 𝕜) z
    set lam₀ := hSV.eigenvalues rfl ⟨0, hpos⟩
    set μ : E := (hSV.eigenvectorBasis rfl ⟨0, hpos⟩ : E)
    have hμ : ‖μ‖ = 1 := by
      dsimp only [μ]
      rw [Submodule.norm_coe]
      exact (hSV.eigenvectorBasis rfl).orthonormal.left ⟨0, hpos⟩
    have hμeig : frameOperator 𝕜 z μ = (lam₀ : 𝕜) • μ :=
      frameOperator_apply_eigenvectorBasis (𝕜 := 𝕜) z ⟨0, hpos⟩
    have hlam₀ : 0 ≤ lam₀ := by
      have h := LinearMap.re_inner_eq_of_apply_eq_smul hμeig
      rw [hμ, one_pow, mul_one, re_inner_frameOperator_apply_self] at h
      rw [← h]; positivity
    refine ⟨μ, mem_sphere_zero_iff_norm.2 hμ,
      isMaxOn_re_inner_frameOperator_of_eigenvector hμ.ge hμeig fun c' ν hν hνe ↦ ?_⟩
    rcases le_or_gt c' 0 with hc' | hc'
    · exact hc'.trans hlam₀
    · have hνV : ν ∈ V := by
        rw [show ν = ((c'⁻¹ : ℝ) : 𝕜) • frameOperator 𝕜 z ν by
          rw [hνe, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc'.ne', RCLike.ofReal_one,
            one_smul]]
        exact V.smul_mem _ (frameOperator_mem_span z ν)
      have hle := hSV.re_inner_apply_self_le_eigenvalues_zero_mul_norm_sq rfl hpos ⟨ν, hνV⟩
      rw [Submodule.coe_inner, coe_frameOperatorRestrict_apply,
        LinearMap.re_inner_eq_of_apply_eq_smul hνe] at hle
      exact le_of_mul_le_mul_right hle (pow_pos (norm_pos_iff.2 hν) 2)

end TauCeti
