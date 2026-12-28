/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Supporting two-planes of a 2-nonnegative symmetric operator

A symmetric operator `T` on a finite-dimensional real inner product space is *2-nonnegative* if
`⟪T x, x⟫ + ⟪T y, y⟫ ≥ 0` for every orthonormal pair `x, y`. An orthonormal pair at which this sum
vanishes minimizes it, and spans a *supporting two-plane* of `T`. The first-order condition at the
minimum says that `T x` and `T y` are orthogonal to everything orthogonal to the plane, so the
plane is invariant under `T`. Diagonalizing `T` on the plane and on its orthogonal complement
gives an orthonormal eigenbasis of `T` two of whose vectors span the plane; their eigenvalues have
sum zero, and 2-nonnegativity makes every other eigenvalue nonnegative.

This is the linear algebra behind Hamilton's proof that 2-nonnegative curvature operators are
preserved by the Ricci flow: the reaction term only has to be tested on supporting two-planes, and
there it can be read off such an eigenbasis.

## Main results

* `LinearMap.IsSymmetric.exists_orthonormalBasis_sigma_of_invariant`: a symmetric operator with
  an invariant subspace `P` has an orthonormal eigenbasis each of whose vectors lies in `P` or in
  `Pᗮ`.
* `LinearMap.IsSymmetric.map_mem_span_pair_of_twoNonneg`: a supporting two-plane of a
  2-nonnegative symmetric operator is invariant.
* `LinearMap.inner_add_inner_eq_of_orthonormal_of_mem_span_pair`: the sum `⟪S x, x⟫ + ⟪S y, y⟫`
  is the same for all orthonormal pairs spanning the same plane.
* `LinearMap.IsSymmetric.exists_orthonormalBasis_of_twoNonneg_of_eq_zero`: the eigenbasis adapted
  to a supporting two-plane.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179.
* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*,
  Ann. of Math. 167 (2008), 1079–1097, Section 3.
-/

public section

open Module
open scoped RealInnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A pair of vectors is orthonormal exactly when both are unit vectors and they are
orthogonal. -/
private theorem orthonormal_pair_iff {x y : E} :
    Orthonormal ℝ ![x, y] ↔ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫ = 0 := by
  refine ⟨fun h ↦ ⟨h.1 0, h.1 1, h.2 (show (0 : Fin 2) ≠ 1 by decide)⟩,
    fun ⟨hx, hy, hxy⟩ ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]

/-- **The partial trace over a plane does not depend on the orthonormal basis.** If `x, y` and
`x', y'` are orthonormal pairs and `x', y'` lie in the span of `x, y`, then
`⟪S x', x'⟫ + ⟪S y', y'⟫ = ⟪S x, x⟫ + ⟪S y, y⟫` for every operator `S`. -/
theorem inner_add_inner_eq_of_orthonormal_of_mem_span_pair (S : E →ₗ[ℝ] E) {x y x' y' : E}
    (hxy : Orthonormal ℝ ![x, y]) (hxy' : Orthonormal ℝ ![x', y'])
    (hx' : x' ∈ Submodule.span ℝ {x, y}) (hy' : y' ∈ Submodule.span ℝ {x, y}) :
    ⟪S x', x'⟫ + ⟪S y', y'⟫ = ⟪S x, x⟫ + ⟪S y, y⟫ := by
  obtain ⟨hx, hy, hxy0⟩ := orthonormal_pair_iff.mp hxy
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx'
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hy'
  obtain ⟨h₁, h₂, h₃⟩ := orthonormal_pair_iff.mp hxy'
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hyx : ⟪y, x⟫ = 0 := by rw [real_inner_comm, hxy0]
  -- The coefficient matrix is orthogonal, by rows and hence by columns.
  have e₁ : a ^ 2 + b ^ 2 = 1 := by
    have h := congr(($h₁) ^ 2)
    rw [← real_inner_self_eq_norm_sq] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hxx, hyy, hxy0, hyx] at h
    linarith
  have e₂ : c ^ 2 + d ^ 2 = 1 := by
    have h := congr(($h₂) ^ 2)
    rw [← real_inner_self_eq_norm_sq] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hxx, hyy, hxy0, hyx] at h
    linarith
  have e₃ : a * c + b * d = 0 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hxx, hyy, hxy0, hyx] at h₃
    linarith
  have f₁ : a ^ 2 + c ^ 2 = 1 := by
    linear_combination (a * c - b * d) * e₃ + d ^ 2 * e₁ + (1 - a ^ 2) * e₂
  have f₂ : b ^ 2 + d ^ 2 = 1 := by
    linear_combination (b * d - a * c) * e₃ + c ^ 2 * e₁ + (1 - b ^ 2) * e₂
  have ha : a * (a * b + c * d) = 0 := by linear_combination b * f₁ - b * e₂ + d * e₃
  have hc : c * (a * b + c * d) = 0 := by linear_combination d * e₂ - d * f₂ + b * e₃
  have f₃ : a * b + c * d = 0 := by linear_combination a * ha + c * hc - (a * b + c * d) * f₁
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination ⟪S x, x⟫ * f₁ + ⟪S y, y⟫ * f₂ + (⟪S x, y⟫ + ⟪S y, x⟫) * f₃

/-- The homogeneous form of 2-nonnegativity: `⟪T u, u⟫ + ‖u‖² ⟪T y, y⟫ ≥ 0` for a unit vector `y`
and any `u` orthogonal to it. -/
private theorem inner_add_sq_mul_inner_nonneg_of_twoNonneg {T : E →ₗ[ℝ] E}
    (h2 : ∀ x y, Orthonormal ℝ ![x, y] → 0 ≤ ⟪T x, x⟫ + ⟪T y, y⟫) {u y : E} (hy : ‖y‖ = 1)
    (huy : ⟪u, y⟫ = 0) : 0 ≤ ⟪T u, u⟫ + ‖u‖ ^ 2 * ⟪T y, y⟫ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h := h2 (‖u‖⁻¹ • u) y (orthonormal_pair_iff.mpr
    ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne'], hy,
      by rw [real_inner_smul_left, huy, mul_zero]⟩)
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h
  have h' := mul_nonneg (sq_nonneg ‖u‖) h
  have hcancel : ‖u‖ ^ 2 * (‖u‖⁻¹ * (‖u‖⁻¹ * ⟪T u, u⟫)) = ⟪T u, u⟫ := by
    field_simp
  linarith [mul_add (‖u‖ ^ 2) (‖u‖⁻¹ * (‖u‖⁻¹ * ⟪T u, u⟫)) ⟪T y, y⟫]

/-- **The first-order condition at a supporting two-plane.** If a symmetric operator `T` is
2-nonnegative and `⟪T x, x⟫ + ⟪T y, y⟫ = 0` for an orthonormal pair `x, y`, then `T x` is
orthogonal to every `z` orthogonal to `x` and `y`. -/
theorem IsSymmetric.inner_map_eq_zero_of_twoNonneg {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (h2 : ∀ x y, Orthonormal ℝ ![x, y] → 0 ≤ ⟪T x, x⟫ + ⟪T y, y⟫) {x y z : E}
    (hxy : Orthonormal ℝ ![x, y]) (h0 : ⟪T x, x⟫ + ⟪T y, y⟫ = 0) (hxz : ⟪x, z⟫ = 0)
    (hyz : ⟪y, z⟫ = 0) : ⟪T x, z⟫ = 0 := by
  obtain ⟨hx, hy, hxy0⟩ := orthonormal_pair_iff.mp hxy
  -- Move `x` towards `z`: the sum over the pair `x + t z, y` is a nonnegative quadratic in `t`
  -- vanishing at `t = 0`.
  have hquad (t : ℝ) : 0 ≤ (⟪T z, z⟫ + ‖z‖ ^ 2 * ⟪T y, y⟫) * (t * t) + 2 * ⟪T x, z⟫ * t + 0 := by
    have h := inner_add_sq_mul_inner_nonneg_of_twoNonneg h2 hy (u := x + t • z)
      (by rw [inner_add_left, real_inner_smul_left, hxy0, real_inner_comm, hyz]; ring)
    have hnorm : ‖x + t • z‖ ^ 2 = 1 + t ^ 2 * ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hxz, real_inner_comm, hxz]
      ring
    rw [hnorm, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hT z x, real_inner_comm (T x) z] at h
    nlinarith [h, h0]
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  nlinarith [sq_nonneg ⟪T x, z⟫]

variable [FiniteDimensional ℝ E]

/-- **A supporting two-plane is invariant.** If a symmetric operator `T` is 2-nonnegative and
`⟪T x, x⟫ + ⟪T y, y⟫ = 0` for an orthonormal pair `x, y`, then `T` maps the span of `x` and `y`
into itself. -/
theorem IsSymmetric.map_mem_span_pair_of_twoNonneg {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (h2 : ∀ x y, Orthonormal ℝ ![x, y] → 0 ≤ ⟪T x, x⟫ + ⟪T y, y⟫) {x y : E}
    (hxy : Orthonormal ℝ ![x, y]) (h0 : ⟪T x, x⟫ + ⟪T y, y⟫ = 0) :
    ∀ v ∈ Submodule.span ℝ {x, y}, T v ∈ Submodule.span ℝ {x, y} := by
  obtain ⟨hx, hy, hxy0⟩ := orthonormal_pair_iff.mp hxy
  have hyx : Orthonormal ℝ ![y, x] :=
    orthonormal_pair_iff.mpr ⟨hy, hx, by rw [real_inner_comm, hxy0]⟩
  have key (w : E) (hw : ∀ z, ⟪x, z⟫ = 0 → ⟪y, z⟫ = 0 → ⟪w, z⟫ = 0) :
      w ∈ Submodule.span ℝ {x, y} := by
    rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ {x, y}), Submodule.mem_orthogonal]
    intro z hz
    rw [Submodule.mem_orthogonal] at hz
    rw [real_inner_comm]
    exact hw z (hz x (Submodule.subset_span (by simp))) (hz y (Submodule.subset_span (by simp)))
  have hTx : T x ∈ Submodule.span ℝ {x, y} :=
    key _ fun z hxz hyz ↦ hT.inner_map_eq_zero_of_twoNonneg h2 hxy h0 hxz hyz
  have hTy : T y ∈ Submodule.span ℝ {x, y} :=
    key _ fun z hxz hyz ↦ hT.inner_map_eq_zero_of_twoNonneg h2 hyx (by linarith) hyz hxz
  have hle : Submodule.span ℝ {x, y} ≤ (Submodule.span ℝ {x, y}).comap T :=
    Submodule.span_le.mpr fun v hv ↦ by
      rcases hv with rfl | rfl
      · exact hTx
      · exact hTy
  exact fun v hv ↦ hle hv

/-- **An eigenbasis adapted to an invariant subspace.** A symmetric operator `T` with an invariant
subspace `P` has an orthonormal eigenbasis, indexed by the disjoint union of bases of `P` and of
`Pᗮ`, whose vectors with index `⟨true, k⟩` lie in `P` and those with index `⟨false, k⟩` in `Pᗮ`. -/
theorem IsSymmetric.exists_orthonormalBasis_sigma_of_invariant {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {P : Submodule ℝ E} (hP : ∀ v ∈ P, T v ∈ P) :
    ∃ (φ : OrthonormalBasis (Σ c : Bool, Fin (finrank ℝ ↥(cond c P Pᗮ))) ℝ E)
      (μ : (Σ c : Bool, Fin (finrank ℝ ↥(cond c P Pᗮ))) → ℝ),
      (∀ a, T (φ a) = μ a • φ a) ∧ ∀ a, φ a ∈ cond a.1 P Pᗮ := by
  have hP' : ∀ v ∈ Pᗮ, T v ∈ Pᗮ := fun v hv ↦ (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ by
    rw [← hT u v]
    exact (Submodule.mem_orthogonal _ _).mp hv _ (hP u hu)
  have hinv (c : Bool) : ∀ v ∈ cond c P Pᗮ, T v ∈ cond c P Pᗮ := by cases c <;> assumption
  have hV := Submodule.orthogonalFamily_self (𝕜 := ℝ) (K := P)
  have hint : DirectSum.IsInternal fun c : Bool ↦ cond c P Pᗮ :=
    hV.isInternal_iff.mpr (by
      rw [iSup_bool_eq, Bool.cond_true, Bool.cond_false, Submodule.sup_orthogonal_of_hasOrthogonalProjection,
        Submodule.top_orthogonal_eq_bot])
  let v (c : Bool) := (hT.restrict_invariant (hinv c)).eigenvectorBasis rfl
  refine ⟨hint.collectedOrthonormalBasis hV v,
    fun a ↦ (hT.restrict_invariant (hinv a.1)).eigenvalues rfl a.2, fun a ↦ ?_,
    hint.collectedOrthonormalBasis_mem hV v⟩
  have hcoe : hint.collectedOrthonormalBasis hV v a = (v a.1 a.2 : E) := by
    simp [DirectSum.IsInternal.collectedOrthonormalBasis]
  have h := (hT.restrict_invariant (hinv a.1)).apply_eigenvectorBasis rfl a.2
  rw [hcoe]
  exact congrArg Subtype.val h

/-- **The eigenbasis adapted to a supporting two-plane.** Let the symmetric operator `T` be
2-nonnegative, and let `x, y` be an orthonormal pair with `⟪T x, x⟫ + ⟪T y, y⟫ = 0`. Then `T` has
an orthonormal eigenbasis `(φₚ)` with eigenvalues `μₚ` and two indices `i`, `j` such that
`μᵢ + μⱼ ≥ 0`, every other eigenvalue is nonnegative, and `φᵢ, φⱼ` span the plane of `x, y`, in
the sense that `⟪S φᵢ, φᵢ⟫ + ⟪S φⱼ, φⱼ⟫ = ⟪S x, x⟫ + ⟪S y, y⟫` for every operator `S`. -/
theorem IsSymmetric.exists_orthonormalBasis_of_twoNonneg_of_eq_zero {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) (h2 : ∀ x y, Orthonormal ℝ ![x, y] → 0 ≤ ⟪T x, x⟫ + ⟪T y, y⟫)
    {x y : E} (hxy : Orthonormal ℝ ![x, y]) (h0 : ⟪T x, x⟫ + ⟪T y, y⟫ = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (φ : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (i j : ι),
      (∀ p, T (φ p) = μ p • φ p) ∧ 0 ≤ μ i + μ j ∧ (∀ k, k ≠ i → k ≠ j → 0 ≤ μ k) ∧
        ∀ S : E →ₗ[ℝ] E, ⟪S (φ i), φ i⟫ + ⟪S (φ j), φ j⟫ = ⟪S x, x⟫ + ⟪S y, y⟫ := by
  set P := Submodule.span ℝ {x, y}
  obtain ⟨φ, μ, hφ, hmem⟩ :=
    hT.exists_orthonormalBasis_sigma_of_invariant (hT.map_mem_span_pair_of_twoNonneg h2 hxy h0)
  have hfin : finrank ℝ ↥(cond true P Pᗮ) = 2 := by
    have h := finrank_span_eq_card hxy.linearIndependent
    rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at h
  let i : Σ c : Bool, Fin (finrank ℝ ↥(cond c P Pᗮ)) := ⟨true, ⟨0, by omega⟩⟩
  let j : Σ c : Bool, Fin (finrank ℝ ↥(cond c P Pᗮ)) := ⟨true, ⟨1, by omega⟩⟩
  have hij : i ≠ j := by simp [i, j]
  have hpair (p q) (hpq : p ≠ q) : Orthonormal ℝ ![φ p, φ q] :=
    orthonormal_pair_iff.mpr ⟨φ.orthonormal.1 p, φ.orthonormal.1 q, φ.orthonormal.2 hpq⟩
  have hμ (p) : ⟪T (φ p), φ p⟫ = μ p := by
    rw [hφ, real_inner_smul_left, real_inner_self_eq_norm_sq, φ.orthonormal.1 p]
    ring
  have htr (S : E →ₗ[ℝ] E) : ⟪S (φ i), φ i⟫ + ⟪S (φ j), φ j⟫ = ⟪S x, x⟫ + ⟪S y, y⟫ :=
    inner_add_inner_eq_of_orthonormal_of_mem_span_pair S hxy (hpair i j hij) (hmem i) (hmem j)
  have hsum : μ i + μ j = 0 := by rw [← hμ i, ← hμ j, htr T, h0]
  refine ⟨_, inferInstance, φ, μ, i, j, hφ, hsum.ge, fun k hki hkj ↦ ?_, htr⟩
  have h₁ := h2 _ _ (hpair i k (Ne.symm hki))
  have h₂ := h2 _ _ (hpair j k (Ne.symm hkj))
  rw [hμ, hμ] at h₁ h₂
  linarith

end LinearMap
