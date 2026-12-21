/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic

/-!
# Symmetric operators with 2-nonnegative quadratic form

An operator `T` on a finite-dimensional real inner product space is *2-nonnegative* if
`⟪T x, x⟫ + ⟪T y, y⟫ ≥ 0` for every orthonormal pair `x, y`, that is, if its two smallest
eigenvalues have nonnegative sum when `T` is symmetric. Such a symmetric operator has at most one
negative eigenvalue `λ`, and every other eigenvalue is at least `-λ`. In terms of quadratic forms:
there are `μ ≥ 0` and a vector `v` with `‖v‖ ≤ 1` such that

`⟪T x, x⟫ ≥ μ (‖x‖² - 2 ⟪v, x⟫²)` for all `x`,

namely `μ = max 0 (-λ)` and `v` a unit eigenvector for the smallest eigenvalue; a general
operator has the quadratic form of its symmetric part `(T + T†) / 2`. Summing this
bound over orthonormal families gives lower bounds on partial traces of `T` through Bessel's
inequality, which is how Böhm and Wilking estimate the Ricci and scalar curvature of a curvature
operator from its smallest eigenvalue.

## Main results

* `LinearMap.exists_mul_le_inner_map_self_of_twoNonneg`: the quadratic-form bound above, for
  any operator whose quadratic form is 2-nonnegative.
* `LinearMap.inner_selfAdjointPart_apply_self`: an operator and its symmetric part have the same
  quadratic form.

## References

* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*,
  Ann. of Math. 167 (2008), 1079–1097, Section 3.
-/

public section

open scoped RealInnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An operator `T` has the same quadratic form as its symmetric part `(T + T†) / 2`. -/
theorem inner_selfAdjointPart_apply_self (T : E →ₗ[ℝ] E) (x : E) :
    ⟪(selfAdjointPart ℝ T : E →ₗ[ℝ] E) x, x⟫ = ⟪T x, x⟫ := by
  simp [selfAdjointPart_apply_coe, inner_add_left, real_inner_smul_left,
    LinearMap.star_eq_adjoint, adjoint_inner_left, real_inner_comm (T x)]
  ring

/-- The symmetric case of `LinearMap.exists_mul_le_inner_map_self_of_twoNonneg`, read off an
orthonormal eigenbasis. -/
private theorem IsSymmetric.exists_mul_le_inner_map_self_of_twoNonneg {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric)
    (h2 : ∀ x y, Orthonormal ℝ ![x, y] → 0 ≤ ⟪T x, x⟫ + ⟪T y, y⟫) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∃ v : E, ‖v‖ ≤ 1 ∧ ∀ x, μ * (‖x‖ ^ 2 - 2 * ⟪v, x⟫ ^ 2) ≤ ⟪T x, x⟫ := by
  by_cases hpos : ∀ x, 0 ≤ ⟪T x, x⟫
  · exact ⟨0, le_rfl, 0, by simp, fun x ↦ by simpa using hpos x⟩
  simp only [not_forall, not_le] at hpos
  obtain ⟨x₀, hx₀⟩ := hpos
  have hn : 0 < Module.finrank ℝ E :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x₀, fun h ↦ by simp [h] at hx₀⟩
  -- Diagonalize `T` in an orthonormal basis `e`, with decreasingly sorted eigenvalues `α`, and
  -- let `α i₀` be the last, hence smallest, eigenvalue.
  set e := hT.eigenvectorBasis rfl
  set α := hT.eigenvalues rfl
  set i₀ : Fin (Module.finrank ℝ E) := ⟨Module.finrank ℝ E - 1, by omega⟩
  have hi₀ (i) : α i₀ ≤ α i :=
    hT.eigenvalues_antitone rfl (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt))
  have hTe (i) : T (e i) = α i • e i := by
    rw [hT.apply_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq]
  -- Every other eigenvalue is at least `-α i₀`, by 2-nonnegativity on `e i₀, e i`.
  have hα (i) (hi : i ≠ i₀) : max 0 (-α i₀) ≤ α i := by
    have h := h2 (e i₀) (e i) (by
      rw [orthonormal_iff_ite]
      intro j k
      fin_cases j <;> fin_cases k <;> simp [e.inner_eq_ite, hi, Ne.symm hi])
    simp only [hTe, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1,
      one_pow, mul_one] at h
    exact max_le (by linarith [hi₀ i]) (by linarith)
  refine ⟨max 0 (-α i₀), le_max_left _ _, e i₀, (e.orthonormal.1 i₀).le, fun x ↦ ?_⟩
  -- Expand both sides in the eigenbasis.
  have hexp : ⟪T x, x⟫ = ∑ i, α i * ⟪e i, x⟫ ^ 2 := by
    simpa only [RCLike.re_to_real, OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs,
      sq_abs] using hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl x
  rw [hexp, ← e.sum_sq_inner_right x, mul_sub, Finset.mul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, max 0 (-α i₀) * ⟪e i, x⟫ ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i₀, α i * ⟪e i, x⟫ ^ 2 :=
    Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (hα i (Finset.ne_of_mem_erase hi)) (sq_nonneg _)
  have h0 : -max 0 (-α i₀) ≤ α i₀ := by
    rw [neg_le]; exact le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_right h0 (sq_nonneg ⟪e i₀, x⟫), le_max_left 0 (-α i₀),
    sq_nonneg ⟪e i₀, x⟫]

/-- An operator `T` whose quadratic form has nonnegative sum on every orthonormal pair satisfies
`μ (‖x‖² - 2 ⟪v, x⟫²) ≤ ⟪T x, x⟫` for all `x`, for some `μ ≥ 0` and some `v` with `‖v‖ ≤ 1`. For
symmetric `T` one can take for `-μ` the smallest eigenvalue of `T` when it is negative, and for
`v` a unit eigenvector for it; in general, those of the symmetric part of `T`. -/
theorem exists_mul_le_inner_map_self_of_twoNonneg {T : E →ₗ[ℝ] E}
    (h2 : ∀ x y, Orthonormal ℝ ![x, y] → 0 ≤ ⟪T x, x⟫ + ⟪T y, y⟫) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∃ v : E, ‖v‖ ≤ 1 ∧ ∀ x, μ * (‖x‖ ^ 2 - 2 * ⟪v, x⟫ ^ 2) ≤ ⟪T x, x⟫ := by
  -- The quadratic form of `T` is that of its symmetric part `(T + T†) / 2`, which is
  -- Mathlib's `selfAdjointPart`.
  have hSsymm : (selfAdjointPart ℝ T : E →ₗ[ℝ] E).IsSymmetric :=
    isSymmetric_iff_isSelfAdjoint _ |>.mpr (selfAdjointPart ℝ T).property
  simpa only [inner_selfAdjointPart_apply_self] using
    hSsymm.exists_mul_le_inner_map_self_of_twoNonneg
      (by simpa only [inner_selfAdjointPart_apply_self])

end LinearMap
