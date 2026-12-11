/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# The second singular value off a top singular vector

The largest singular value `σ₀` of a linear map `A` bounds its stretch `‖A x‖ / ‖x‖` everywhere.
If a nonzero vector `w` attains a bound `c` on this stretch, with `A† A w = c² w`, then on the
orthogonal complement of `w` the stretch of `A` is at most the second singular value `σ₁`. Unlike
`LinearMap.norm_apply_le_singularValues_mul_norm`, the vector `w` need not belong to the
right singular basis chosen by `LinearMap.rightSingularBasis`, which matters when `σ₀` is a
repeated singular value. This is the form of the min-max principle behind spectral expansion of
regular graphs, where `w` is the constant vector.

## Main results

* `LinearMap.norm_apply_le_singularValues_one_mul_norm_of_inner_eq_zero`: if `‖A y‖ ≤ c ‖y‖`
  for every `y`, `A† A w = c² w` with `w ≠ 0`, and `x` is orthogonal to `w`, then
  `‖A x‖ ≤ σ₁ ‖x‖`.
* `LinearMap.singularValues_one_le_of_norm_apply_le_of_inner_eq_zero`: conversely, if `A`
  stretches every vector orthogonal to some `w` by at most `c ≥ 0`, then `σ₁ ≤ c`.
-/

public section

open Module
open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- On the plane spanned by orthogonal vectors `w` and `x` whose images are orthogonal, if `A`
stretches `w` by `c` and `x` by more than `s`, with `0 ≤ s < c`, then it stretches every nonzero
vector of the plane by more than `s`. -/
private theorem mul_norm_lt_norm_apply_of_mem_span_pair (A : E →ₗ[𝕜] F) {s c : ℝ} {w x v : E}
    (hs : 0 ≤ s) (hsc : s < c) (hx : ⟪w, x⟫_𝕜 = 0) (hAwx : ⟪A w, A x⟫_𝕜 = 0)
    (hAw : ‖A w‖ ^ 2 = c ^ 2 * ‖w‖ ^ 2) (hAx : s * ‖x‖ < ‖A x‖)
    (hv : v ∈ Submodule.span 𝕜 {w, x}) (hv0 : v ≠ 0) : s * ‖v‖ < ‖A v‖ := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  by_contra! hle
  -- Pythagoras in the source and in the target.
  have hab : ⟪a • w, b • x⟫_𝕜 = 0 := by simp [inner_smul_left, inner_smul_right, hx]
  have hAab : ⟪a • A w, b • A x⟫_𝕜 = 0 := by simp [inner_smul_left, inner_smul_right, hAwx]
  have hnv := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hab
  have hnAv := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hAab
  rw [norm_smul, norm_smul] at hnv hnAv
  rw [map_add, map_smul, map_smul] at hle
  have hsq := mul_self_le_mul_self (norm_nonneg _) hle
  rw [hnAv] at hsq
  -- With `α = ‖a w‖²` and `β = ‖b‖²` this reads
  -- `(c² - s²) α + β (‖A x‖² - s² ‖x‖²) ≤ 0`, with both coefficients positive.
  have c₀ : 0 < c ^ 2 - s ^ 2 := by nlinarith
  have c₁ : 0 < ‖A x‖ ^ 2 - s ^ 2 * ‖x‖ ^ 2 := by nlinarith [mul_nonneg hs (norm_nonneg x)]
  have key : (c ^ 2 - s ^ 2) * (‖a‖ * ‖w‖) ^ 2 + ‖b‖ ^ 2 * (‖A x‖ ^ 2 - s ^ 2 * ‖x‖ ^ 2) ≤ 0 := by
    have e : ‖a‖ * ‖A w‖ * (‖a‖ * ‖A w‖) = c ^ 2 * (‖a‖ * ‖w‖) ^ 2 := by
      linear_combination ‖a‖ ^ 2 * hAw
    have e' : s * ‖a • w + b • x‖ * (s * ‖a • w + b • x‖) =
        s ^ 2 * ((‖a‖ * ‖w‖) ^ 2 + ‖b‖ ^ 2 * ‖x‖ ^ 2) := by
      linear_combination s ^ 2 * hnv
    nlinarith [e, e', hsq]
  have hα : (‖a‖ * ‖w‖) ^ 2 = 0 := by
    nlinarith [mul_nonneg (sq_nonneg ‖b‖) c₁.le, sq_nonneg (‖a‖ * ‖w‖)]
  have hβ : ‖b‖ ^ 2 = 0 := by
    nlinarith [mul_nonneg c₀.le (sq_nonneg (‖a‖ * ‖w‖)), sq_nonneg ‖b‖]
  have : ‖a • w + b • x‖ * ‖a • w + b • x‖ = 0 := by nlinarith [hα, hβ, hnv]
  exact hv0 (norm_eq_zero.mp (mul_self_eq_zero.mp this))

/-- **The second singular value off a top singular vector.** Let `c` bound the stretch of `A`,
`‖A y‖ ≤ c ‖y‖` for every `y`, and let `w ≠ 0` satisfy `A† A w = c² w`, so that `w` attains
the bound and `c` is the largest singular value. Then every `x` orthogonal to `w` satisfies
`‖A x‖ ≤ σ₁ ‖x‖`. -/
theorem norm_apply_le_singularValues_one_mul_norm_of_inner_eq_zero (A : E →ₗ[𝕜] F) {c : ℝ}
    (hc : ∀ y, ‖A y‖ ≤ c * ‖y‖) {w x : E} (hw0 : w ≠ 0)
    (hw : adjoint A (A w) = ((c ^ 2 : ℝ) : 𝕜) • w) (hx : ⟪w, x⟫_𝕜 = 0) :
    ‖A x‖ ≤ A.singularValues 1 * ‖x‖ := by
  have hs₁ := A.singularValues_nonneg 1
  rcases le_or_gt c (A.singularValues 1) with h | h
  · exact (hc x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  -- If `σ₁ < c` and `‖A x‖ > σ₁ ‖x‖`, then `A` stretches every nonzero vector of the plane
  -- spanned by `w` and `x` by more than `σ₁`, against the min-max principle.
  by_contra! hlt
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hlt
  -- `A` maps the orthogonal pair `w`, `x` to an orthogonal pair, and stretches `w` by `c`.
  have hAwx : ⟪A w, A x⟫_𝕜 = 0 := by
    rw [← adjoint_inner_left, hw, inner_smul_left, hx, mul_zero]
  have hAw : ‖A w‖ ^ 2 = c ^ 2 * ‖w‖ ^ 2 := by
    have h' : ⟪A w, A w⟫_𝕜 = ((c ^ 2 : ℝ) : 𝕜) * ⟪w, w⟫_𝕜 := by
      rw [← adjoint_inner_left, hw, inner_smul_left, RCLike.conj_ofReal]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h'
    exact_mod_cast h'
  -- The plane spanned by `w` and `x` contains a unit vector `v` with `‖A v‖ ≤ σ₁`.
  have hli : LinearIndependent 𝕜 ![w, x] :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (by simp [Fin.forall_fin_two, hw0, hx0])
      (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [inner_eq_zero_symm])
  have hV : 1 + 1 ≤ finrank 𝕜 (Submodule.span 𝕜 {w, x}) := by
    have := finrank_span_eq_card hli
    rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at this
    omega
  obtain ⟨v, hvV, hv1, hAv⟩ := A.exists_unit_vector_norm_apply_le_singularValues _ hV
  have := A.mul_norm_lt_norm_apply_of_mem_span_pair hs₁ h hx hAwx hAw hlt hvV
    (by rintro rfl; simp at hv1)
  rw [hv1, mul_one] at this
  exact this.not_ge hAv

/-- **The second singular value from a bound off one vector.** If `A` stretches every vector
orthogonal to a fixed vector `w` by at most `c ≥ 0`, then the second singular value of `A` is at
most `c`: the plane spanned by the first two right singular vectors, on which `A` stretches every
vector by at least `σ₁`, contains a nonzero vector orthogonal to `w`. -/
theorem singularValues_one_le_of_norm_apply_le_of_inner_eq_zero (A : E →ₗ[𝕜] F) {c : ℝ}
    (hc : 0 ≤ c) (w : E) (h : ∀ x, ⟪w, x⟫_𝕜 = 0 → ‖A x‖ ≤ c * ‖x‖) :
    A.singularValues 1 ≤ c := by
  rcases le_or_gt (finrank 𝕜 E) 1 with hE | hE
  · rw [A.singularValues_of_finrank_le hE]
    exact hc
  set e := A.rightSingularBasis
  have hS (i : Fin (finrank 𝕜 E)) (hi : (i : ℕ) ≤ 1) : e i ∈ e.spanIndices {i | (i : ℕ) ≤ 1} :=
    e.mem_spanIndices_of_mem hi
  -- A nonzero vector of the plane spanned by `e₀` and `e₁` that is orthogonal to `w`.
  obtain ⟨y, hyS, hy0, hwy⟩ : ∃ y ∈ e.spanIndices {i | (i : ℕ) ≤ 1}, y ≠ 0 ∧ ⟪w, y⟫_𝕜 = 0 := by
    set e₀ := e ⟨0, by omega⟩
    set e₁ := e ⟨1, hE⟩
    by_cases hx : ⟪w, e₁⟫_𝕜 • e₀ - ⟪w, e₀⟫_𝕜 • e₁ = 0
    · have h₁ : ⟪w, e₁⟫_𝕜 = 0 := by
        have := congrArg (fun z ↦ ⟪e₀, z⟫_𝕜) hx
        simpa [e₀, e₁, inner_sub_right, inner_smul_right, e.inner_eq_ite] using this
      exact ⟨e₁, hS _ le_rfl, e.orthonormal.ne_zero _, h₁⟩
    · refine ⟨_, Submodule.sub_mem _ (Submodule.smul_mem _ _ (hS _ zero_le_one))
        (Submodule.smul_mem _ _ (hS _ le_rfl)), hx, ?_⟩
      rw [inner_sub_right, inner_smul_right, inner_smul_right, mul_comm, sub_self]
  exact le_of_mul_le_mul_right ((A.singularValues_mul_norm_le_norm_apply hyS).trans (h y hwy))
    (norm_pos_iff.2 hy0)

end LinearMap
