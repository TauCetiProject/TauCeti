/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Basic
public import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
import TauCeti.Order.Northcott.Prod

/-!
# Spectral truncation of the graded tensor sum

Let `S` and `T` be self-adjoint operators on Hilbert spaces `E` and `F` with Hilbert bases `b` and
`c` of eigenvectors and real eigenvalues `λ i` and `μ j`, let `Γ` be a grading of `E` which
anticommutes with `S`, and let `D = S ⊗ 1 + Γ ⊗ T` be their graded tensor sum on `E ⊗̂ F`
(`HilbertBasis.gradedTensorSum`), whose square `S² ⊗ 1 + 1 ⊗ T²` is the diagonal operator with
coefficients `λ i ² + μ j ²` in the product basis `b i ⊗ c j`. The *spectral truncation* of `D` at
`C` is the coordinate projection

`Π_C = (b ⊗ c).projection {(i, j) | λ i ² + μ j ² ≤ C}`

onto the eigenvectors of `D²` with eigenvalues at most `C`. Bounded operators `T'` on `E ⊗̂ F`,
such as the amplified smoothing remainders `R ⊗ 1` of an elliptic factor, are approximated from
the graph space of `D` by the finite-rank operators `T' Π_C`. This file shows:

* **Finite rank.** If `S` and `T` have compact resolvent, only finitely many pairs `(i, j)` satisfy
  `λ i ² + μ j ² ≤ C`, so `Π_C` has finite rank
  (`HilbertBasis.hasFiniteRange_projection_setOf_sq_add_sq_le`).
* **Gradings and `D`.** `Π_C` commutes with every tensor product `K ⊗ K'` of operators which only
  connect basis vectors with the same squared eigenvalue
  (`HilbertBasis.projection_comp_mapLCompletion`), such as the gradings `Γ ⊗ 1` and `Γ ⊗ Γ'`. It
  maps every vector into the domain of `D` (`HilbertBasis.projection_mem_gradedTensorSum_domain`)
  and commutes with `D` (`HilbertBasis.projection_mem_graph_gradedTensorSum`).
* **The truncation estimate.** For every bounded operator `T'` on `E ⊗̂ F` and every `R ≥ 0`,

  `R ‖T' u - T' (Π_{R²} u)‖ ≤ ‖T'‖ ‖D u‖` for `u` in the domain of `D`

  (`HilbertBasis.mul_norm_apply_sub_apply_projection_le_mul_norm_gradedTensorSum_apply`), since the
  coordinates of `u - Π_{R²} u` live where `λ i ² + μ j ² > R²` and `‖D u‖²` is the sum of
  `(λ i ² + μ j ²) |⟪b i ⊗ c j, u⟫|²`. So on the graph space of `D`, with its inclusion
  `J : dom D → E ⊗̂ F`, `‖T' J - T' Π_{R²} J‖ ≤ ‖T'‖ / R`
  (`HilbertBasis.norm_comp_graphFst_sub_comp_projection_comp_graphFst_le`), and the finite-rank
  operators `T' Π_{R²} J` converge to `T' J` in operator norm as `R → ∞`
  (`HilbertBasis.tendsto_norm_comp_graphFst_sub_comp_projection_comp_graphFst`).

For first-order elliptic operators `P` and `Q`, `S` and `T` are the operators `[[0, P†], [P, 0]]`
and `[[0, Q†], [Q, 0]]`, and the graph space of `D` is the common domain of the amplifications of
`S` and `T`, with an equivalent norm
(`HilbertBasis.norm_sq_add_norm_sq_eq_two_mul_norm_sq_add_norm_gradedTensorSum_apply_sq`). Its
grading `Γ ⊗ Γ'` commutes with `Π_C`, so the truncated operators `T' Π_C` are odd whenever `T'` is.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530, for the graded product `D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §VI.5 (compact operators as norm limits of finite-rank operators).
-/

public section

noncomputable section

open UniformSpace TensorProduct LinearPMap
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} {lam : ι → ℝ} {mu : κ → ℝ}

/-! ### Finite rank -/

/-- **Finitely many eigenvalues of `D²` below every bound.** If the diagonal operators
`S = b.diagonalPMap λ` and `T = c.diagonalPMap μ` have compact resolvent, then only finitely many
pairs `(i, j)` satisfy `λ i ² + μ j ² ≤ C`. -/
theorem finite_setOf_sq_add_sq_le
    (hS : (b.diagonalPMap fun i ↦ (lam i : 𝕜)).HasCompactResolvent)
    (hT : (c.diagonalPMap fun j ↦ (mu j : 𝕜)).HasCompactResolvent) (C : ℝ) :
    {p : ι × κ | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ C}.Finite :=
  have := northcott_sq_of_hasCompactResolvent_diagonalPMap hS
  have := northcott_sq_of_hasCompactResolvent_diagonalPMap hT
  (Northcott.prod_add (fun i ↦ lam i ^ 2) fun j ↦ mu j ^ 2).finite_le C

/-- **The spectral truncation has finite rank.** If `S = b.diagonalPMap λ` and
`T = c.diagonalPMap μ` have compact resolvent, then the projection onto the vectors `b i ⊗ c j`
of the product basis with `λ i ² + μ j ² ≤ C` has finite rank. -/
theorem hasFiniteRange_projection_setOf_sq_add_sq_le
    (hS : (b.diagonalPMap fun i ↦ (lam i : 𝕜)).HasCompactResolvent)
    (hT : (c.diagonalPMap fun j ↦ (mu j : 𝕜)).HasCompactResolvent) (C : ℝ) :
    ((b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ C} :
      Completion (E ⊗[𝕜] F) →ₗ[𝕜] Completion (E ⊗[𝕜] F)).HasFiniteRange :=
  hasFiniteRange_projection _ _ (finite_setOf_sq_add_sq_le hS hT C)

/-! ### Commuting with tensor products of operators -/

/-- **The spectral truncation commutes with level-preserving tensor products.** Let `K` on `E` only
connect basis vectors `b i` and `b k` with `λ k ² = λ i ²`, and `K'` on `F` only connect `c j` and
`c l` with `μ l ² = μ j ²`. Then `K ⊗ K'` commutes with the projection onto the vectors
`b i ⊗ c j` with `λ i ² + μ j ² ≤ C`. Gradings anticommuting with `S` and `T`, which connect
`b i` only to `b k` with `λ k = -λ i`, are examples. -/
theorem projection_comp_mapLCompletion {K : E →L[𝕜] E} {K' : F →L[𝕜] F}
    (hK : ∀ i k, ⟪b k, K (b i)⟫_𝕜 ≠ 0 → lam k ^ 2 = lam i ^ 2)
    (hK' : ∀ j l, ⟪c l, K' (c j)⟫_𝕜 ≠ 0 → mu l ^ 2 = mu j ^ 2) (C : ℝ) :
    (b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ C} ∘L mapLCompletion K K' =
      mapLCompletion K K' ∘L (b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ C} := by
  refine (b.tensorProduct c).ext_inner_apply (b.tensorProduct c) fun q p ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, inner_projection_right, projection_apply_self,
    Set.indicator_apply, Set.mem_ofPred_eq]
  -- Only entries with `λ q.1 ² = λ p.1 ²` and `μ q.2 ² = μ p.2 ²` are nonzero.
  by_cases h : ⟪b q.1, K (b p.1)⟫_𝕜 * ⟪c q.2, K' (c p.2)⟫_𝕜 = 0
  · split_ifs <;> simp [inner_tensorProduct_mapLCompletion_tensorProduct, h]
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    have hq : lam q.1 ^ 2 + mu q.2 ^ 2 ≤ C ↔ lam p.1 ^ 2 + mu p.2 ^ 2 ≤ C := by
      rw [hK _ _ h₁, hK' _ _ h₂]
    simp only [hq]
    split_ifs <;> simp

/-- **The spectral truncation commutes with level-preserving amplifications.** If `K` on `E` only
connects basis vectors `b i` and `b k` with `λ k ² = λ i ²`, then `K ⊗ 1` commutes with the
projection onto the vectors `b i ⊗ c j` with `λ i ² + μ j ² ≤ C`. -/
theorem projection_comp_rTensorCompletion {K : E →L[𝕜] E}
    (hK : ∀ i k, ⟪b k, K (b i)⟫_𝕜 ≠ 0 → lam k ^ 2 = lam i ^ 2) (C : ℝ) :
    (b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ C} ∘L K.rTensorCompletion F =
      K.rTensorCompletion F ∘L
        (b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ C} := by
  rw [ContinuousLinearMap.rTensorCompletion_eq_mapLCompletion]
  refine projection_comp_mapLCompletion hK (fun j l h ↦ ?_) C
  obtain rfl : l = j := by_contra fun hlj ↦ h (c.orthonormal.inner_eq_zero hlj)
  rfl

/-! ### The truncation and the graded tensor sum -/

/-- **The spectral truncation maps into the domain of `D`.** For every `C`, the projection onto the
vectors `b i ⊗ c j` with `λ i ² + μ j ² ≤ C` maps every vector of `E ⊗̂ F` into the domain of the
graded tensor sum `D = S ⊗ 1 + Γ ⊗ T`. -/
theorem projection_mem_gradedTensorSum_domain (Γ : E →L[𝕜] E) (C : ℝ) (u : Completion (E ⊗[𝕜] F)) :
    (b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ C} u ∈
      (b.gradedTensorSum c lam mu Γ).domain := by
  rw [mem_gradedTensorSum_domain_iff]
  -- The weighted coordinates are bounded by `max C 0` times the squared coordinates of `u`.
  refine (((b.tensorProduct c).hasSum_norm_inner_sq u).summable.mul_left (max C 0)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun p ↦ ?_
  rw [inner_projection_right, Set.indicator_apply]
  split_ifs with hp
  · exact mul_le_mul_of_nonneg_right (hp.trans (le_max_left C 0)) (by positivity)
  · calc _ = (0 : ℝ) := by simp
      _ ≤ _ := mul_nonneg (le_max_right C 0) (sq_nonneg _)

variable [CompleteSpace E] {Γ : E →L[𝕜] E} (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
  (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)

omit [CompleteSpace E] in
include hΓb in
/-- **The spectral truncation commutes with `D`.** For a grading `Γ` that only connects `b i` to
basis vectors `b k` with `λ k = -λ i`, the projection `Π` onto the vectors `b i ⊗ c j` with
`λ i ² + μ j ² ≤ C` commutes with `D = S ⊗ 1 + Γ ⊗ T`: if `(u, v)` lies on the graph of `D`, so
does `(Π u, Π v)`. -/
theorem projection_mem_graph_gradedTensorSum (C : ℝ) {u v : Completion (E ⊗[𝕜] F)}
    (huv : (u, v) ∈ (b.gradedTensorSum c lam mu Γ).graph) :
    ((b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ C} u,
        (b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ C} v) ∈
      (b.gradedTensorSum c lam mu Γ).graph := by
  set Pr := (b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ C}
  -- `Pr` is diagonal in the product basis, so it preserves the graphs of `S ⊗ 1` and `1 ⊗ T`.
  have hPr (e : ι × κ → 𝕜) {x y : Completion (E ⊗[𝕜] F)}
      (hxy : (x, y) ∈ ((b.tensorProduct c).diagonalPMap e).graph) :
      (Pr x, Pr y) ∈ ((b.tensorProduct c).diagonalPMap e).graph := by
    refine (b.tensorProduct c).map_mem_graph_diagonalPMap Pr (fun q p h ↦ ?_) hxy
    simp only [Pr, projection_apply_self, Set.indicator_apply] at h
    split_ifs at h
    · obtain rfl : q = p :=
        by_contra fun hqp ↦ h ((b.tensorProduct c).orthonormal.inner_eq_zero hqp)
      rfl
    · simp at h
  have hu : u ∈ (b.gradedTensorSum c lam mu Γ).domain := mem_domain_of_mem_graph huv
  rw [(image_iff hu).2 huv, gradedTensorSum_apply, _root_.map_add,
    ← ContinuousLinearMap.comp_apply Pr (Γ.rTensorCompletion F),
    projection_comp_rTensorCompletion (fun i k h ↦ by rw [hΓb i k h, neg_sq]),
    ContinuousLinearMap.comp_apply]
  exact b.mem_graph_gradedTensorSum c lam mu Γ
    (hPr _ (mem_graph _ ⟨u, mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain hu⟩))
    (hPr _ (mem_graph _ ⟨u, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain hu⟩))

include hΓ hΓ2 hΓb

/-- **The truncation estimate for the graded tensor sum.** For a grading `Γ` that only connects
`b i` to basis vectors `b k` with `λ k = -λ i`, let `Π_{R²}` be the projection onto the vectors
`b i ⊗ c j` with `λ i ² + μ j ² ≤ R²`. For every bounded operator `T'` on `E ⊗̂ F`, every
`R ≥ 0` and every `u` in the domain of `D = S ⊗ 1 + Γ ⊗ T`,
`R ‖T' u - T' (Π_{R²} u)‖ ≤ ‖T'‖ ‖D u‖`. -/
theorem mul_norm_apply_sub_apply_projection_le_mul_norm_gradedTensorSum_apply {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (T' : Completion (E ⊗[𝕜] F) →L[𝕜] X) {R : ℝ}
    (hR : 0 ≤ R) (u : (b.gradedTensorSum c lam mu Γ).domain) :
    R * ‖T' u - T' ((b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ R ^ 2} u)‖ ≤
      ‖T'‖ * ‖b.gradedTensorSum c lam mu Γ u‖ := by
  have hsub : T' u - T' ((b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ R ^ 2} u) =
      T' ((b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ R ^ 2}ᶜ u) := by
    simp [projection_compl]
  -- The coordinates of `u - Π_{R²} u` live where `R² < λ i ² + μ j ²`.
  have h := (b.tensorProduct c).mul_norm_apply_projection_sq_le
    {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ R ^ 2}ᶜ T' (sq_nonneg R) (fun p hp ↦ (not_le.1 hp).le)
    (fun _ _ ↦ by positivity) (hasSum_norm_gradedTensorSum_apply_sq hΓ hΓ2 hΓb u)
  rw [hsub, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow]
  exact h

/-- **The truncation estimate on the graph space of the graded tensor sum.** For a grading `Γ` that
only connects `b i` to basis vectors `b k` with `λ k = -λ i`, let `Π_{R²}` be the projection onto
the vectors `b i ⊗ c j` with `λ i ² + μ j ² ≤ R²`, and `J` the inclusion of the graph space of
`D = S ⊗ 1 + Γ ⊗ T` into `E ⊗̂ F`. For every bounded operator `T'` on `E ⊗̂ F` and `R > 0`,
`‖T' J - T' Π_{R²} J‖ ≤ ‖T'‖ / R`. -/
theorem norm_comp_graphFst_sub_comp_projection_comp_graphFst_le {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (T' : Completion (E ⊗[𝕜] F) →L[𝕜] X) {R : ℝ}
    (hR : 0 < R) :
    ‖T' ∘L (b.gradedTensorSum c lam mu Γ).graphFst -
        T' ∘L (b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ R ^ 2} ∘L
          (b.gradedTensorSum c lam mu Γ).graphFst‖ ≤ ‖T'‖ / R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hR, mul_comm _ R]
  have h := mul_norm_apply_sub_apply_projection_le_mul_norm_gradedTensorSum_apply hΓ hΓ2 hΓb T'
    hR.le ⟨_, (graphFst_apply _ z).symm ▸ fst_mem_domain_of_mem_graphSpace _ z.property⟩
  rw [← graphSnd_apply_eq_apply_graphFst] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_graphSnd_apply_le _ z) (norm_nonneg T'))

/-- **Norm convergence of the spectral truncations on the graph space.** For a grading `Γ` that only
connects `b i` to basis vectors `b k` with `λ k = -λ i`, and every bounded operator `T'` on
`E ⊗̂ F`, the operators `T' Π_{R²} J` converge to `T' J` in operator norm on the graph space of
`D = S ⊗ 1 + Γ ⊗ T` as `R → ∞`, where `J` is the inclusion of the graph space. -/
theorem tendsto_norm_comp_graphFst_sub_comp_projection_comp_graphFst {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (T' : Completion (E ⊗[𝕜] F) →L[𝕜] X) :
    Filter.Tendsto (fun R : ℝ ↦ ‖T' ∘L (b.gradedTensorSum c lam mu Γ).graphFst -
        T' ∘L (b.tensorProduct c).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ R ^ 2} ∘L
          (b.gradedTensorSum c lam mu Γ).graphFst‖) Filter.atTop (nhds 0) :=
  squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ ContinuousLinearMap.opNorm_nonneg _)
    ((Filter.eventually_gt_atTop 0).mono fun _ hR ↦
      norm_comp_graphFst_sub_comp_projection_comp_graphFst_le hΓ hΓ2 hΓb T' hR)
    (tendsto_const_nhds.div_atTop Filter.tendsto_id)

end HilbertBasis
