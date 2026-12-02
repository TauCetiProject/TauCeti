/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow

/-!
# The graded tensor sum `S ⊗ 1 + Γ ⊗ T` of two self-adjoint operators

Let `S` and `T` be self-adjoint operators on Hilbert spaces `E` and `F` with Hilbert bases `b` and
`c` of eigenvectors and real eigenvalues `λ i` and `μ j`, so that `S = b.diagonalPMap λ` and
`T = c.diagonalPMap μ` (`IsSelfAdjoint.eq_diagonalPMap`), and let `Γ` be a grading of `E`: a
self-adjoint operator with `Γ² = 1` which anticommutes with `S`. This is the situation of the
operators `D_P = [[0, P†], [P, 0]]` (`LinearPMap.hermitianDilation`) of an elliptic operator `P`,
graded by `Γ = 1 ⊕ -1`. Atiyah and Singer multiply two such operators by the graded tensor product

`D = S ⊗ 1 + Γ ⊗ T`

on the completed Hilbert tensor product `E ⊗̂ F`, whose square is the tensor sum
`S² ⊗ 1 + 1 ⊗ T²`, since `Γ` anticommutes with `S` and commutes with `T`.

This file constructs `D` (`HilbertBasis.gradedTensorSum`) on the domain of the vectors `u` with
`∑ (λ i ² + μ j ²) |⟪b i ⊗ c j, u⟫|² < ∞` (`HilbertBasis.mem_gradedTensorSum_domain_iff`), as
`A + (Γ ⊗ 1) B` for the diagonal operators `A` and `B` with coefficients `λ i` and `μ j` in the
product basis `b i ⊗ c j` (`HilbertBasis.tensorProduct`). It acts on pure tensors by
`x ⊗ y ↦ S x ⊗ y + Γ x ⊗ T y` (`HilbertBasis.coe_tmul_mem_graph_gradedTensorSum`). The
anticommutation enters only through the hypothesis that `Γ` connects `b i` only to basis vectors
`b k` with `λ k = -λ i`, which holds when `Γ` maps each eigenvector `b i` of `S` to an eigenvector
for `-λ i` (`LinearPMap.IsFormalAdjoint.inner_eq_zero_of_apply_eq_smul`). Then `Γ ⊗ 1` commutes
with `1 ⊗ T` and anticommutes with `S ⊗ 1`, by `HilbertBasis.map_mem_graph_diagonalPMap`.

* **The norm identity.** The cross terms cancel:
  `‖D u‖² = ‖(S ⊗ 1) u‖² + ‖(1 ⊗ T) u‖² = ∑ (λ i ² + μ j ²) |⟪b i ⊗ c j, u⟫|²`
  (`HilbertBasis.hasSum_norm_gradedTensorSum_apply_sq`).
* **Self-adjointness.** `D` is symmetric and its adjoint has the same domain, so `D` is
  self-adjoint (`HilbertBasis.isSelfAdjoint_gradedTensorSum`). For a vector `v` of the domain of
  `D†`, the truncations of `v` to the spectral regions `λ i ² + μ j ² ≤ R`, which `Γ ⊗ 1`
  preserves, lie in the domain of `D`, and the norm identity bounds their energies by `‖D† v‖²`.
* **The square.** `D² = S² ⊗ 1 + 1 ⊗ T²`, the diagonal operator with coefficients `λ i ² + μ j ²`
  in the product basis, with the same domain
  (`HilbertBasis.mem_domainPow_two_gradedTensorSum`,
  `HilbertBasis.gradedTensorSum_apply_gradedTensorSum`).
* **The kernel.** `D u = 0` exactly when `(S ⊗ 1) u = 0` and `(1 ⊗ T) u = 0`, so the kernel of `D`
  is the closed span of the `b i ⊗ c j` with `λ i = 0` and `μ j = 0`
  (`HilbertBasis.ker_gradedTensorSum`), and `dim ker D = dim ker S · dim ker T`
  (`HilbertBasis.finrank_ker_gradedTensorSum`).

## Main definitions

* `HilbertBasis.gradedTensorSum b c λ μ Γ`: the operator `D = S ⊗ 1 + Γ ⊗ T`.

## Main results

* `HilbertBasis.mem_gradedTensorSum_domain_iff`: the domain of `D`.
* `HilbertBasis.coe_tmul_mem_graph_gradedTensorSum`: `D (x ⊗ y) = S x ⊗ y + Γ x ⊗ T y`.
* `HilbertBasis.hasSum_norm_gradedTensorSum_apply_sq`: the norm identity.
* `HilbertBasis.isFormalAdjoint_gradedTensorSum`, `HilbertBasis.isSelfAdjoint_gradedTensorSum`:
  `D` is symmetric and self-adjoint.
* `HilbertBasis.mem_domainPow_two_gradedTensorSum`,
  `HilbertBasis.gradedTensorSum_apply_gradedTensorSum`: `D² = S² ⊗ 1 + 1 ⊗ T²`.
* `HilbertBasis.ker_gradedTensorSum`, `HilbertBasis.finrank_ker_gradedTensorSum`: the kernel of
  `D` and its dimension.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530, for the graded product `D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §VIII.10 (tensor products of unbounded operators).
-/

public section

noncomputable section

open UniformSpace TensorProduct LinearPMap
open scoped InnerProductSpace

namespace HilbertBasis

/-! ### The graded tensor sum -/

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (lam : ι → ℝ) (mu : κ → ℝ) (Γ : E →L[𝕜] E)

/-- **The graded tensor sum** `D = S ⊗ 1 + Γ ⊗ T` of the diagonal operators `S` and `T` with real
coefficients `λ` and `μ` in the Hilbert bases `b` and `c`, for an operator `Γ` on `E`, on the
completed tensor product `E ⊗̂ F`. It is `A + (Γ ⊗ 1) B`, for the diagonal operators `A` and `B`
with coefficients `λ i` and `μ j` in the product basis `b i ⊗ c j`, on the intersection of their
domains (`HilbertBasis.mem_gradedTensorSum_domain_iff`). When `Γ` is a grading anticommuting with
`S` it is self-adjoint (`HilbertBasis.isSelfAdjoint_gradedTensorSum`). -/
def gradedTensorSum : Completion (E ⊗[𝕜] F) →ₗ.[𝕜] Completion (E ⊗[𝕜] F) :=
  (b.tensorProduct c).diagonalPMap (fun p ↦ (lam p.1 : 𝕜)) +
    (Γ.rTensorCompletion F : Completion (E ⊗[𝕜] F) →ₗ[𝕜] Completion (E ⊗[𝕜] F)).compPMap
      ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜))

/-- The domain of `D = S ⊗ 1 + Γ ⊗ T` is the intersection of the domains of the diagonal operators
`S ⊗ 1` and `1 ⊗ T`. -/
theorem gradedTensorSum_domain :
    (b.gradedTensorSum c lam mu Γ).domain =
      ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).domain ⊓
        ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).domain :=
  (rfl)

variable {b c lam mu Γ} in
/-- A vector of the domain of `D = S ⊗ 1 + Γ ⊗ T` lies in the domain of `S ⊗ 1`. -/
theorem mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain {u : Completion (E ⊗[𝕜] F)}
    (hu : u ∈ (b.gradedTensorSum c lam mu Γ).domain) :
    u ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).domain :=
  (Submodule.mem_inf.1 (b.gradedTensorSum_domain c lam mu Γ ▸ hu)).1

variable {b c lam mu Γ} in
/-- A vector of the domain of `D = S ⊗ 1 + Γ ⊗ T` lies in the domain of `1 ⊗ T`. -/
theorem mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain {u : Completion (E ⊗[𝕜] F)}
    (hu : u ∈ (b.gradedTensorSum c lam mu Γ).domain) :
    u ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).domain :=
  (Submodule.mem_inf.1 (b.gradedTensorSum_domain c lam mu Γ ▸ hu)).2

/-- `D = S ⊗ 1 + Γ ⊗ T` evaluates as `D u = (S ⊗ 1) u + (Γ ⊗ 1) ((1 ⊗ T) u)`. -/
theorem gradedTensorSum_apply (u : (b.gradedTensorSum c lam mu Γ).domain) :
    b.gradedTensorSum c lam mu Γ u =
      (b.tensorProduct c).diagonalPMap (fun p ↦ (lam p.1 : 𝕜))
          ⟨u, mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain u.property⟩ +
        Γ.rTensorCompletion F ((b.tensorProduct c).diagonalPMap (fun p ↦ (mu p.2 : 𝕜))
          ⟨u, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain u.property⟩) :=
  (rfl)

/-- **The domain of the graded tensor sum.** A vector `u` lies in the domain of
`D = S ⊗ 1 + Γ ⊗ T` if and only if `∑ (λ i ² + μ j ²) |⟪b i ⊗ c j, u⟫|²` is finite. -/
theorem mem_gradedTensorSum_domain_iff {u : Completion (E ⊗[𝕜] F)} :
    u ∈ (b.gradedTensorSum c lam mu Γ).domain ↔
      Summable fun p : ι × κ ↦ (lam p.1 ^ 2 + mu p.2 ^ 2) * ‖⟪b.tensorProduct c p, u⟫_𝕜‖ ^ 2 := by
  simp only [gradedTensorSum_domain, Submodule.mem_inf, mem_diagonalPMap_domain_iff, norm_mul,
    RCLike.norm_ofReal, mul_pow, sq_abs, add_mul]
  refine ⟨fun h ↦ h.1.add h.2, fun h ↦ ⟨?_, ?_⟩⟩ <;>
    refine h.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦ ?_
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

/-- A vector `u` in the domains of `S ⊗ 1` and `1 ⊗ T`, with images `a` and `β`, lies in the domain
of `D = S ⊗ 1 + Γ ⊗ T`, with `D u = a + (Γ ⊗ 1) β`. -/
theorem mem_graph_gradedTensorSum {u a β : Completion (E ⊗[𝕜] F)}
    (ha : (u, a) ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).graph)
    (hβ : (u, β) ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).graph) :
    (u, a + Γ.rTensorCompletion F β) ∈ (b.gradedTensorSum c lam mu Γ).graph := by
  have hu : u ∈ (b.gradedTensorSum c lam mu Γ).domain := by
    rw [gradedTensorSum_domain]
    exact ⟨mem_domain_of_mem_graph ha, mem_domain_of_mem_graph hβ⟩
  rw [← image_iff hu, gradedTensorSum_apply, (image_iff _).2 ha, (image_iff _).2 hβ]

/-- **The graded tensor sum on pure tensors.** For `x` in the domain of `S = b.diagonalPMap λ` and
`y` in the domain of `T = c.diagonalPMap μ`, the pure tensor `x ⊗ y` lies in the domain of
`D = S ⊗ 1 + Γ ⊗ T`, and `D (x ⊗ y) = S x ⊗ y + Γ x ⊗ T y`. -/
theorem coe_tmul_mem_graph_gradedTensorSum (x : (b.diagonalPMap fun i ↦ (lam i : 𝕜)).domain)
    (y : (c.diagonalPMap fun j ↦ (mu j : 𝕜)).domain) :
    ((((x : E) ⊗ₜ[𝕜] (y : F) : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)),
      ((b.diagonalPMap (fun i ↦ (lam i : 𝕜)) x ⊗ₜ[𝕜] (y : F) +
        Γ x ⊗ₜ[𝕜] c.diagonalPMap (fun j ↦ (mu j : 𝕜)) y : E ⊗[𝕜] F) :
          Completion (E ⊗[𝕜] F))) ∈ (b.gradedTensorSum c lam mu Γ).graph := by
  rw [Completion.coe_add, ← ContinuousLinearMap.rTensorCompletion_tmul]
  refine b.mem_graph_gradedTensorSum c lam mu Γ ?_ ?_ <;>
    rw [mem_graph_diagonalPMap_iff] <;>
    rintro ⟨i, j⟩ <;>
    simp only [inner_tensorProduct_coe_tmul, inner_diagonalPMap_apply] <;>
    ring

/-- Every vector of the product basis lies in the domain of `D = S ⊗ 1 + Γ ⊗ T`, with
`D (b i ⊗ c j) = λ i (b i ⊗ c j) + μ j (Γ ⊗ 1) (b i ⊗ c j)`. -/
theorem tensorProduct_mem_graph_gradedTensorSum (p : ι × κ) :
    (b.tensorProduct c p, (lam p.1 : 𝕜) • b.tensorProduct c p +
      Γ.rTensorCompletion F ((mu p.2 : 𝕜) • b.tensorProduct c p)) ∈
        (b.gradedTensorSum c lam mu Γ).graph := by
  refine b.mem_graph_gradedTensorSum c lam mu Γ ?_ ?_ <;>
    rw [← image_iff ((b.tensorProduct c).self_mem_diagonalPMap_domain _ p),
      diagonalPMap_apply_self]

/-- The graded tensor sum is densely defined. -/
theorem dense_gradedTensorSum_domain :
    Dense ((b.gradedTensorSum c lam mu Γ).domain : Set (Completion (E ⊗[𝕜] F))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← (b.tensorProduct c).dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨p, rfl⟩
  exact mem_domain_of_mem_graph (b.tensorProduct_mem_graph_gradedTensorSum c lam mu Γ p)

/-! ### Gradings anticommuting with `S` -/

section Grading

variable {b c lam mu Γ}

/-- The matrix coefficients of `Γ ⊗ 1` in the product basis. -/
private theorem inner_tensorProduct_rTensorCompletion_tensorProduct (p q : ι × κ) :
    ⟪b.tensorProduct c p, Γ.rTensorCompletion F (b.tensorProduct c q)⟫_𝕜 =
      ⟪b p.1, Γ (b q.1)⟫_𝕜 * ⟪c p.2, c q.2⟫_𝕜 := by
  rw [tensorProduct_apply' b c q, ContinuousLinearMap.rTensorCompletion_tmul, tensorProduct_apply',
    Completion.inner_coe, inner_tmul]

/-- If `Γ` only connects `b i` to `b k` with `λ k = -λ i`, then `Γ ⊗ 1` only connects `b i ⊗ c j`
to `b k ⊗ c j` with `λ k = -λ i`. -/
private theorem eq_of_inner_tensorProduct_rTensorCompletion_ne_zero
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) {p q : ι × κ}
    (h : ⟪b.tensorProduct c p, Γ.rTensorCompletion F (b.tensorProduct c q)⟫_𝕜 ≠ 0) :
    lam p.1 = -lam q.1 ∧ p.2 = q.2 := by
  rw [inner_tensorProduct_rTensorCompletion_tensorProduct] at h
  refine ⟨hΓb _ _ (left_ne_zero_of_mul h), by_contra fun hpq ↦ right_ne_zero_of_mul h ?_⟩
  exact c.orthonormal.inner_eq_zero hpq

/-- `Γ ⊗ 1` commutes with `1 ⊗ T`. -/
private theorem rTensorCompletion_mem_graph_snd
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) {u β : Completion (E ⊗[𝕜] F)}
    (h : (u, β) ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).graph) :
    (Γ.rTensorCompletion F u, Γ.rTensorCompletion F β) ∈
      ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).graph :=
  (b.tensorProduct c).map_mem_graph_diagonalPMap _ (fun _ _ hpq ↦ by
    rw [(eq_of_inner_tensorProduct_rTensorCompletion_ne_zero hΓb hpq).2]) h

/-- `Γ ⊗ 1` anticommutes with `S ⊗ 1`. -/
private theorem rTensorCompletion_mem_graph_fst
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) {u a : Completion (E ⊗[𝕜] F)}
    (h : (u, a) ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).graph) :
    (Γ.rTensorCompletion F u, -Γ.rTensorCompletion F a) ∈
      ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).graph := by
  have h' : (u, -a) ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ -(lam p.1 : 𝕜)).graph := by
    rw [mem_graph_diagonalPMap_iff] at h ⊢
    intro p
    rw [inner_neg_right, h, neg_mul]
  simpa using (b.tensorProduct c).map_mem_graph_diagonalPMap _ (fun _ _ hpq ↦ by
    rw [(eq_of_inner_tensorProduct_rTensorCompletion_ne_zero hΓb hpq).1, RCLike.ofReal_neg]) h'

/-- Pairing the images of two vectors under two diagonal operators with real coefficients in
opposite orders gives the same result: `⟪A u, B v⟫ = ⟪B u, A v⟫`. -/
private theorem inner_eq_inner_of_mem_graph {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (d : HilbertBasis ι 𝕜 H) (e e' : ι → ℝ) {u v a β a' β' : H}
    (ha : (u, a) ∈ (d.diagonalPMap fun p ↦ (e p : 𝕜)).graph)
    (hβ : (u, β) ∈ (d.diagonalPMap fun p ↦ (e' p : 𝕜)).graph)
    (ha' : (v, a') ∈ (d.diagonalPMap fun p ↦ (e p : 𝕜)).graph)
    (hβ' : (v, β') ∈ (d.diagonalPMap fun p ↦ (e' p : 𝕜)).graph) :
    ⟪a, β'⟫_𝕜 = ⟪β, a'⟫_𝕜 := by
  rw [mem_graph_diagonalPMap_iff] at ha hβ ha' hβ'
  rw [← d.tsum_inner_mul_inner a β', ← d.tsum_inner_mul_inner β a']
  refine tsum_congr fun p ↦ ?_
  rw [← inner_conj_symm, ha, ← inner_conj_symm β, hβ, hβ', ha', map_mul, map_mul,
    RCLike.conj_ofReal, RCLike.conj_ofReal]
  ring

/-- The coefficients `λ i ² + μ j ²` vanish exactly on the product of the zero sets of `λ` and
`μ`. -/
private theorem setOf_ofReal_sq_add_sq_eq_zero :
    {p : ι × κ | ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜) = 0} =
      {i | lam i = 0} ×ˢ {j | mu j = 0} := by
  ext p
  rw [Set.mem_ofPred_eq, Set.mem_prod, ← RCLike.ofReal_add, RCLike.ofReal_eq_zero,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]
  simp only [Set.mem_ofPred_eq]

variable [CompleteSpace E]

/-- For a grading `Γ`, the amplification `Γ ⊗ 1` is an isometry. -/
private theorem norm_rTensorCompletion_apply (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
    (u : Completion (E ⊗[𝕜] F)) : ‖Γ.rTensorCompletion F u‖ = ‖u‖ := by
  refine ((Γ.rTensorCompletion F).norm_map_iff_adjoint_comp_self.2 ?_) u
  rw [ContinuousLinearMap.adjoint_rTensorCompletion, hΓ.adjoint_eq,
    ← ContinuousLinearMap.rTensorCompletion_comp, ← ContinuousLinearMap.mul_def, hΓ2,
    ContinuousLinearMap.rTensorCompletion_one]

/-- For a self-adjoint `Γ`, the amplification `Γ ⊗ 1` is symmetric. -/
private theorem inner_rTensorCompletion_apply (hΓ : IsSelfAdjoint Γ)
    (u v : Completion (E ⊗[𝕜] F)) :
    ⟪Γ.rTensorCompletion F u, v⟫_𝕜 = ⟪u, Γ.rTensorCompletion F v⟫_𝕜 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_rTensorCompletion,
    hΓ.adjoint_eq]

/-- The cross term of `‖D u‖²` vanishes: `re ⟪(S ⊗ 1) u, (Γ ⊗ 1) (1 ⊗ T) u⟫ = 0`. -/
private theorem re_inner_rTensorCompletion_eq_zero (hΓ : IsSelfAdjoint Γ)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) {u a β : Completion (E ⊗[𝕜] F)}
    (ha : (u, a) ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).graph)
    (hβ : (u, β) ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).graph) :
    RCLike.re ⟪a, Γ.rTensorCompletion F β⟫_𝕜 = 0 := by
  -- With `v = (Γ ⊗ 1) u`, `(S ⊗ 1) v = -(Γ ⊗ 1) a` and `(1 ⊗ T) v = (Γ ⊗ 1) β`.
  have key := inner_eq_inner_of_mem_graph (b.tensorProduct c) (fun p ↦ lam p.1)
    (fun p ↦ mu p.2) ha hβ (rTensorCompletion_mem_graph_fst hΓb ha)
    (rTensorCompletion_mem_graph_snd hΓb hβ)
  have h : ⟪β, Γ.rTensorCompletion F a⟫_𝕜 = starRingEnd 𝕜 ⟪a, Γ.rTensorCompletion F β⟫_𝕜 := by
    rw [← inner_rTensorCompletion_apply hΓ, inner_conj_symm]
  rw [inner_neg_right, h] at key
  have := congrArg RCLike.re key
  rw [_root_.map_neg, RCLike.conj_re] at this
  linarith

variable (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
  (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
include hΓ hΓ2 hΓb

/-- **The norm identity.** For a grading `Γ` that only connects `b i` to basis vectors `b k` with
`λ k = -λ i`, the cross terms of `D = S ⊗ 1 + Γ ⊗ T` cancel:
`‖D u‖² = ‖(S ⊗ 1) u‖² + ‖(1 ⊗ T) u‖²`. -/
theorem norm_gradedTensorSum_apply_sq (u : (b.gradedTensorSum c lam mu Γ).domain) :
    ‖b.gradedTensorSum c lam mu Γ u‖ ^ 2 =
      ‖(b.tensorProduct c).diagonalPMap (fun p ↦ (lam p.1 : 𝕜))
          ⟨u, mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain u.property⟩‖ ^ 2 +
        ‖(b.tensorProduct c).diagonalPMap (fun p ↦ (mu p.2 : 𝕜))
          ⟨u, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain u.property⟩‖ ^ 2 := by
  rw [gradedTensorSum_apply, @norm_add_sq 𝕜, norm_rTensorCompletion_apply hΓ hΓ2,
    re_inner_rTensorCompletion_eq_zero (mu := mu) hΓ hΓb
      (mem_graph ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)) _)
      (mem_graph ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜))
        ⟨u, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain u.property⟩)]
  ring

/-- **The norm identity in coordinates.**
`‖D u‖² = ∑ (λ i ² + μ j ²) |⟪b i ⊗ c j, u⟫|²` for `D = S ⊗ 1 + Γ ⊗ T`. -/
theorem hasSum_norm_gradedTensorSum_apply_sq (u : (b.gradedTensorSum c lam mu Γ).domain) :
    HasSum (fun p : ι × κ ↦ (lam p.1 ^ 2 + mu p.2 ^ 2) * ‖⟪b.tensorProduct c p, (u : _)⟫_𝕜‖ ^ 2)
      (‖b.gradedTensorSum c lam mu Γ u‖ ^ 2) := by
  rw [norm_gradedTensorSum_apply_sq hΓ hΓ2 hΓb]
  refine ((b.tensorProduct c).hasSum_norm_diagonalPMap_apply_sq _ _).add
    ((b.tensorProduct c).hasSum_norm_diagonalPMap_apply_sq _ _) |>.congr_fun fun p ↦ ?_
  simp only [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
  ring

omit hΓ2 in
/-- **The graded tensor sum is symmetric.** For a self-adjoint `Γ` that only connects `b i` to basis
vectors `b k` with `λ k = -λ i`, `⟪D u, v⟫ = ⟪u, D v⟫` on the domain of `D = S ⊗ 1 + Γ ⊗ T`. -/
theorem isFormalAdjoint_gradedTensorSum :
    (b.gradedTensorSum c lam mu Γ).IsFormalAdjoint (b.gradedTensorSum c lam mu Γ) := by
  have hA := ((b.tensorProduct c).isSelfAdjoint_diagonalPMap
    (c := fun p ↦ (lam p.1 : 𝕜)) (funext fun _ ↦ RCLike.conj_ofReal _)).isFormalAdjoint
  have hB := ((b.tensorProduct c).isSelfAdjoint_diagonalPMap
    (c := fun p ↦ (mu p.2 : 𝕜)) (funext fun _ ↦ RCLike.conj_ofReal _)).isFormalAdjoint
  intro u v
  rw [gradedTensorSum_apply, gradedTensorSum_apply, inner_add_left, inner_add_right,
    inner_rTensorCompletion_apply hΓ]
  congr 1
  · exact hA _ ⟨v, mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain v.property⟩
  -- `(Γ ⊗ 1) (1 ⊗ T) v = (1 ⊗ T) (Γ ⊗ 1) v`, and `1 ⊗ T` is symmetric.
  have hv := rTensorCompletion_mem_graph_snd hΓb
    (mem_graph ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜))
      ⟨v, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain v.property⟩)
  rw [(image_iff (mem_domain_of_mem_graph hv)).2 hv]
  exact hB _ ⟨_, mem_domain_of_mem_graph hv⟩

omit hΓ2 hΓb in
/-- The coordinates of `D† v`: pairing the adjoint of `D = S ⊗ 1 + Γ ⊗ T` with the eigenvectors
`b i ⊗ c j` of `D` gives `λ i ⟪b i ⊗ c j, v⟫ + μ j ⟪b i ⊗ c j, (Γ ⊗ 1) v⟫`. -/
private theorem inner_adjoint_gradedTensorSum_apply (v : (b.gradedTensorSum c lam mu Γ)†.domain)
    (q : ι × κ) :
    ⟪b.tensorProduct c q, (b.gradedTensorSum c lam mu Γ)† v⟫_𝕜 =
      lam q.1 * ⟪b.tensorProduct c q, (v : Completion (E ⊗[𝕜] F))⟫_𝕜 +
        mu q.2 * ⟪b.tensorProduct c q, Γ.rTensorCompletion F v⟫_𝕜 := by
  have hq := b.tensorProduct_mem_graph_gradedTensorSum c lam mu Γ q
  have hdq := mem_domain_of_mem_graph hq
  have key : ⟪(b.gradedTensorSum c lam mu Γ)† v, b.tensorProduct c q⟫_𝕜 =
      ⟪(v : Completion (E ⊗[𝕜] F)), b.gradedTensorSum c lam mu Γ ⟨_, hdq⟩⟫_𝕜 :=
    adjoint_isFormalAdjoint (b.dense_gradedTensorSum_domain c lam mu Γ) v ⟨_, hdq⟩
  rw [← (image_iff hdq).2 hq, _root_.map_smul, inner_add_right, inner_smul_right,
    inner_smul_right, ← inner_rTensorCompletion_apply hΓ] at key
  rw [← inner_conj_symm, key, _root_.map_add, map_mul, map_mul, RCLike.conj_ofReal,
    RCLike.conj_ofReal, inner_conj_symm, inner_conj_symm]

omit hΓ2 in
/-- **Spectral truncations.** For `v` in the domain of `D†` and `R : ℝ`, the truncation `w` of `v`
to the coordinates with `λ i ² + μ j ² ≤ R` lies in the domain of `D`, and `‖D w‖ ≤ ‖D† v‖`. -/
private theorem exists_truncation (v : (b.gradedTensorSum c lam mu Γ)†.domain) (R : ℝ) :
    ∃ w : (b.gradedTensorSum c lam mu Γ).domain,
      (∀ p, ⟪b.tensorProduct c p, (w : Completion (E ⊗[𝕜] F))⟫_𝕜 =
        (if lam p.1 ^ 2 + mu p.2 ^ 2 ≤ R then 1 else 0) *
          ⟪b.tensorProduct c p, (v : Completion (E ⊗[𝕜] F))⟫_𝕜) ∧
      ‖b.gradedTensorSum c lam mu Γ w‖ ^ 2 ≤ ‖(b.gradedTensorSum c lam mu Γ)† v‖ ^ 2 := by
  set d := b.tensorProduct c
  set χ : ι × κ → 𝕜 := fun p ↦ if lam p.1 ^ 2 + mu p.2 ^ 2 ≤ R then 1 else 0 with hχ_def
  have hχ (p) : ‖χ p‖ ≤ 1 := by simp only [hχ_def]; split_ifs <;> simp
  have hv : (v : Completion (E ⊗[𝕜] F)) ∈ (d.diagonalPMap χ).domain := by
    rw [d.diagonalPMap_domain_eq_top χ hχ]
    exact Submodule.mem_top
  have hw (p) := d.inner_diagonalPMap_apply χ ⟨v, hv⟩ p
  have hwD : (d.diagonalPMap χ ⟨v, hv⟩ : Completion (E ⊗[𝕜] F)) ∈
      (b.gradedTensorSum c lam mu Γ).domain := by
    rw [mem_gradedTensorSum_domain_iff]
    refine ((d.summable_norm_inner_sq (v : Completion (E ⊗[𝕜] F))).mul_left |R|).of_nonneg_of_le
      (fun _ ↦ by positivity) fun p ↦ ?_
    rw [hw, norm_mul, mul_pow]
    by_cases h : lam p.1 ^ 2 + mu p.2 ^ 2 ≤ R
    · simp only [hχ_def, h, ite_true, norm_one, one_pow, one_mul]
      gcongr
      exact h.trans (le_abs_self R)
    · simp only [hχ_def, h, ite_false, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero]
      positivity
  refine ⟨⟨_, hwD⟩, hw, hasSum_le (fun q ↦ ?_) (d.hasSum_norm_inner_sq _)
    (d.hasSum_norm_inner_sq _)⟩
  -- The coordinates of `D w` are those of `D† v` multiplied by `χ`, since `Γ ⊗ 1` preserves the
  -- regions `λ i ² + μ j ² ≤ R`.
  have hG := d.map_mem_graph_diagonalPMap (Γ.rTensorCompletion F) (c := χ) (d := χ)
    (fun p q hpq ↦ by
      obtain ⟨h1, h2⟩ := eq_of_inner_tensorProduct_rTensorCompletion_ne_zero hΓb hpq
      simp only [hχ_def, h1, h2, neg_sq]) (mem_graph (d.diagonalPMap χ) ⟨v, hv⟩)
  have hGB := rTensorCompletion_mem_graph_snd hΓb
    (mem_graph ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜))
      ⟨_, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain hwD⟩)
  rw [mem_graph_diagonalPMap_iff] at hG hGB
  rw [gradedTensorSum_apply, inner_add_right, inner_diagonalPMap_apply, hGB, hw, hG,
    inner_adjoint_gradedTensorSum_apply hΓ, ← mul_assoc, ← mul_assoc, mul_comm _ (χ q),
    mul_comm _ (χ q), mul_assoc, mul_assoc, ← mul_add, norm_mul, mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (hχ q))

/-- The domain of `D†` is contained in the domain of `D = S ⊗ 1 + Γ ⊗ T`: the energies
`∑ (λ i ² + μ j ²) |⟪b i ⊗ c j, v⟫|²` over finite sets of coordinates are bounded by `‖D† v‖²`. -/
private theorem mem_gradedTensorSum_domain_of_mem_adjoint_domain {v : Completion (E ⊗[𝕜] F)}
    (hv : v ∈ (b.gradedTensorSum c lam mu Γ)†.domain) :
    v ∈ (b.gradedTensorSum c lam mu Γ).domain := by
  rw [mem_gradedTensorSum_domain_iff]
  refine summable_of_sum_le (c := ‖(b.gradedTensorSum c lam mu Γ)† ⟨v, hv⟩‖ ^ 2)
    (fun _ ↦ by positivity) fun s ↦ ?_
  obtain ⟨w, hw, hDw⟩ := exists_truncation hΓ hΓb ⟨v, hv⟩
    (∑ p ∈ s, (lam p.1 ^ 2 + mu p.2 ^ 2))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp ↦ ?_))
    ((sum_le_hasSum s (fun _ _ ↦ by positivity)
      (hasSum_norm_gradedTensorSum_apply_sq hΓ hΓ2 hΓb w)).trans hDw)
  have hle : lam p.1 ^ 2 + mu p.2 ^ 2 ≤ ∑ p ∈ s, (lam p.1 ^ 2 + mu p.2 ^ 2) :=
    Finset.single_le_sum (f := fun p ↦ lam p.1 ^ 2 + mu p.2 ^ 2) (fun _ _ ↦ by positivity) hp
  simp only [hw, hle, ite_true, one_mul]

/-- **The graded tensor sum is self-adjoint.** Let `Γ` be a grading, a self-adjoint operator with
`Γ² = 1`, that only connects `b i` to basis vectors `b k` with `λ k = -λ i`, as when `Γ`
anticommutes with `S = b.diagonalPMap λ`. Then `D = S ⊗ 1 + Γ ⊗ T` is self-adjoint. -/
theorem isSelfAdjoint_gradedTensorSum : IsSelfAdjoint (b.gradedTensorSum c lam mu Γ) := by
  have hle := (isFormalAdjoint_gradedTensorSum hΓ hΓb).le_adjoint
    (b.dense_gradedTensorSum_domain c lam mu Γ)
  rw [isSelfAdjoint_def]
  exact (eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun _ hv ↦
    mem_gradedTensorSum_domain_of_mem_adjoint_domain hΓ hΓ2 hΓb hv)).symm

/-- **The kernel of the graded tensor sum.** `D u = 0` for `D = S ⊗ 1 + Γ ⊗ T` exactly when `u` only
has coordinates `⟪b i ⊗ c j, u⟫ ≠ 0` with `λ i = 0` and `μ j = 0`. -/
theorem mem_ker_gradedTensorSum_iff {u : Completion (E ⊗[𝕜] F)} :
    u ∈ (b.gradedTensorSum c lam mu Γ).ker ↔
      ∀ p, ⟪b.tensorProduct c p, u⟫_𝕜 ≠ 0 → lam p.1 = 0 ∧ mu p.2 = 0 := by
  have hzero (p : ι × κ) : lam p.1 ^ 2 + mu p.2 ^ 2 = 0 ↔ lam p.1 = 0 ∧ mu p.2 = 0 := by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]
  have hf (p : ι × κ) : 0 ≤ (lam p.1 ^ 2 + mu p.2 ^ 2) * ‖⟪b.tensorProduct c p, u⟫_𝕜‖ ^ 2 := by
    positivity
  rw [mem_ker_iff]
  constructor
  · rintro ⟨y, rfl, hy⟩ p hp
    have h := hasSum_norm_gradedTensorSum_apply_sq hΓ hΓ2 hΓb y
    rw [hy, norm_zero, zero_pow two_ne_zero, hasSum_zero_iff_of_nonneg hf] at h
    exact (hzero p).1 ((mul_eq_zero.1 (congrFun h p)).resolve_right (by simpa using hp))
  · intro h
    have hf0 : (fun p ↦ (lam p.1 ^ 2 + mu p.2 ^ 2) * ‖⟪b.tensorProduct c p, u⟫_𝕜‖ ^ 2) = 0 :=
      funext fun p ↦ by
        by_cases hp : ⟪b.tensorProduct c p, u⟫_𝕜 = 0
        · simp [hp]
        · simp [(hzero p).2 (h p hp)]
    have hu : u ∈ (b.gradedTensorSum c lam mu Γ).domain := by
      rw [mem_gradedTensorSum_domain_iff, hf0]
      exact summable_zero
    refine ⟨⟨u, hu⟩, rfl, ?_⟩
    have h' := hasSum_norm_gradedTensorSum_apply_sq hΓ hΓ2 hΓb ⟨u, hu⟩
    rw [hf0] at h'
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h'.unique hasSum_zero))

/-- The kernel of `D = S ⊗ 1 + Γ ⊗ T` is that of the tensor sum `S² ⊗ 1 + 1 ⊗ T²`. -/
private theorem ker_gradedTensorSum_eq_ker_diagonalPMap :
    (b.gradedTensorSum c lam mu Γ).ker =
      ((b.tensorProduct c).diagonalPMap fun p ↦
        ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)).ker := by
  ext u
  rw [mem_ker_gradedTensorSum_iff hΓ hΓ2 hΓb, mem_ker_diagonalPMap_iff]
  refine forall_congr' fun p ↦ ?_
  rw [not_imp_comm, ← RCLike.ofReal_add, RCLike.ofReal_ne_zero, ne_eq,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- **The kernel of the graded tensor sum** `D = S ⊗ 1 + Γ ⊗ T` is the closed span of the pure
tensors `b i ⊗ c j` with `λ i = 0` and `μ j = 0`, that is `ker S ⊗ ker T`. -/
theorem ker_gradedTensorSum :
    (b.gradedTensorSum c lam mu Γ).ker =
      (Submodule.span 𝕜
        (b.tensorProduct c '' {i | lam i = 0} ×ˢ {j | mu j = 0})).topologicalClosure := by
  rw [ker_gradedTensorSum_eq_ker_diagonalPMap hΓ hΓ2 hΓb, ker_diagonalPMap,
    setOf_ofReal_sq_add_sq_eq_zero]

/-- **The dimension of the kernel of the graded tensor sum.**
`dim ker (S ⊗ 1 + Γ ⊗ T) = dim ker S · dim ker T` for `S = b.diagonalPMap λ` and
`T = c.diagonalPMap μ`. When a kernel is infinite-dimensional both sides are `0`. -/
theorem finrank_ker_gradedTensorSum :
    Module.finrank 𝕜 (b.gradedTensorSum c lam mu Γ).ker =
      Module.finrank 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker *
        Module.finrank 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker := by
  rw [ker_gradedTensorSum_eq_ker_diagonalPMap hΓ hΓ2 hΓb,
    (b.tensorProduct c).finrank_ker_diagonalPMap, b.finrank_ker_diagonalPMap,
    c.finrank_ker_diagonalPMap, setOf_ofReal_sq_add_sq_eq_zero,
    Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]
  simp only [RCLike.ofReal_eq_zero]

/-! ### The square of the graded tensor sum -/

omit [CompleteSpace E] hΓ hΓ2 in
/-- The coordinates of `D u` for `D = S ⊗ 1 + Γ ⊗ T`:
`λ i ⟪b i ⊗ c j, u⟫ + μ j ⟪b i ⊗ c j, (Γ ⊗ 1) u⟫`. -/
private theorem inner_gradedTensorSum_apply (u : (b.gradedTensorSum c lam mu Γ).domain)
    (q : ι × κ) :
    ⟪b.tensorProduct c q, b.gradedTensorSum c lam mu Γ u⟫_𝕜 =
      lam q.1 * ⟪b.tensorProduct c q, (u : Completion (E ⊗[𝕜] F))⟫_𝕜 +
        mu q.2 * ⟪b.tensorProduct c q, Γ.rTensorCompletion F u⟫_𝕜 := by
  have hGβ := rTensorCompletion_mem_graph_snd hΓb
    (mem_graph ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜))
      ⟨u, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain u.property⟩)
  rw [mem_graph_diagonalPMap_iff] at hGβ
  rw [gradedTensorSum_apply, inner_add_right, inner_diagonalPMap_apply, hGβ]

omit [CompleteSpace E] hΓ in
/-- The coordinates of `(Γ ⊗ 1) D u` for `D = S ⊗ 1 + Γ ⊗ T`:
`-λ i ⟪b i ⊗ c j, (Γ ⊗ 1) u⟫ + μ j ⟪b i ⊗ c j, u⟫`, since `Γ² = 1`. -/
private theorem inner_rTensorCompletion_gradedTensorSum_apply
    (u : (b.gradedTensorSum c lam mu Γ).domain) (q : ι × κ) :
    ⟪b.tensorProduct c q, Γ.rTensorCompletion F (b.gradedTensorSum c lam mu Γ u)⟫_𝕜 =
      -(lam q.1 * ⟪b.tensorProduct c q, Γ.rTensorCompletion F u⟫_𝕜) +
        mu q.2 * ⟪b.tensorProduct c q, (u : Completion (E ⊗[𝕜] F))⟫_𝕜 := by
  have hGa := rTensorCompletion_mem_graph_fst hΓb
    (mem_graph ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜))
      ⟨u, mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain u.property⟩)
  rw [mem_graph_diagonalPMap_iff] at hGa
  have hGG (x : Completion (E ⊗[𝕜] F)) : Γ.rTensorCompletion F (Γ.rTensorCompletion F x) = x := by
    have h : Γ.rTensorCompletion F * Γ.rTensorCompletion F = 1 := by
      rw [← ContinuousLinearMap.rTensorCompletion_mul, hΓ2,
        ContinuousLinearMap.rTensorCompletion_one]
    exact ContinuousLinearMap.ext_iff.1 h x
  rw [gradedTensorSum_apply, _root_.map_add, hGG, inner_add_right,
    ← neg_neg (Γ.rTensorCompletion F _),
    inner_neg_right, hGa, inner_diagonalPMap_apply]

omit [CompleteSpace E] hΓ in
/-- The square of `D = S ⊗ 1 + Γ ⊗ T` in coordinates: if `u` and `D u` lie in the domain of `D`,
then `(u, D (D u))` lies in the graph of the tensor sum `S² ⊗ 1 + 1 ⊗ T²`. -/
private theorem mem_graph_diagonalPMap_gradedTensorSum_apply
    (u : (b.gradedTensorSum c lam mu Γ).domain)
    (hu : (b.gradedTensorSum c lam mu Γ u : Completion (E ⊗[𝕜] F)) ∈
      (b.gradedTensorSum c lam mu Γ).domain) :
    ((u : Completion (E ⊗[𝕜] F)), b.gradedTensorSum c lam mu Γ ⟨_, hu⟩) ∈
      ((b.tensorProduct c).diagonalPMap fun p ↦
        ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)).graph := by
  rw [mem_graph_diagonalPMap_iff]
  intro q
  rw [inner_gradedTensorSum_apply hΓb, Submodule.coe_mk, inner_gradedTensorSum_apply hΓb,
    inner_rTensorCompletion_gradedTensorSum_apply hΓ2 hΓb, RCLike.ofReal_pow, RCLike.ofReal_pow]
  ring

omit [CompleteSpace E] hΓ in
/-- **The domain of the square of the graded tensor sum.** `u` lies in the domain of `D²` for
`D = S ⊗ 1 + Γ ⊗ T` if and only if it lies in the domain of the tensor sum `S² ⊗ 1 + 1 ⊗ T²`, the
diagonal operator with coefficients `λ i ² + μ j ²` in the product basis. -/
theorem mem_domainPow_two_gradedTensorSum {u : Completion (E ⊗[𝕜] F)} :
    u ∈ (b.gradedTensorSum c lam mu Γ).domainPow 2 ↔
      u ∈ ((b.tensorProduct c).diagonalPMap fun p ↦
        ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)).domain := by
  simp only [mem_domainPow_succ, domainPow_zero, Submodule.mem_top, exists_prop, and_true]
  refine ⟨fun ⟨hu, hDu⟩ ↦ mem_domain_of_mem_graph
    (mem_graph_diagonalPMap_gradedTensorSum_apply hΓ2 hΓb ⟨u, hu⟩ hDu), fun h ↦ ?_⟩
  set d := b.tensorProduct c
  have hκ (p : ι × κ) (x : Completion (E ⊗[𝕜] F)) :
      ‖(((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)) * ⟪d p, x⟫_𝕜‖ ^ 2 =
        (lam p.1 ^ 2 + mu p.2 ^ 2) ^ 2 * ‖⟪d p, x⟫_𝕜‖ ^ 2 := by
    rw [← RCLike.ofReal_add, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
  -- `(Γ ⊗ 1) u` also lies in the domain of the tensor sum, which `Γ ⊗ 1` preserves.
  have hg := mem_domain_of_mem_graph <| d.map_mem_graph_diagonalPMap (Γ.rTensorCompletion F)
    (c := fun p ↦ ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜))
    (d := fun p ↦ ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)) (fun p q hpq ↦ by
      obtain ⟨h1, h2⟩ := eq_of_inner_tensorProduct_rTensorCompletion_ne_zero hΓb hpq
      rw [h1, h2, neg_sq]) (mem_graph _ ⟨u, h⟩)
  rw [mem_diagonalPMap_domain_iff] at h hg
  simp only [hκ] at h hg
  have hu : u ∈ (b.gradedTensorSum c lam mu Γ).domain := by
    rw [mem_gradedTensorSum_domain_iff]
    refine ((d.summable_norm_inner_sq u).add h).of_nonneg_of_le (fun _ ↦ by positivity)
      fun p ↦ ?_
    have : lam p.1 ^ 2 + mu p.2 ^ 2 ≤ 1 + (lam p.1 ^ 2 + mu p.2 ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (lam p.1 ^ 2 + mu p.2 ^ 2 - 1)]
    nlinarith [norm_nonneg ⟪d p, u⟫_𝕜]
  refine ⟨hu, ?_⟩
  rw [mem_gradedTensorSum_domain_iff]
  refine ((h.add hg).mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
  rw [inner_gradedTensorSum_apply hΓb ⟨u, hu⟩]
  -- `‖a x + b y‖² ≤ 2 (a² + b²) (‖x‖² + ‖y‖²)` for real `a` and `b`.
  have key (a b : ℝ) (x y : 𝕜) :
      ‖(a : 𝕜) * x + (b : 𝕜) * y‖ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hn : ‖(a : 𝕜) * x + (b : 𝕜) * y‖ ≤ |a| * ‖x‖ + |b| * ‖y‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    nlinarith [sq_nonneg (|a| * ‖y‖ - |b| * ‖x‖), sq_abs a, sq_abs b,
      sq_nonneg (|a| * ‖x‖ - |b| * ‖y‖)]
  calc (lam p.1 ^ 2 + mu p.2 ^ 2) * ‖_‖ ^ 2
      ≤ (lam p.1 ^ 2 + mu p.2 ^ 2) * (2 * (lam p.1 ^ 2 + mu p.2 ^ 2) *
          (‖⟪d p, u⟫_𝕜‖ ^ 2 + ‖⟪d p, Γ.rTensorCompletion F u⟫_𝕜‖ ^ 2)) := by
        gcongr
        exact key _ _ _ _
    _ = _ := by ring

omit [CompleteSpace E] hΓ in
/-- **The square of the graded tensor sum is the tensor sum of the squares.** For
`D = S ⊗ 1 + Γ ⊗ T`, `D² = S² ⊗ 1 + 1 ⊗ T²`: on the domain of `D²`, `D (D u)` is the diagonal
operator with coefficients `λ i ² + μ j ²` in the product basis applied to `u`. -/
theorem gradedTensorSum_apply_gradedTensorSum {u : Completion (E ⊗[𝕜] F)}
    (hu : u ∈ (b.gradedTensorSum c lam mu Γ).domainPow 2) :
    b.gradedTensorSum c lam mu Γ ⟨b.gradedTensorSum c lam mu Γ
          ⟨u, domainPow_succ_le_domain _ 1 hu⟩,
        domainPow_succ_le_domain _ 0 (apply_mem_domainPow hu)⟩ =
      (b.tensorProduct c).diagonalPMap
        (fun p ↦ ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜))
        ⟨u, (mem_domainPow_two_gradedTensorSum hΓ2 hΓb).1 hu⟩ :=
  (image_iff _).2 (mem_graph_diagonalPMap_gradedTensorSum_apply (c := c) (mu := mu) hΓ2 hΓb
    ⟨u, domainPow_succ_le_domain _ 1 hu⟩ (domainPow_succ_le_domain _ 0 (apply_mem_domainPow hu)))

end Grading

end HilbertBasis
