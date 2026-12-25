/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SquareResolvent
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedRange
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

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
  (`HilbertBasis.finrank_ker_gradedTensorSum`). This needs `Γ² = 1` and the anticommutation, but
  neither that `Γ` is self-adjoint nor that `E` is complete, since it follows from the formula for
  `D²`.
* **Closed range.** If `S` and `T` have closed range, so has `D`
  (`HilbertBasis.isClosed_range_gradedTensorSum`): the nonzero `λ i` and `μ j` are bounded away from
  zero, so the norm identity is a Poincaré inequality for `D`.
* **Compact resolvent.** If `S` and `T` have compact resolvent, so has `D`
  (`HilbertBasis.hasCompactResolvent_gradedTensorSum`). The square `D² = S² ⊗ 1 + 1 ⊗ T²` is a
  diagonal operator whose coefficients `λ i ² + μ j ²` have only finitely many members below every
  bound, so it has compact resolvent, and a symmetric operator whose square has compact
  resolvent has compact resolvent
  (`LinearPMap.IsFormalAdjoint.hasCompactResolvent_of_hasCompactResolvent_sq`).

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
* `HilbertBasis.ker_gradedTensorSum`, `HilbertBasis.ker_gradedTensorSum_eq_ker_diagonalPMap`,
  `HilbertBasis.finrank_ker_gradedTensorSum`: the kernel of `D`, which is that of `D²`, and its
  dimension.
* `HilbertBasis.isClosed_range_gradedTensorSum`: `D` has closed range when `S` and `T` have.
* `HilbertBasis.hasCompactResolvent_gradedTensorSum`: `D` has compact resolvent when `S` and `T`
  have.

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

variable {b c lam mu Γ} in
/-- A vector `u` of the domain of `D = S ⊗ 1 + Γ ⊗ T` and its image under `S ⊗ 1`. -/
private theorem coe_mem_graph_diagonalPMap_fst (u : (b.gradedTensorSum c lam mu Γ).domain) :
    ((u : Completion (E ⊗[𝕜] F)), (b.tensorProduct c).diagonalPMap (fun p ↦ (lam p.1 : 𝕜))
      ⟨u, mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain u.property⟩) ∈
        ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).graph :=
  mem_graph _ ⟨_, mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain u.property⟩

variable {b c lam mu Γ} in
/-- A vector `u` of the domain of `D = S ⊗ 1 + Γ ⊗ T` and its image under `1 ⊗ T`. -/
private theorem coe_mem_graph_diagonalPMap_snd (u : (b.gradedTensorSum c lam mu Γ).domain) :
    ((u : Completion (E ⊗[𝕜] F)), (b.tensorProduct c).diagonalPMap (fun p ↦ (mu p.2 : 𝕜))
      ⟨u, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain u.property⟩) ∈
        ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).graph :=
  mem_graph _ ⟨_, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain u.property⟩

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

/-- **Cauchy–Schwarz for two terms.** `‖a x + b y‖² ≤ (a² + b²) (‖x‖² + ‖y‖²)` for real `a` and
`b`. -/
private theorem norm_ofReal_mul_add_ofReal_mul_sq_le (a b : ℝ) (x y : 𝕜) :
    ‖(a : 𝕜) * x + (b : 𝕜) * y‖ ^ 2 ≤ (a ^ 2 + b ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hn : ‖(a : 𝕜) * x + (b : 𝕜) * y‖ ≤ |a| * ‖x‖ + |b| * ‖y‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  nlinarith [sq_nonneg (|a| * ‖y‖ - |b| * ‖x‖), sq_abs a, sq_abs b]

/-- `‖(a + b) z‖² = (a + b)² ‖z‖²` for real `a` and `b`. -/
private theorem norm_ofReal_add_ofReal_mul_sq (a b : ℝ) (z : 𝕜) :
    ‖((a : 𝕜) + (b : 𝕜)) * z‖ ^ 2 = (a + b) ^ 2 * ‖z‖ ^ 2 := by
  rw [← RCLike.ofReal_add, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

/-! ### Gradings anticommuting with `S` -/

section Grading

variable {b c lam mu Γ}

/-- If `Γ` only connects `b i` to `b k` with `λ k = -λ i`, then `Γ ⊗ 1` only connects `b i ⊗ c j`
to `b k ⊗ c j` with `λ k = -λ i`. -/
private theorem eq_of_inner_tensorProduct_rTensorCompletion_ne_zero
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) {p q : ι × κ}
    (h : ⟪b.tensorProduct c p, Γ.rTensorCompletion F (b.tensorProduct c q)⟫_𝕜 ≠ 0) :
    lam p.1 = -lam q.1 ∧ p.2 = q.2 := by
  rw [inner_tensorProduct_rTensorCompletion_tensorProduct] at h
  refine ⟨hΓb _ _ (left_ne_zero_of_mul h), by_contra fun hpq ↦ right_ne_zero_of_mul h ?_⟩
  exact c.orthonormal.inner_eq_zero hpq

/-- If `Γ` only connects `b i` to basis vectors `b k` with `λ k = -λ i`, then `Γ ⊗ 1` commutes with
every diagonal operator in the product basis `b i ⊗ c j` whose coefficients only depend on `λ i ²`
and `j`: it maps the graph of such an operator into itself. -/
theorem rTensorCompletion_mem_graph_diagonalPMap
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) {f : ι × κ → 𝕜}
    (hf : ∀ p q : ι × κ, lam p.1 ^ 2 = lam q.1 ^ 2 → p.2 = q.2 → f p = f q)
    {u β : Completion (E ⊗[𝕜] F)} (h : (u, β) ∈ ((b.tensorProduct c).diagonalPMap f).graph) :
    (Γ.rTensorCompletion F u, Γ.rTensorCompletion F β) ∈
      ((b.tensorProduct c).diagonalPMap f).graph :=
  (b.tensorProduct c).map_mem_graph_diagonalPMap _ (fun p q hpq ↦
    have hpq' := eq_of_inner_tensorProduct_rTensorCompletion_ne_zero hΓb hpq
    hf p q (by rw [hpq'.1, neg_sq]) hpq'.2) h

/-- If `Γ` only connects `b i` to basis vectors `b k` with `λ k = -λ i`, then `Γ ⊗ 1` commutes with
`1 ⊗ T`: if `(1 ⊗ T) u = β` then `(1 ⊗ T) ((Γ ⊗ 1) u) = (Γ ⊗ 1) β`. -/
theorem rTensorCompletion_mem_graph_snd
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) {u β : Completion (E ⊗[𝕜] F)}
    (h : (u, β) ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).graph) :
    (Γ.rTensorCompletion F u, Γ.rTensorCompletion F β) ∈
      ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).graph :=
  rTensorCompletion_mem_graph_diagonalPMap hΓb (fun _ _ _ h ↦ by simp only [h]) h

/-- If `Γ` only connects `b i` to basis vectors `b k` with `λ k = -λ i`, as when `Γ` anticommutes
with `S`, then `Γ ⊗ 1` anticommutes with `S ⊗ 1`: if `(S ⊗ 1) u = a` then
`(S ⊗ 1) ((Γ ⊗ 1) u) = -(Γ ⊗ 1) a`. -/
theorem rTensorCompletion_mem_graph_fst
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) {u a : Completion (E ⊗[𝕜] F)}
    (h : (u, a) ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).graph) :
    (Γ.rTensorCompletion F u, -Γ.rTensorCompletion F a) ∈
      ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).graph :=
  (b.tensorProduct c).map_neg_mem_graph_diagonalPMap _ (fun _ _ hpq ↦ by
    rw [(eq_of_inner_tensorProduct_rTensorCompletion_ne_zero hΓb hpq).1, RCLike.ofReal_neg]) h

/-- `Γ ⊗ 1` is an involution when `Γ` is: `(Γ ⊗ 1) ((Γ ⊗ 1) x) = x` if `Γ * Γ = 1`. -/
private theorem rTensorCompletion_rTensorCompletion_apply (hΓ2 : Γ * Γ = 1)
    (x : Completion (E ⊗[𝕜] F)) : Γ.rTensorCompletion F (Γ.rTensorCompletion F x) = x :=
  ContinuousLinearMap.involutive_of_mul_self_eq_one (by
    rw [← ContinuousLinearMap.rTensorCompletion_mul, hΓ2,
      ContinuousLinearMap.rTensorCompletion_one]) x

variable [CompleteSpace E]

/-- The cross term of `‖D u‖²` vanishes: `re ⟪(S ⊗ 1) u, (Γ ⊗ 1) (1 ⊗ T) u⟫ = 0`. -/
private theorem re_inner_rTensorCompletion_eq_zero (hΓ : IsSelfAdjoint Γ)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) {u a β : Completion (E ⊗[𝕜] F)}
    (ha : (u, a) ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).graph)
    (hβ : (u, β) ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).graph) :
    RCLike.re ⟪a, Γ.rTensorCompletion F β⟫_𝕜 = 0 := by
  -- With `v = (Γ ⊗ 1) u`, `(S ⊗ 1) v = -(Γ ⊗ 1) a` and `(1 ⊗ T) v = (Γ ⊗ 1) β`.
  have key := (b.tensorProduct c).inner_eq_inner_of_mem_graph_diagonalPMap (fun p ↦ lam p.1)
    (fun p ↦ mu p.2) ha hβ (rTensorCompletion_mem_graph_fst hΓb ha)
    (rTensorCompletion_mem_graph_snd hΓb hβ)
  have hΓ' : IsSelfAdjoint (Γ.rTensorCompletion F) := by
    simpa using hΓ.map (ContinuousLinearMap.rTensorCompletionStarAlgHom 𝕜 E F)
  have h : ⟪β, Γ.rTensorCompletion F a⟫_𝕜 = starRingEnd 𝕜 ⟪a, Γ.rTensorCompletion F β⟫_𝕜 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hΓ'.adjoint_eq, inner_conj_symm]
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
  rw [gradedTensorSum_apply, @norm_add_sq 𝕜,
    ContinuousLinearMap.norm_rTensorCompletion_apply_of_adjoint_comp_self
      (by rw [hΓ.adjoint_eq, ← ContinuousLinearMap.mul_def, hΓ2]),
    re_inner_rTensorCompletion_eq_zero hΓ hΓb (coe_mem_graph_diagonalPMap_fst u)
      (coe_mem_graph_diagonalPMap_snd u)]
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
  have hΓ' : IsSelfAdjoint (Γ.rTensorCompletion F) := by
    simpa using hΓ.map (ContinuousLinearMap.rTensorCompletionStarAlgHom 𝕜 E F)
  rw [gradedTensorSum_apply, gradedTensorSum_apply, inner_add_left, inner_add_right,
    ← ContinuousLinearMap.adjoint_inner_right, hΓ'.adjoint_eq]
  congr 1
  · exact hA _ ⟨v, mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain v.property⟩
  -- `(Γ ⊗ 1) (1 ⊗ T) v = (1 ⊗ T) (Γ ⊗ 1) v`, and `1 ⊗ T` is symmetric.
  have hv := rTensorCompletion_mem_graph_snd hΓb (coe_mem_graph_diagonalPMap_snd v)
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
  have hΓ' : IsSelfAdjoint (Γ.rTensorCompletion F) := by
    simpa using hΓ.map (ContinuousLinearMap.rTensorCompletionStarAlgHom 𝕜 E F)
  have hq := b.tensorProduct_mem_graph_gradedTensorSum c lam mu Γ q
  have hdq := mem_domain_of_mem_graph hq
  have key : ⟪(b.gradedTensorSum c lam mu Γ)† v, b.tensorProduct c q⟫_𝕜 =
      ⟪(v : Completion (E ⊗[𝕜] F)), b.gradedTensorSum c lam mu Γ ⟨_, hdq⟩⟫_𝕜 :=
    adjoint_isFormalAdjoint (b.dense_gradedTensorSum_domain c lam mu Γ) v ⟨_, hdq⟩
  rw [← (image_iff hdq).2 hq, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
    hΓ'.adjoint_eq] at key
  rw [← inner_conj_symm, key]
  simp [inner_smul_right, inner_conj_symm]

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
    · rw [show χ p = 0 by simp [hχ_def, h], norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero]
      positivity
  refine ⟨⟨_, hwD⟩, hw, hasSum_le (fun q ↦ ?_) (d.hasSum_norm_inner_sq _)
    (d.hasSum_norm_inner_sq _)⟩
  -- The coordinates of `D w` are those of `D† v` multiplied by `χ`, since `Γ ⊗ 1` preserves the
  -- regions `λ i ² + μ j ² ≤ R`.
  have hG := rTensorCompletion_mem_graph_diagonalPMap hΓb (f := χ)
    (fun p q h1 h2 ↦ by simp only [hχ_def, h1, h2]) (mem_graph (d.diagonalPMap χ) ⟨v, hv⟩)
  have hGB := rTensorCompletion_mem_graph_snd hΓb (coe_mem_graph_diagonalPMap_snd ⟨_, hwD⟩)
  rw [mem_graph_diagonalPMap_iff] at hG hGB
  have hDw : ⟪d q, b.gradedTensorSum c lam mu Γ ⟨_, hwD⟩⟫_𝕜 =
      χ q * ⟪d q, (b.gradedTensorSum c lam mu Γ)† v⟫_𝕜 := by
    rw [gradedTensorSum_apply, inner_add_right, inner_diagonalPMap_apply, hGB, hw, hG,
      inner_adjoint_gradedTensorSum_apply hΓ]
    ring
  rw [hDw, norm_mul, mul_pow]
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

omit [CompleteSpace E] hΓ hΓ2 in
/-- The coordinates of `D u` for `D = S ⊗ 1 + Γ ⊗ T`, when `Γ` only connects `b i` to basis vectors
`b k` with `λ k = -λ i`: `⟪b i ⊗ c j, D u⟫ = λ i ⟪b i ⊗ c j, u⟫ + μ j ⟪b i ⊗ c j, (Γ ⊗ 1) u⟫`. -/
theorem inner_gradedTensorSum_apply (u : (b.gradedTensorSum c lam mu Γ).domain)
    (q : ι × κ) :
    ⟪b.tensorProduct c q, b.gradedTensorSum c lam mu Γ u⟫_𝕜 =
      lam q.1 * ⟪b.tensorProduct c q, (u : Completion (E ⊗[𝕜] F))⟫_𝕜 +
        mu q.2 * ⟪b.tensorProduct c q, Γ.rTensorCompletion F u⟫_𝕜 := by
  have hGβ := rTensorCompletion_mem_graph_snd hΓb (coe_mem_graph_diagonalPMap_snd u)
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
  have hGa := rTensorCompletion_mem_graph_fst hΓb (coe_mem_graph_diagonalPMap_fst u)
  rw [mem_graph_diagonalPMap_iff] at hGa
  rw [gradedTensorSum_apply, _root_.map_add, rTensorCompletion_rTensorCompletion_apply hΓ2,
    inner_add_right,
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
/-- **The kernel of the graded tensor sum.** `D u = 0` for `D = S ⊗ 1 + Γ ⊗ T` exactly when `u` only
has coordinates `⟪b i ⊗ c j, u⟫ ≠ 0` with `λ i = 0` and `μ j = 0`. -/
theorem mem_ker_gradedTensorSum_iff {u : Completion (E ⊗[𝕜] F)} :
    u ∈ (b.gradedTensorSum c lam mu Γ).ker ↔
      ∀ p, ⟪b.tensorProduct c p, u⟫_𝕜 ≠ 0 → lam p.1 = 0 ∧ mu p.2 = 0 := by
  constructor
  · intro h p hp
    -- `D u = 0` gives `D (D u) = 0`, and `D²` has the coefficients `λ i ² + μ j ²`.
    obtain ⟨y, rfl, hy⟩ := mem_ker_iff.1 h
    have h0 : (b.gradedTensorSum c lam mu Γ y : Completion (E ⊗[𝕜] F)) ∈
        (b.gradedTensorSum c lam mu Γ).domain := hy ▸ Submodule.zero_mem _
    have hz : b.gradedTensorSum c lam mu Γ ⟨_, h0⟩ = 0 := by
      rw [show (⟨_, h0⟩ : (b.gradedTensorSum c lam mu Γ).domain) = 0 from Subtype.ext hy]
      exact LinearPMap.map_zero _
    have hg := mem_graph_diagonalPMap_gradedTensorSum_apply hΓ2 hΓb y h0
    rw [hz, mem_graph_diagonalPMap_iff] at hg
    have h1 := (mul_eq_zero.1 ((hg p).symm.trans (inner_zero_right _))).resolve_right hp
    exact sq_add_sq_eq_zero.1 (by exact_mod_cast h1)
  · intro h
    have h0 (f : ι × κ → 𝕜) (hf : ∀ q, ⟪b.tensorProduct c q, u⟫_𝕜 ≠ 0 → f q = 0) :
        (u, (0 : Completion (E ⊗[𝕜] F))) ∈ ((b.tensorProduct c).diagonalPMap f).graph := by
      rw [mem_graph_diagonalPMap_iff]
      intro q
      by_cases hq : ⟪b.tensorProduct c q, u⟫_𝕜 = 0
      · simp [hq]
      · simp [hf q hq]
    have hu := mem_graph_gradedTensorSum (Γ := Γ) b c lam mu
      (h0 (fun p ↦ (lam p.1 : 𝕜)) fun q hq ↦ by simp [(h q hq).1])
      (h0 (fun p ↦ (mu p.2 : 𝕜)) fun q hq ↦ by simp [(h q hq).2])
    rw [_root_.map_zero, add_zero] at hu
    exact mem_ker_iff.2 ⟨⟨u, mem_domain_of_mem_graph hu⟩, rfl, ((image_iff _).2 hu).symm⟩

omit [CompleteSpace E] hΓ in
/-- The kernel of `D = S ⊗ 1 + Γ ⊗ T` is that of the tensor sum `S² ⊗ 1 + 1 ⊗ T²`, the diagonal
operator with coefficients `λ i ² + μ j ²` in the product basis. -/
theorem ker_gradedTensorSum_eq_ker_diagonalPMap :
    (b.gradedTensorSum c lam mu Γ).ker =
      ((b.tensorProduct c).diagonalPMap fun p ↦
        ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)).ker := by
  ext u
  rw [mem_ker_gradedTensorSum_iff hΓ2 hΓb, mem_ker_diagonalPMap_iff]
  refine forall_congr' fun p ↦ ?_
  rw [not_imp_comm, ← RCLike.ofReal_add, RCLike.ofReal_ne_zero, ne_eq, sq_add_sq_eq_zero]

omit [CompleteSpace E] hΓ in
/-- **The kernel of the graded tensor sum** `D = S ⊗ 1 + Γ ⊗ T` is the closed span of the pure
tensors `b i ⊗ c j` with `λ i = 0` and `μ j = 0`, that is `ker S ⊗ ker T`. -/
theorem ker_gradedTensorSum :
    (b.gradedTensorSum c lam mu Γ).ker =
      (Submodule.span 𝕜
        (b.tensorProduct c '' {i | lam i = 0} ×ˢ {j | mu j = 0})).topologicalClosure := by
  rw [ker_gradedTensorSum_eq_ker_diagonalPMap hΓ2 hΓb,
    ker_diagonalPMap_tensorProduct b c (lam := fun i ↦ ((lam i ^ 2 : ℝ) : 𝕜))
      (mu := fun j ↦ ((mu j ^ 2 : ℝ) : 𝕜)) (fun _ ↦ RCLike.ofReal_nonneg.2 (sq_nonneg _))
      (fun _ ↦ RCLike.ofReal_nonneg.2 (sq_nonneg _))]
  simp

omit [CompleteSpace E] hΓ in
/-- **The dimension of the kernel of the graded tensor sum.**
`dim ker (S ⊗ 1 + Γ ⊗ T) = dim ker S · dim ker T` for `S = b.diagonalPMap λ` and
`T = c.diagonalPMap μ`. When a kernel is infinite-dimensional both sides are `0`. -/
theorem finrank_ker_gradedTensorSum :
    Module.finrank 𝕜 (b.gradedTensorSum c lam mu Γ).ker =
      Module.finrank 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker *
        Module.finrank 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker := by
  rw [ker_gradedTensorSum_eq_ker_diagonalPMap hΓ2 hΓb,
    finrank_ker_diagonalPMap_tensorProduct b c (lam := fun i ↦ ((lam i ^ 2 : ℝ) : 𝕜))
      (mu := fun j ↦ ((mu j ^ 2 : ℝ) : 𝕜)) (fun _ ↦ RCLike.ofReal_nonneg.2 (sq_nonneg _))
      (fun _ ↦ RCLike.ofReal_nonneg.2 (sq_nonneg _))]
  simp [finrank_ker_diagonalPMap]

/-- **Closed range of the graded tensor sum.** If `S = b.diagonalPMap λ` and `T = c.diagonalPMap μ`
have closed range, then so has `D = S ⊗ 1 + Γ ⊗ T`, for a grading `Γ` that only connects `b i` to
basis vectors `b k` with `λ k = -λ i`. The kernels may be infinite-dimensional. -/
theorem isClosed_range_gradedTensorSum
    (hS : _root_.IsClosed (LinearMap.range (b.diagonalPMap fun i ↦ (lam i : 𝕜)).toFun : Set E))
    (hT : _root_.IsClosed (LinearMap.range (c.diagonalPMap fun j ↦ (mu j : 𝕜)).toFun : Set F)) :
    _root_.IsClosed (LinearMap.range (b.gradedTensorSum c lam mu Γ).toFun :
      Set (Completion (E ⊗[𝕜] F))) := by
  obtain ⟨δ, hδ, hlam⟩ := (b.isClosed_range_diagonalPMap_iff _).1 hS
  obtain ⟨ε, hε, hmu⟩ := (c.isClosed_range_diagonalPMap_iff _).1 hT
  simp only [RCLike.ofReal_ne_zero, RCLike.norm_ofReal] at hlam hmu
  have hm : 0 < min δ ε := lt_min hδ hε
  refine isClosed_range_of_norm_le_mul_norm (isSelfAdjoint_gradedTensorSum hΓ hΓ2 hΓb).isClosed
    (c := (min δ ε)⁻¹) fun u hu ↦ (le_inv_mul_iff₀ hm).2 (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [mul_pow]
  -- Compare coordinates in the norm identity: `min δ ε ² ≤ λ i ² + μ j ²` unless `λ i = μ j = 0`.
  refine hasSum_le (fun p ↦ ?_) (((b.tensorProduct c).hasSum_norm_inner_sq _).mul_left _)
    (hasSum_norm_gradedTensorSum_apply_sq hΓ hΓ2 hΓb u)
  by_cases hp : lam p.1 = 0 ∧ mu p.2 = 0
  · have hker : b.tensorProduct c p ∈ (b.gradedTensorSum c lam mu Γ).ker :=
      (mem_ker_gradedTensorSum_iff hΓ2 hΓb).2 fun q hq ↦ by
        rwa [show q = p from by_contra fun h ↦ hq ((b.tensorProduct c).orthonormal.inner_eq_zero h)]
    simp [hu _ hker]
  · gcongr
    rcases not_and_or.1 hp with h | h
    · calc min δ ε ^ 2 ≤ |lam p.1| ^ 2 := by gcongr; exact (min_le_left _ _).trans (hlam _ h)
        _ ≤ lam p.1 ^ 2 + mu p.2 ^ 2 := by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
    · calc min δ ε ^ 2 ≤ |mu p.2| ^ 2 := by gcongr; exact (min_le_right _ _).trans (hmu _ h)
        _ ≤ lam p.1 ^ 2 + mu p.2 ^ 2 := by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)

/-! ### The square of the graded tensor sum -/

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
  -- `(Γ ⊗ 1) u` also lies in the domain of the tensor sum, which `Γ ⊗ 1` preserves.
  have hg : Γ.rTensorCompletion F u ∈
      (d.diagonalPMap fun p ↦ ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)).domain :=
    mem_domain_of_mem_graph <| rTensorCompletion_mem_graph_diagonalPMap hΓb
      (fun _ _ h1 h2 ↦ by simp only [h1, h2]) (mem_graph _ ⟨u, h⟩)
  rw [mem_diagonalPMap_domain_iff] at h hg
  simp only [norm_ofReal_add_ofReal_mul_sq] at h hg
  have hu : u ∈ (b.gradedTensorSum c lam mu Γ).domain := by
    rw [mem_gradedTensorSum_domain_iff]
    refine ((d.summable_norm_inner_sq u).add h).of_nonneg_of_le (fun _ ↦ by positivity)
      fun p ↦ ?_
    have : lam p.1 ^ 2 + mu p.2 ^ 2 ≤ 1 + (lam p.1 ^ 2 + mu p.2 ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (lam p.1 ^ 2 + mu p.2 ^ 2 - 1)]
    nlinarith [norm_nonneg ⟪d p, u⟫_𝕜]
  refine ⟨hu, ?_⟩
  rw [mem_gradedTensorSum_domain_iff]
  refine (h.add hg).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
  rw [inner_gradedTensorSum_apply hΓb ⟨u, hu⟩]
  calc (lam p.1 ^ 2 + mu p.2 ^ 2) * ‖_‖ ^ 2
      ≤ (lam p.1 ^ 2 + mu p.2 ^ 2) * ((lam p.1 ^ 2 + mu p.2 ^ 2) *
          (‖⟪d p, u⟫_𝕜‖ ^ 2 + ‖⟪d p, Γ.rTensorCompletion F u⟫_𝕜‖ ^ 2)) := by
        gcongr
        exact norm_ofReal_mul_add_ofReal_mul_sq_le _ _ _ _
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

/-! ### Compact resolvent -/

/-- **Compact resolvent of the graded tensor sum.** If `S = b.diagonalPMap λ` and
`T = c.diagonalPMap μ` have compact resolvent, then so has `D = S ⊗ 1 + Γ ⊗ T`, for a grading `Γ`
that only connects `b i` to basis vectors `b k` with `λ k = -λ i`: its square
`S² ⊗ 1 + 1 ⊗ T²` has compact resolvent. -/
theorem hasCompactResolvent_gradedTensorSum
    (hS : (b.diagonalPMap fun i ↦ (lam i : 𝕜)).HasCompactResolvent)
    (hT : (c.diagonalPMap fun j ↦ (mu j : 𝕜)).HasCompactResolvent) :
    (b.gradedTensorSum c lam mu Γ).HasCompactResolvent := by
  have := northcott_sq_of_hasCompactResolvent_diagonalPMap hS
  have := northcott_sq_of_hasCompactResolvent_diagonalPMap hT
  exact (isFormalAdjoint_gradedTensorSum hΓ hΓb).hasCompactResolvent_of_hasCompactResolvent_sq
    (Submodule.ext fun _ ↦ mem_domainPow_two_gradedTensorSum hΓ2 hΓb)
    (fun _ hu ↦ gradedTensorSum_apply_gradedTensorSum hΓ2 hΓb hu)
    (hasCompactResolvent_diagonalPMap_tensorProduct b c (lam := fun i ↦ lam i ^ 2)
      (mu := fun j ↦ mu j ^ 2))

end Grading

end HilbertBasis
