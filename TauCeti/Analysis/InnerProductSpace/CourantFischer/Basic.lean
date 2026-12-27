/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5, Claude Opus 4.8
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.BasisSpan
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
public import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Courant–Fischer min–max theorem and Weyl's inequality

For a finite-dimensional inner-product space over `ℝ` or `ℂ`, the min–max theorem
characterizes the decreasingly sorted eigenvalues of a symmetric endomorphism
through its Rayleigh form.  The same argument gives monotonicity under quadratic-
form domination and Weyl's perturbation bound.

## Main results

* `LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues_mul_sq`:
  diagonal expansion of the Rayleigh form in an eigenbasis.
* `LinearMap.IsSymmetric.re_inner_apply_self_le_eigenvalues_zero_mul_norm_sq` and
  `LinearMap.IsSymmetric.eigenvalues_last_mul_norm_sq_le_re_inner_apply_self`:
  the upper and lower Rayleigh bounds for arbitrary vectors.
* `LinearMap.inner_apply_self_eq_sum_of_eigenbasis` and
  `LinearEquiv.inner_symm_apply_self_eq_sum_of_eigenbasis`: over `ℝ`, the quadratic form
  `⟪S x, x⟫` and its dual `⟪S⁻¹ ξ, ξ⟫` in an eigenbasis.
* `LinearMap.sq_norm_apply_eq_sum_of_eigenbasis`:
  diagonal expansion of `‖T x‖²` in an eigenbasis.
* `LinearMap.apply_eq_smul_of_re_inner_eq_of_eigenbasis` and
  `LinearMap.apply_eq_smul_of_re_inner_eq_of_eigenbasis'`: on the span of eigenvectors whose
  eigenvalues are at most (at least) `c`, the Rayleigh form attains `c` only on eigenvectors
  for `c`.
* `LinearMap.IsSymmetric.exists_unit_vector_re_inner_le_eigenvalue` and
  `LinearMap.IsSymmetric.exists_submodule_forall_unit_eigenvalue_le_re_inner`:
  the two min–max directions.
* `LinearMap.IsSymmetric.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank`:
  the upper direction for subspaces of dimension at least `k + 1`.
* `LinearMap.IsSymmetric.eigenvalues_eq_iSup_iInf_re_inner`:
  the Courant–Fischer equality.
* `LinearMap.IsSymmetric.eigenvalue_mono`:
  monotonicity of sorted eigenvalues under quadratic-form order.
* `LinearMap.IsSymmetric.exists_unitary_le_conj_of_eigenvalues_le`: **comparison by a
  unitary**; if `λⱼ(X) ≤ λⱼ(Y)` for every `j`, then `X ≤ U Y U⁻¹` for some unitary `U`.
* `LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le` and
  `LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm`:
  Weyl's perturbation inequality.
* `LinearMap.IsSymmetric.eigenvalues_add_le` and `LinearMap.IsSymmetric.le_eigenvalues_add`:
  Weyl's additive inequalities comparing the sorted eigenvalues of `T + S` with those of `T`
  and `S`.
* `LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry` and
  `LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry'`: eigenvalue bounds for a
  symmetric compression along a linear isometry.
* `LinearMap.IsSymmetric.eigenvalues_mem_of_isometry`: the eigenvalues of such a compression lie
  in every order-connected set that contains the eigenvalues of the operator.
* `LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Iic` and
  `LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Ici`:
  eigenvalue bounds for a compression onto a subspace that contains independent vectors from a
  span of eigenvectors.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed.,
  Theorems 4.2.6 and 4.3.1.
* R. Bhatia, *Matrix Analysis*, Corollary III.2.6.

## Provenance

Ported and adapted from
[`ForTauCeti/Analysis/InnerProductSpace/CourantFischer.lean`](https://github.com/AIQ-Kitware/aiq-dkps-formalization/blob/main/ForTauCeti/Analysis/InnerProductSpace/CourantFischer.lean)
in Kitware's DKPS formalization (Apache-2.0).  The original proof development
was by Claude Fable 5, with polishing by Claude Opus 4.8 and oversight by
Jon Crall.
-/

public section

open Module (finrank)
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ}

/-- The squared norm in any orthonormal eigenbasis: if `S (w i) = μ i • w i` for all `i`, then
`‖S x‖ ^ 2 = ∑ i, ‖μ i‖ ^ 2 * ‖w.repr x i‖ ^ 2`. -/
theorem LinearMap.sq_norm_apply_eq_sum_of_eigenbasis
    (S : E →ₗ[𝕜] E) (w : OrthonormalBasis (Fin n) 𝕜 E) {μ : Fin n → 𝕜}
    (hw : ∀ i, S (w i) = μ i • w i) (x : E) :
    ‖S x‖ ^ 2 = ∑ i : Fin n, ‖μ i‖ ^ 2 * ‖w.repr x i‖ ^ 2 := by
  rw [w.norm_sq_eq_sum_sq_norm_repr (S x)]
  simp_rw [w.repr_apply_of_eigenbasis S hw, norm_mul, mul_pow]

/-- Diagonalization of the quadratic form in any orthonormal eigenbasis: if
`S (w i) = μ i • w i` for all `i`, then
`re ⟪S x, x⟫ = ∑ i, μ i * ‖w.repr x i‖ ^ 2`. -/
theorem LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis
    (S : E →ₗ[𝕜] E) (w : OrthonormalBasis (Fin n) 𝕜 E) {μ : Fin n → ℝ}
    (hw : ∀ i, S (w i) = (μ i : 𝕜) • w i) (x : E) :
    RCLike.re ⟪S x, x⟫_𝕜 = ∑ i : Fin n, μ i * ‖w.repr x i‖ ^ 2 := by
  have key : ⟪S x, x⟫_𝕜 = ((∑ i : Fin n, μ i * ‖w.repr x i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← w.repr.inner_map_map (S x) x, PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, w.repr_apply_of_eigenbasis S (μ := fun i => (μ i : 𝕜)) hw x i,
      map_mul, RCLike.conj_ofReal, mul_left_comm, RCLike.mul_conj]
  rw [key, RCLike.ofReal_re]

/-- Diagonalization of a real quadratic form in any orthonormal eigenbasis: if
`S (w i) = μ i • w i` for all `i`, then `⟪S x, x⟫ = ∑ i, μ i * ⟪w i, x⟫ ^ 2`. -/
theorem LinearMap.inner_apply_self_eq_sum_of_eigenbasis {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (S : F →ₗ[ℝ] F) (w : OrthonormalBasis (Fin n) ℝ F) {μ : Fin n → ℝ}
    (hw : ∀ i, S (w i) = μ i • w i) (x : F) :
    ⟪S x, x⟫_ℝ = ∑ i : Fin n, μ i * ⟪w i, x⟫_ℝ ^ 2 := by
  simpa [w.repr_apply_apply, sq_abs] using S.re_inner_apply_self_eq_sum_of_eigenbasis w hw x

/-- Diagonalization of the dual quadratic form in an orthonormal eigenbasis: if
`S (w i) = μ i • w i` for an invertible `S`, then `⟪S⁻¹ ξ, ξ⟫ = ∑ i, (μ i)⁻¹ * ⟪w i, ξ⟫ ^ 2`.
The eigenvalues `μ i` are then automatically nonzero. -/
theorem LinearEquiv.inner_symm_apply_self_eq_sum_of_eigenbasis {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : F ≃ₗ[ℝ] F)
    (w : OrthonormalBasis (Fin n) ℝ F) {μ : Fin n → ℝ} (hw : ∀ i, S (w i) = μ i • w i)
    (ξ : F) :
    ⟪S.symm ξ, ξ⟫_ℝ = ∑ i : Fin n, (μ i)⁻¹ * ⟪w i, ξ⟫_ℝ ^ 2 := by
  -- An eigenvalue `μ i = 0` would make the unit vector `w i` lie in the kernel of `S`.
  have hμ (i : Fin n) : μ i ≠ 0 := by
    intro h
    refine w.orthonormal.ne_zero i (S.injective ?_)
    rw [hw, h, zero_smul, map_zero]
  refine (S.symm : F →ₗ[ℝ] F).inner_apply_self_eq_sum_of_eigenbasis w (fun i ↦ ?_) ξ
  apply S.injective
  simp [hw, smul_smul, inv_mul_cancel₀ (hμ i)]

/-- On the span of the eigenvectors selected by `s`, the quadratic form is
bounded below by any lower bound on the selected values (general-eigenbasis
version of `le_re_inner_apply_self_of_mem_spanIndices`). -/
theorem LinearMap.le_re_inner_of_eigenbasis
    (S : E →ₗ[𝕜] E) (w : OrthonormalBasis (Fin n) 𝕜 E) {μ : Fin n → ℝ}
    (hw : ∀ i, S (w i) = (μ i : 𝕜) • w i) {s : Set (Fin n)} {c : ℝ}
    (hc : ∀ i ∈ s, c ≤ μ i) {x : E} (hx : x ∈ w.spanIndices s) :
    c * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜 := by
  rw [LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis S w hw x,
    -- names the application so the norm bound applies to it directly.
    show c * ‖x‖ ^ 2 = ∑ i : Fin n, c * ‖w.repr x i‖ ^ 2 by
      rw [← Finset.mul_sum, ← w.norm_sq_eq_sum_sq_norm_repr]]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : i ∈ s
  · exact mul_le_mul_of_nonneg_right (hc i hp) (sq_nonneg _)
  · rw [w.repr_eq_zero_of_mem_spanIndices hx hp]; simp

/-- Dual of `le_re_inner_of_eigenbasis`. -/
theorem LinearMap.re_inner_le_of_eigenbasis
    (S : E →ₗ[𝕜] E) (w : OrthonormalBasis (Fin n) 𝕜 E) {μ : Fin n → ℝ}
    (hw : ∀ i, S (w i) = (μ i : 𝕜) • w i) {s : Set (Fin n)} {c : ℝ}
    (hc : ∀ i ∈ s, μ i ≤ c) {x : E} (hx : x ∈ w.spanIndices s) :
    RCLike.re ⟪S x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  rw [LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis S w hw x,
    -- names the application so the norm bound applies to it directly.
    show c * ‖x‖ ^ 2 = ∑ i : Fin n, c * ‖w.repr x i‖ ^ 2 by
      rw [← Finset.mul_sum, ← w.norm_sq_eq_sum_sq_norm_repr]]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : i ∈ s
  · exact mul_le_mul_of_nonneg_right (hc i hp) (sq_nonneg _)
  · rw [w.repr_eq_zero_of_mem_spanIndices hx hp]; simp

/-- **Equality on an eigenvector span.** If `x` lies in the span of the eigenvectors selected by
`s`, all of whose eigenvalues are at most `c`, and its Rayleigh form attains the bound,
`re ⟪S x, x⟫ = c ‖x‖²`, then `x` is an eigenvector for `c` (or zero): `S x = c • x`. -/
theorem LinearMap.apply_eq_smul_of_re_inner_eq_of_eigenbasis
    (S : E →ₗ[𝕜] E) (w : OrthonormalBasis (Fin n) 𝕜 E) {μ : Fin n → ℝ}
    (hw : ∀ i, S (w i) = (μ i : 𝕜) • w i) {s : Set (Fin n)} {c : ℝ}
    (hc : ∀ i ∈ s, μ i ≤ c) {x : E} (hx : x ∈ w.spanIndices s)
    (hSx : RCLike.re ⟪S x, x⟫_𝕜 = c * ‖x‖ ^ 2) : S x = (c : 𝕜) • x := by
  -- The gap `c ‖x‖² - re ⟪S x, x⟫` is the sum of the nonnegative terms `(c - μᵢ) ‖xᵢ‖²`.
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ (c - μ i) * ‖w.repr x i‖ ^ 2 := fun i _ ↦ by
    by_cases hi : i ∈ s
    · exact mul_nonneg (sub_nonneg.mpr (hc i hi)) (sq_nonneg _)
    · simp [w.repr_eq_zero_of_mem_spanIndices hx hi]
  have hsum : ∑ i, (c - μ i) * ‖w.repr x i‖ ^ 2 = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← w.norm_sq_eq_sum_sq_norm_repr,
      ← re_inner_apply_self_eq_sum_of_eigenbasis S w hw x, hSx, sub_self]
  refine w.repr.injective (PiLp.ext fun i ↦ ?_)
  rw [w.repr_apply_of_eigenbasis S (μ := fun i ↦ (μ i : 𝕜)) hw, map_smul, PiLp.smul_apply,
    smul_eq_mul]
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i
    (Finset.mem_univ i)) with h | h
  · rw [sub_eq_zero.mp h]
  · rw [norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h), mul_zero, mul_zero]

/-- Dual of `LinearMap.apply_eq_smul_of_re_inner_eq_of_eigenbasis`: if `x` lies in the span of
eigenvectors whose eigenvalues are at least `c` and `re ⟪S x, x⟫ = c ‖x‖²`, then
`S x = c • x`. -/
theorem LinearMap.apply_eq_smul_of_re_inner_eq_of_eigenbasis'
    (S : E →ₗ[𝕜] E) (w : OrthonormalBasis (Fin n) 𝕜 E) {μ : Fin n → ℝ}
    (hw : ∀ i, S (w i) = (μ i : 𝕜) • w i) {s : Set (Fin n)} {c : ℝ}
    (hc : ∀ i ∈ s, c ≤ μ i) {x : E} (hx : x ∈ w.spanIndices s)
    (hSx : RCLike.re ⟪S x, x⟫_𝕜 = c * ‖x‖ ^ 2) : S x = (c : 𝕜) • x := by
  have h := (-S).apply_eq_smul_of_re_inner_eq_of_eigenbasis w (μ := -μ)
    (fun i ↦ by simp [hw]) (c := -c) (fun i hi ↦ neg_le_neg (hc i hi)) hx
    (by simp [inner_neg_left, hSx])
  simpa using h

/-- At an eigenvector with real eigenvalue `c`, the quadratic form equals `c * ‖x‖ ^ 2`. -/
theorem LinearMap.re_inner_eq_of_apply_eq_smul {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {T : F →ₗ[𝕜] F} {x : F} {c : ℝ}
    (h : T x = (c : 𝕜) • x) : RCLike.re ⟪T x, x⟫_𝕜 = c * ‖x‖ ^ 2 := by
  rw [h, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

namespace LinearMap.IsSymmetric

variable [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E}

/-! ### The quadratic form in the eigenbasis -/

/-- The quadratic form `re ⟪T x, x⟫` of a symmetric operator `T` expressed in
its eigenbasis: it is the eigenvalue-weighted sum of the squared norms of the
coordinates of `x`.  This is the diagonalization of the quadratic form.  (For
symmetric `T` the inner product `⟪T x, x⟫` is real, so no information is lost
by taking the real part.) -/
theorem re_inner_apply_self_eq_sum_eigenvalues_mul_sq
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (x : E) :
    RCLike.re ⟪T x, x⟫_𝕜
      = ∑ i : Fin n, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  exact re_inner_apply_self_eq_sum_of_eigenbasis T
    (hT.eigenvectorBasis hn) (hT.apply_eigenvectorBasis hn) x

/-- On the span of a selected subfamily of the eigenbasis, the quadratic form
is bounded by any bound on the selected eigenvalues: if
`x ∈ b.spanIndices s` (so its coordinates vanish off `s`) and every selected
eigenvalue satisfies `λᵢ ≤ c`, then `re ⟪T x, x⟫ ≤ c ‖x‖²`. -/
theorem re_inner_apply_self_le_of_mem_spanIndices
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {s : Set (Fin n)} {c : ℝ}
    (hc : ∀ i ∈ s, hT.eigenvalues hn i ≤ c)
    {x : E} (hx : x ∈ (hT.eigenvectorBasis hn).spanIndices s) :
    RCLike.re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  exact re_inner_le_of_eigenbasis T
    (hT.eigenvectorBasis hn) (hT.apply_eigenvectorBasis hn) hc hx

/-- Dual of `re_inner_apply_self_le_of_mem_spanIndices`: if
`x ∈ b.spanIndices s` and every selected eigenvalue satisfies `c ≤ λᵢ`, then
`c ‖x‖² ≤ re ⟪T x, x⟫`. -/
theorem le_re_inner_apply_self_of_mem_spanIndices
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {s : Set (Fin n)} {c : ℝ}
    (hc : ∀ i ∈ s, c ≤ hT.eigenvalues hn i)
    {x : E} (hx : x ∈ (hT.eigenvectorBasis hn).spanIndices s) :
    c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  exact le_re_inner_of_eigenbasis T
    (hT.eigenvectorBasis hn) (hT.apply_eigenvectorBasis hn) hc hx

/-- **Rayleigh bound by the largest eigenvalue.** For every vector `x`,
`re ⟪T x, x⟫ ≤ λ₀ ‖x‖²`, where `λ₀` is the largest eigenvalue of `T`. -/
theorem re_inner_apply_self_le_eigenvalues_zero_mul_norm_sq (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) (h0 : 0 < n) (x : E) :
    RCLike.re ⟪T x, x⟫_𝕜 ≤ hT.eigenvalues hn ⟨0, h0⟩ * ‖x‖ ^ 2 := by
  exact hT.re_inner_apply_self_le_of_mem_spanIndices hn (s := Set.univ)
    (fun i _ ↦ hT.eigenvalues_antitone hn (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val))) (by simp)

/-- **Rayleigh bound by the smallest eigenvalue.** For every vector `x`,
`λₙ₋₁ ‖x‖² ≤ re ⟪T x, x⟫`, where `λₙ₋₁` is the smallest eigenvalue of `T`. -/
theorem eigenvalues_last_mul_norm_sq_le_re_inner_apply_self (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) (h0 : 0 < n) (x : E) :
    hT.eigenvalues hn ⟨n - 1, by omega⟩ * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  exact hT.le_re_inner_apply_self_of_mem_spanIndices hn (s := Set.univ)
    (fun i _ ↦ hT.eigenvalues_antitone hn
      (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt))) (by simp)

/-! ### Discrete Courant–Fischer directional bounds -/

/-- **Courant–Fischer, upper direction.** On any subspace `V` of dimension
`k + 1` there is a unit vector `x` with `re ⟪T x, x⟫ ≤ λₖ(T)`, where `λ` is the
decreasing enumeration `LinearMap.IsSymmetric.eigenvalues` of the eigenvalues
of the symmetric operator `T`. -/
theorem exists_unit_vector_re_inner_le_eigenvalue
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (k : Fin n)
    (V : Submodule 𝕜 E) (hV : finrank 𝕜 V = (k : ℕ) + 1) :
    ∃ x ∈ V, ‖x‖ = 1 ∧ RCLike.re ⟪T x, x⟫_𝕜 ≤ hT.eigenvalues hn k := by
  set b := hT.eigenvectorBasis hn
  set W := b.spanIndices ↑(Finset.Ici k) with hW
  have hWdim : finrank 𝕜 W = n - (k : ℕ) := by
    rw [hW, b.finrank_spanIndices, Fin.card_Ici]
  -- Dimension counting: `finrank V + finrank W > finrank E`, so `V ⊓ W ≠ ⊥`.
  have hsum : finrank 𝕜 V + finrank 𝕜 W = n + 1 := by
    rw [hV, hWdim]
    omega
  have hinf : V ⊓ W ≠ ⊥ :=
    Submodule.inf_ne_bot_of_finrank_lt (by omega)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzV, hzW⟩ := Submodule.mem_inf.mp hz
  have hz0' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  set x := ((‖z‖⁻¹ : ℝ) : 𝕜) • z with hx
  have hnx : ‖x‖ = 1 := by
    rw [hx, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hz0']
  refine ⟨x, V.smul_mem _ hzV, hnx, ?_⟩
  -- The unit vector still lies in `W`; on `W` the selected eigenvalues are all `≤ λₖ`
  -- (antitone), so the spectral-subspace bound gives `re ⟪T x, x⟫ ≤ λₖ · ‖x‖² = λₖ`.
  have hxW : x ∈ W := W.smul_mem _ hzW
  calc RCLike.re ⟪T x, x⟫_𝕜
      ≤ hT.eigenvalues hn k * ‖x‖ ^ 2 :=
        hT.re_inner_apply_self_le_of_mem_spanIndices hn
          (fun _ hik => hT.eigenvalues_antitone hn (by simpa using hik)) hxW
    _ = hT.eigenvalues hn k := by rw [hnx]; ring

/-- **Courant–Fischer, upper direction, for large subspaces.** On any subspace `V` of dimension
at least `k + 1` there is a unit vector `x` with `re ⟪T x, x⟫ ≤ λₖ(T)`. -/
theorem exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (k : Fin n)
    (V : Submodule 𝕜 E) (hV : (k : ℕ) + 1 ≤ finrank 𝕜 V) :
    ∃ x ∈ V, ‖x‖ = 1 ∧ RCLike.re ⟪T x, x⟫_𝕜 ≤ hT.eigenvalues hn k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hV
  have hv' := hv.map' V.subtype (Submodule.ker_subtype _)
  have hsub : Submodule.span 𝕜 (Set.range (V.subtype ∘ v)) ≤ V :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (v j).property)
  obtain ⟨x, hxW, hx1, hxle⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue hn k
    (Submodule.span 𝕜 (Set.range (V.subtype ∘ v)))
    (by rw [finrank_span_eq_card hv']; simp)
  exact ⟨x, hsub hxW, hx1, hxle⟩

/-- **Courant–Fischer, lower direction.** There is a subspace `V` of dimension
`k + 1` on which every unit vector `x` satisfies `λₖ(T) ≤ re ⟪T x, x⟫`, where
`λ` is the decreasing enumeration `LinearMap.IsSymmetric.eigenvalues` of the
eigenvalues of the symmetric operator `T`.

Witness: `V = span {bᵢ : i ≤ k}`; on it the quadratic form is bounded below by
`λₖ` since all involved eigenvalues are `≥ λₖ`. -/
theorem exists_submodule_forall_unit_eigenvalue_le_re_inner
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (k : Fin n) :
    ∃ V : Submodule 𝕜 E, finrank 𝕜 V = (k : ℕ) + 1 ∧
      ∀ x ∈ V, ‖x‖ = 1 → hT.eigenvalues hn k ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  set b := hT.eigenvectorBasis hn
  refine ⟨b.spanIndices ↑(Finset.Iic k), ?_, ?_⟩
  · rw [b.finrank_spanIndices, Fin.card_Iic]
  · intro x hxV hnx
    -- On this subspace the selected eigenvalues are all `≥ λₖ` (antitone), so the dual
    -- spectral-subspace bound gives `λₖ = λₖ · ‖x‖² ≤ re ⟪T x, x⟫`.
    calc hT.eigenvalues hn k
        = hT.eigenvalues hn k * ‖x‖ ^ 2 := by rw [hnx]; ring
      _ ≤ RCLike.re ⟪T x, x⟫_𝕜 :=
          hT.le_re_inner_apply_self_of_mem_spanIndices hn
            (fun _ hik => hT.eigenvalues_antitone hn (by simpa using hik)) hxV

/-! ### The Courant–Fischer min-max equality -/

/-- **Courant–Fischer min-max equality.** The `k`-th (decreasingly sorted)
eigenvalue of a symmetric operator on a finite-dimensional inner product space
over `𝕜 = ℝ, ℂ` is the supremum, over the subspaces `V` of dimension `k + 1`,
of the infimum of the Rayleigh quotient `re ⟪T x, x⟫` over the unit vectors of
`V`.

Horn & Johnson, *Matrix Analysis* 2nd ed., Theorem 4.2.6. -/
theorem eigenvalues_eq_iSup_iInf_re_inner
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (k : Fin n) :
    hT.eigenvalues hn k =
      ⨆ V : {V : Submodule 𝕜 E // finrank 𝕜 V = (k : ℕ) + 1},
        ⨅ x : {x : E // x ∈ (V : Submodule 𝕜 E) ∧ ‖x‖ = 1},
          RCLike.re ⟪T (x : E), (x : E)⟫_𝕜 := by
  have hn0 : 0 < n := k.pos
  -- Uniform Rayleigh lower bound: every unit vector has quadratic form at least
  -- the smallest eigenvalue; this bounds every inner infimum below.
  set m : Fin n := ⟨n - 1, by omega⟩
  have hray (x : E) (hx : ‖x‖ = 1) :
      hT.eigenvalues hn m ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
    simpa [hx] using hT.eigenvalues_last_mul_norm_sq_le_re_inner_apply_self hn hn0 x
  have hbddB : ∀ V : {V : Submodule 𝕜 E // finrank 𝕜 V = (k : ℕ) + 1},
      BddBelow (Set.range fun x : {x : E // x ∈ (V : Submodule 𝕜 E) ∧ ‖x‖ = 1} =>
        RCLike.re ⟪T (x : E), (x : E)⟫_𝕜) := by
    intro V
    exact ⟨hT.eigenvalues hn m, by rintro _ ⟨x, rfl⟩; exact hray _ x.property.2⟩
  -- Every inner infimum is at most `λₖ` (upper direction).
  have hupper : ∀ V : {V : Submodule 𝕜 E // finrank 𝕜 V = (k : ℕ) + 1},
      (⨅ x : {x : E // x ∈ (V : Submodule 𝕜 E) ∧ ‖x‖ = 1},
        RCLike.re ⟪T (x : E), (x : E)⟫_𝕜) ≤ hT.eigenvalues hn k := by
    intro V
    obtain ⟨x, hxV, hx1, hxle⟩ :=
      hT.exists_unit_vector_re_inner_le_eigenvalue hn k V.val V.property
    exact (ciInf_le (hbddB V) ⟨x, hxV, hx1⟩).trans hxle
  -- The lower-direction witness subspace attains `λₖ` from below.
  obtain ⟨V₀, hV₀dim, hV₀low⟩ :=
    hT.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k
  have : Nonempty {V : Submodule 𝕜 E // finrank 𝕜 V = (k : ℕ) + 1} :=
    ⟨⟨V₀, hV₀dim⟩⟩
  obtain ⟨x₀, hx₀V, hx₀1, -⟩ :=
    hT.exists_unit_vector_re_inner_le_eigenvalue hn k V₀ hV₀dim
  refine le_antisymm ?_ (ciSup_le hupper)
  have hlow : hT.eigenvalues hn k ≤
      ⨅ x : {x : E // x ∈ ((⟨V₀, hV₀dim⟩ :
          {V : Submodule 𝕜 E // finrank 𝕜 V = (k : ℕ) + 1}) :
            Submodule 𝕜 E) ∧ ‖x‖ = 1},
        RCLike.re ⟪T (x : E), (x : E)⟫_𝕜 := by
    have : Nonempty {x : E // x ∈ V₀ ∧ ‖x‖ = 1} := ⟨⟨x₀, hx₀V, hx₀1⟩⟩
    exact le_ciInf fun x => hV₀low _ x.property.1 x.property.2
  have hbddA : BddAbove (Set.range
      fun V : {V : Submodule 𝕜 E // finrank 𝕜 V = (k : ℕ) + 1} =>
        ⨅ x : {x : E // x ∈ (V : Submodule 𝕜 E) ∧ ‖x‖ = 1},
          RCLike.re ⟪T (x : E), (x : E)⟫_𝕜) :=
    ⟨hT.eigenvalues hn k, by rintro _ ⟨V, rfl⟩; exact hupper V⟩
  exact hlow.trans (le_ciSup hbddA ⟨V₀, hV₀dim⟩)

/-! ### Loewner monotonicity

A fact needed by the Ky Fan / unitarily-invariant-norm development: the sorted
eigenvalues are monotone in the quadratic form (Loewner order). -/

/-- **Loewner monotonicity of the sorted eigenvalues.**  If the quadratic form
of `T` is dominated by that of `S`, then so is every sorted eigenvalue. -/
theorem eigenvalue_mono
    (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n)
    (h : ∀ x, RCLike.re ⟪T x, x⟫_𝕜 ≤ RCLike.re ⟪S x, x⟫_𝕜) (k : Fin n) :
    hT.eigenvalues hn k ≤ hS.eigenvalues hn k := by
  obtain ⟨V, hVdim, hVlow⟩ :=
    hT.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k
  obtain ⟨x, hxV, hnx, hup⟩ :=
    hS.exists_unit_vector_re_inner_le_eigenvalue hn k V hVdim
  calc hT.eigenvalues hn k ≤ RCLike.re ⟪T x, x⟫_𝕜 := hVlow x hxV hnx
    _ ≤ RCLike.re ⟪S x, x⟫_𝕜 := h x
    _ ≤ hS.eigenvalues hn k := hup

/-- **Comparison by a unitary.** If the sorted eigenvalues of the symmetric operators `X` and
`Y` satisfy `λⱼ(X) ≤ λⱼ(Y)` for every `j`, then `X ≤ U Y U⁻¹` for some unitary `U`. -/
theorem exists_unitary_le_conj_of_eigenvalues_le {X Y : E →ₗ[𝕜] E} (hX : X.IsSymmetric)
    (hY : Y.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)
    (h : ∀ j, hX.eigenvalues hn j ≤ hY.eigenvalues hn j) :
    ∃ U : E ≃ₗᵢ[𝕜] E,
      ((U : E →ₗ[𝕜] E) ∘ₗ Y ∘ₗ (U.symm : E →ₗ[𝕜] E) - X).IsPositive := by
  -- `U` maps the eigenbasis of `Y` to that of `X`, so `U Y U⁻¹ - X` is diagonal in the latter.
  set bX := hX.eigenvectorBasis hn
  set U := (hY.eigenvectorBasis hn).equiv bX (Equiv.refl _)
  refine ⟨U, ((isSymmetric_linearIsometryEquiv_conj_iff Y U).mpr hY).sub hX, fun x ↦ ?_⟩
  have hD : ∀ i, ((U : E →ₗ[𝕜] E) ∘ₗ Y ∘ₗ (U.symm : E →ₗ[𝕜] E) - X) (bX i) =
      ((hY.eigenvalues hn i - hX.eigenvalues hn i : ℝ) : 𝕜) • bX i := fun i ↦ by
    simp [U, bX, hY.apply_eigenvectorBasis, hX.apply_eigenvectorBasis, sub_smul]
  rw [re_inner_apply_self_eq_sum_of_eigenbasis _ bX hD]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (h i)) (sq_nonneg _)

/-- The span of a selected subfamily of the eigenbasis of a symmetric operator
is invariant under the operator. -/
theorem map_mem_spanIndices (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    (s : Set (Fin n)) {x : E}
    (hx : x ∈ (hT.eigenvectorBasis hn).spanIndices s) :
    T x ∈ (hT.eigenvectorBasis hn).spanIndices s := by
  rw [OrthonormalBasis.spanIndices_eq_span] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    rw [hT.apply_eigenvectorBasis hn j]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

end LinearMap.IsSymmetric

/-! ### Weyl's inequality -/

namespace LinearMap.IsSymmetric

variable [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E}

/-- One-sided Weyl bound: `λₖ(S) − λₖ(T) ≤ ‖S − T‖op`.  This is the core
estimate; Weyl's inequality follows by symmetry.

We take a witness subspace `V` of dimension `k + 1` on which
`λₖ(S) ≤ re ⟪S x, x⟫` (lower direction for `S`), then a unit vector `x ∈ V`
with `re ⟪T x, x⟫ ≤ λₖ(T)` (upper direction for `T`).  The difference is
controlled by Cauchy–Schwarz. -/
private theorem eigenvalues_sub_le
    (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n)
    {ε : ℝ} (hε : ∀ x : E, ‖(S - T) x‖ ≤ ε * ‖x‖) (k : Fin n) :
    hS.eigenvalues hn k - hT.eigenvalues hn k ≤ ε := by
  obtain ⟨V, hVdim, hVlow⟩ :=
    hS.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k
  obtain ⟨x, hxV, hnx, hTup⟩ :=
    hT.exists_unit_vector_re_inner_le_eigenvalue hn k V hVdim
  have hSlow : hS.eigenvalues hn k ≤ RCLike.re ⟪S x, x⟫_𝕜 := hVlow x hxV hnx
  -- `λₖ(S) − λₖ(T) ≤ re ⟪Sx,x⟫ − re ⟪Tx,x⟫ = re ⟪(S−T)x,x⟫ ≤ ‖(S−T)x‖ ≤ ε`.
  have hdiff : RCLike.re ⟪S x, x⟫_𝕜 - RCLike.re ⟪T x, x⟫_𝕜
      = RCLike.re ⟪(S - T) x, x⟫_𝕜 := by
    rw [LinearMap.sub_apply, inner_sub_left, map_sub]
  have hcs : RCLike.re ⟪(S - T) x, x⟫_𝕜 ≤ ‖(S - T) x‖ * ‖x‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hbnd : ‖(S - T) x‖ * ‖x‖ ≤ ε := by
    simpa [hnx] using hε x
  calc hS.eigenvalues hn k - hT.eigenvalues hn k
      ≤ RCLike.re ⟪S x, x⟫_𝕜 - RCLike.re ⟪T x, x⟫_𝕜 := by linarith
    _ = RCLike.re ⟪(S - T) x, x⟫_𝕜 := hdiff
    _ ≤ ‖(S - T) x‖ * ‖x‖ := hcs
    _ ≤ ε := hbnd

/-- **Weyl's inequality** for symmetric operators on a finite-dimensional inner
product space over `𝕜 = ℝ, ℂ`: the `k`-th (decreasingly sorted) eigenvalues of
`T` and `S` differ by at most the operator norm of `T − S`.

At `LinearMap` level there is no operator norm, so the bound is supplied as the
pointwise hypothesis `∀ x, ‖(T − S) x‖ ≤ ε * ‖x‖`; see
`LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm` for the continuous-linear-map
operator-norm form.

Horn & Johnson, *Matrix Analysis* 2nd ed., Theorem 4.3.1; Bhatia,
*Matrix Analysis*, Corollary III.2.6. -/
theorem abs_eigenvalue_sub_eigenvalue_le
    (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n)
    {ε : ℝ} (hε : ∀ x : E, ‖(T - S) x‖ ≤ ε * ‖x‖) (k : Fin n) :
    |hT.eigenvalues hn k - hS.eigenvalues hn k| ≤ ε := by
  -- The two directions of `eigenvalues_sub_le`, with the roles of `T` and `S`
  -- swapped, using `‖(T − S) x‖ = ‖(S − T) x‖`.
  have hεsymm : ∀ x : E, ‖(S - T) x‖ ≤ ε * ‖x‖ := by
    intro x
    have : (S - T) x = -((T - S) x) := by
      rw [LinearMap.sub_apply, LinearMap.sub_apply]; abel
    rw [this, norm_neg]; exact hε x
  rw [abs_le]
  constructor
  · have := eigenvalues_sub_le hT hS hn hεsymm k
    linarith
  · have := eigenvalues_sub_le hS hT hn hε k
    linarith

/-- **Weyl's inequality**, operator-norm form, for symmetric (equivalently,
self-adjoint) continuous linear maps on a finite-dimensional inner product
space: the `k`-th sorted eigenvalues of `T` and `S` differ by at most
`‖T − S‖`.  The symmetry hypotheses are stated on the underlying linear maps
so that the signature does not require the adjoint star structure (whose
instance needs `CompleteSpace E`, which `FiniteDimensional` deliberately does
not register as an instance).

The bound is expressed directly in the norm of a continuous linear map. -/
theorem abs_eigenvalue_sub_eigenvalue_le_norm
    {T S : E →L[𝕜] E}
    (hT : LinearMap.IsSymmetric (T : E →ₗ[𝕜] E))
    (hS : LinearMap.IsSymmetric (S : E →ₗ[𝕜] E))
    (hn : finrank 𝕜 E = n) (k : Fin n) :
    |hT.eigenvalues hn k - hS.eigenvalues hn k| ≤ ‖T - S‖ := by
  refine abs_eigenvalue_sub_eigenvalue_le hT hS hn (fun x => ?_) k
  simpa using (T - S).le_opNorm x

/-- Weyl's inequality for linear maps, using the operator norm of the
corresponding continuous linear map.  Unlike the preceding theorem, the symmetry
hypotheses and eigenvalue enumeration are directly attached to `LinearMap`s. -/
theorem abs_eigenvalues_sub_le_opNorm
    {T S : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) (k : Fin n) :
    |hT.eigenvalues hn k - hS.eigenvalues hn k|
      ≤ ‖LinearMap.toContinuousLinearMap (T - S)‖ := by
  refine abs_eigenvalue_sub_eigenvalue_le hT hS hn (fun x => ?_) k
  have hx := (LinearMap.toContinuousLinearMap (T - S)).le_opNorm x
  rwa [LinearMap.coe_toContinuousLinearMap'] at hx

/-- Sorted eigenvalues are congruent along an operator equality (the eigenvalue
enumeration depends only on the operator, not on the symmetry proof). -/
theorem eigenvalues_congr {S₁ S₂ : E →ₗ[𝕜] E} (h : S₁ = S₂)
    (hS₁ : S₁.IsSymmetric) (hS₂ : S₂.IsSymmetric) (hn : finrank 𝕜 E = n) :
    hS₁.eigenvalues hn = hS₂.eigenvalues hn := by
  subst h; rfl

/-- The ordered eigenvalues of a family of symmetric operators that depends continuously on a
parameter, in the operator norm, are continuous in the parameter. -/
theorem continuous_eigenvalues {X : Type*} [TopologicalSpace X] {T : X → E →ₗ[𝕜] E}
    (hT : ∀ x, (T x).IsSymmetric)
    (hc : Continuous fun x => LinearMap.toContinuousLinearMap (T x))
    (hn : finrank 𝕜 E = n) : Continuous fun x => (hT x).eigenvalues hn := by
  refine continuous_pi fun k => continuous_iff_continuousAt.2 fun x₀ => ?_
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  filter_upwards [Metric.continuousAt_iff'.1 hc.continuousAt ε hε] with x hx
  rw [Real.dist_eq]
  refine (abs_eigenvalues_sub_le_opNorm (hT x) (hT x₀) hn k).trans_lt ?_
  rwa [map_sub, ← dist_eq_norm]

/-- The ordered eigenvalues of a linear family of symmetric operators, parametrized continuously
through a finite-dimensional normed space, are continuous: a linear map out of a
finite-dimensional normed space is continuous for the operator norm. The family need only be
symmetric along the parametrization `f`, for instance on a subspace of the parameter space. -/
theorem continuous_eigenvalues_comp_linearMap {X M : Type*} [TopologicalSpace X]
    [NormedAddCommGroup M] [NormedSpace 𝕜 M] [FiniteDimensional 𝕜 M]
    (L : M →ₗ[𝕜] E →ₗ[𝕜] E)
    {f : X → M} (hf : Continuous f) (hT : ∀ x, (L (f x)).IsSymmetric)
    (hn : finrank 𝕜 E = n) : Continuous fun x => (hT x).eigenvalues hn := by
  have hL := LinearMap.continuous_of_finiteDimensional
    ((LinearMap.toContinuousLinearMap : (E →ₗ[𝕜] E) ≃ₗ[𝕜] E →L[𝕜] E).toLinearMap ∘ₗ L)
  refine continuous_eigenvalues hT ?_ hn
  simpa only [Function.comp_def, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap] using hL.comp hf

/-- The eigenvalue enumeration does not depend on which witness of the dimension indexes
it: two witnesses `finrank 𝕜 E = m` and `finrank 𝕜 E = n` enumerate the same eigenvalues,
read across the induced `Fin m ≃ Fin n`.

Both spellings occur in practice.  A matrix over `Fin n` has
`Matrix.IsHermitian.eigenvalues₀` indexed by `Fin (Fintype.card (Fin n))`, while the
operator theory it is transported to indexes by `Fin n`; `Fintype.card (Fin n) = n` is a
theorem and not definitional, so the two index types are genuinely different. -/
theorem eigenvalues_cast {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {m : ℕ}
    (hm : finrank 𝕜 E = m) (hn : finrank 𝕜 E = n) (hmn : m = n) (i : Fin m) :
    hT.eigenvalues hm i = hT.eigenvalues hn (Fin.cast hmn i) := by
  subst hmn; rfl

/-! ### Weyl's additive inequalities -/

/-- **Weyl's additive inequality**, upper form: for symmetric operators `T` and `S` and indices
with `i + j ≤ k`, the decreasingly sorted eigenvalues satisfy `λₖ(T + S) ≤ λᵢ(T) + λⱼ(S)`.
Indices start at `0`, so for `k = i + j` this is the classical
`λ_{i+j-1}(T + S) ≤ λᵢ(T) + λⱼ(S)` in one-based indexing.

Horn & Johnson, *Matrix Analysis* 2nd ed., Theorem 4.3.1; Bhatia, *Matrix Analysis*,
Theorem III.2.1. -/
theorem eigenvalues_add_le (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n)
    {i j k : Fin n} (hk : (i : ℕ) + j ≤ k) :
    (hT.add hS).eigenvalues hn k ≤ hT.eigenvalues hn i + hS.eigenvalues hn j := by
  -- A nonzero vector in the head span of `T + S` up to `k` and the tail spans of `T` from `i`
  -- and of `S` from `j` exists by counting dimensions: `(k + 1) + (n - i) + (n - j) > 2 n`.
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.inf_inf_ne_bot_of_finrank_lt
      (U := ((hT.add hS).eigenvectorBasis hn).spanIndices ↑(Finset.Iic k))
      (V := (hT.eigenvectorBasis hn).spanIndices ↑(Finset.Ici i))
      (W := (hS.eigenvectorBasis hn).spanIndices ↑(Finset.Ici j))
      (by simp only [OrthonormalBasis.finrank_spanIndices, Fin.card_Iic, Fin.card_Ici]; omega))
  obtain ⟨⟨hxTS, hxT⟩, hxS⟩ := hx
  have hlow := (hT.add hS).le_re_inner_apply_self_of_mem_spanIndices hn
    (fun _ h ↦ (hT.add hS).eigenvalues_antitone hn (by simpa using h)) hxTS
  have hTup := hT.re_inner_apply_self_le_of_mem_spanIndices hn
    (fun _ h ↦ hT.eigenvalues_antitone hn (by simpa using h)) hxT
  have hSup := hS.re_inner_apply_self_le_of_mem_spanIndices hn
    (fun _ h ↦ hS.eigenvalues_antitone hn (by simpa using h)) hxS
  rw [LinearMap.add_apply, inner_add_left, map_add] at hlow
  exact (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hx0) 2)).mp (by linarith)

/-- **Weyl's additive inequality**, lower form: for symmetric operators `T` and `S` on an
`n`-dimensional space and indices with `k + n ≤ i + j + 1`, the decreasingly sorted eigenvalues
satisfy `λᵢ(T) + λⱼ(S) ≤ λₖ(T + S)`. For `k + n = i + j + 1` this is the classical
`λᵢ(T) + λⱼ(S) ≤ λ_{i+j-n}(T + S)` in one-based indexing.

Horn & Johnson, *Matrix Analysis* 2nd ed., Theorem 4.3.1; Bhatia, *Matrix Analysis*,
Theorem III.2.1. -/
theorem le_eigenvalues_add (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n)
    {i j k : Fin n} (hk : (k : ℕ) + n ≤ i + j + 1) :
    hT.eigenvalues hn i + hS.eigenvalues hn j ≤ (hT.add hS).eigenvalues hn k := by
  -- A nonzero vector in the tail span of `T + S` from `k` and the head spans of `T` up to `i`
  -- and of `S` up to `j` exists by counting dimensions: `(n - k) + (i + 1) + (j + 1) > 2 n`.
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.inf_inf_ne_bot_of_finrank_lt
      (U := ((hT.add hS).eigenvectorBasis hn).spanIndices ↑(Finset.Ici k))
      (V := (hT.eigenvectorBasis hn).spanIndices ↑(Finset.Iic i))
      (W := (hS.eigenvectorBasis hn).spanIndices ↑(Finset.Iic j))
      (by simp only [OrthonormalBasis.finrank_spanIndices, Fin.card_Iic, Fin.card_Ici]; omega))
  obtain ⟨⟨hxTS, hxT⟩, hxS⟩ := hx
  have hup := (hT.add hS).re_inner_apply_self_le_of_mem_spanIndices hn
    (fun _ h ↦ (hT.add hS).eigenvalues_antitone hn (by simpa using h)) hxTS
  have hTlow := hT.le_re_inner_apply_self_of_mem_spanIndices hn
    (fun _ h ↦ hT.eigenvalues_antitone hn (by simpa using h)) hxT
  have hSlow := hS.le_re_inner_apply_self_of_mem_spanIndices hn
    (fun _ h ↦ hS.eigenvalues_antitone hn (by simpa using h)) hxS
  rw [LinearMap.add_apply, inner_add_left, map_add] at hup
  exact (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hx0) 2)).mp (by linarith)

end LinearMap.IsSymmetric

namespace LinearMap.IsSymmetric

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
  {n m : ℕ} {T : E →ₗ[𝕜] E} {S : F →ₗ[𝕜] F}

/-- **Cauchy interlacing for a compression, upper bound.** If `S` is the compression of the
symmetric operator `T` along a linear isometry `ι`, then `λₖ(S) ≤ λₖ(T)`. -/
theorem eigenvalues_le_eigenvalues_of_isometry (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hE : finrank 𝕜 E = n) (hF : finrank 𝕜 F = m) (ι : F →ₗᵢ[𝕜] E)
    (hST : ∀ x, ⟪S x, x⟫_𝕜 = ⟪T (ι x), ι x⟫_𝕜) (hmn : m ≤ n) (k : Fin m) :
    hS.eigenvalues hF k ≤ hT.eigenvalues hE (Fin.castLE hmn k) := by
  obtain ⟨V, hVdim, hVlow⟩ := hS.exists_submodule_forall_unit_eigenvalue_le_re_inner hF k
  obtain ⟨y, hyV, hy1, hyle⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue hE
    (Fin.castLE hmn k) (V.map ι.toLinearMap)
    (by rw [← (Submodule.equivMapOfInjective _ ι.injective V).finrank_eq, hVdim]; simp)
  obtain ⟨x, hxV, rfl⟩ := Submodule.mem_map.mp hyV
  calc _ ≤ RCLike.re ⟪S x, x⟫_𝕜 := hVlow x hxV (by simpa using hy1)
    _ = RCLike.re ⟪T (ι x), ι x⟫_𝕜 := congrArg RCLike.re (hST x)
    _ ≤ _ := hyle

/-- **Cauchy interlacing for a compression, lower bound.** If `S` is the compression of the
symmetric operator `T` along a linear isometry `ι`, then `λ_{k + (n - m)}(T) ≤ λₖ(S)`. -/
theorem eigenvalues_le_eigenvalues_of_isometry' (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hE : finrank 𝕜 E = n) (hF : finrank 𝕜 F = m) (ι : F →ₗᵢ[𝕜] E)
    (hST : ∀ x, ⟪S x, x⟫_𝕜 = ⟪T (ι x), ι x⟫_𝕜) (hmn : m ≤ n) (k : Fin m) :
    hT.eigenvalues hE (Fin.cast (Nat.add_sub_of_le hmn) (k.addNat (n - m))) ≤
      hS.eigenvalues hF k := by
  obtain ⟨V, hVdim, hVlow⟩ := hT.exists_submodule_forall_unit_eigenvalue_le_re_inner hE
    (Fin.cast (Nat.add_sub_of_le hmn) (k.addNat (n - m)))
  have hU : (k : ℕ) + 1 ≤ finrank 𝕜 (V.comap ι.toLinearMap) := by
    have := Submodule.finrank_add_finrank_le_finrank_comap_add_finrank ι.toLinearMap V
    simp only [hE, hF, hVdim, Fin.val_cast, Fin.val_addNat] at this
    omega
  obtain ⟨x, hxW, hx1, hxle⟩ :=
    hS.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hF k _ hU
  calc _ ≤ RCLike.re ⟪T (ι x), ι x⟫_𝕜 := hVlow _ hxW (by simpa using hx1)
    _ = RCLike.re ⟪S x, x⟫_𝕜 := congrArg RCLike.re (hST x).symm
    _ ≤ _ := hxle

/-- The eigenvalues of a compression of a symmetric operator `T` along a linear isometry lie in
every order-connected set `I` that contains the eigenvalues of `T`. -/
theorem eigenvalues_mem_of_isometry (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hE : finrank 𝕜 E = n) (hF : finrank 𝕜 F = m) (ι : F →ₗᵢ[𝕜] E)
    (hST : ∀ x, ⟪S x, x⟫_𝕜 = ⟪T (ι x), ι x⟫_𝕜) {I : Set ℝ} [I.OrdConnected]
    (hI : ∀ l, hT.eigenvalues hE l ∈ I) (k : Fin m) : hS.eigenvalues hF k ∈ I := by
  have hmn : m ≤ n := hF ▸ hE ▸ ι.toLinearMap.finrank_le_finrank_of_injective ι.injective
  exact I.Icc_subset (hI _) (hI _)
    ⟨hT.eigenvalues_le_eigenvalues_of_isometry' hS hE hF ι hST hmn k,
      hT.eigenvalues_le_eigenvalues_of_isometry hS hE hF ι hST hmn k⟩

/-- **Compressions, lower bound.** Let `S` be the compression of the symmetric operator `T`
along a linear isometry `ι`, and let `x` be a family whose members `x i`, `i ≤ j`, are linearly
independent. If, for each `i ≤ j`, `x i` lies in the range of `ι` and in the span of the
eigenvectors of `T` with index at most `l`, then `λ_l(T) ≤ λ_j(S)`. -/
theorem eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Iic (hT : T.IsSymmetric)
    (hS : S.IsSymmetric) (hE : finrank 𝕜 E = n) (hF : finrank 𝕜 F = m) (ι : F →ₗᵢ[𝕜] E)
    (hST : ∀ x, ⟪S x, x⟫_𝕜 = ⟪T (ι x), ι x⟫_𝕜) {x : Fin m → E} {j : Fin m}
    (hx : LinearIndependent 𝕜 (x ∘ ((↑) : Finset.Iic j → Fin m)))
    (hxι : ∀ i ≤ j, x i ∈ LinearMap.range ι.toLinearMap) {l : Fin n}
    (hxl : ∀ i ≤ j, x i ∈ (hT.eigenvectorBasis hE).spanIndices ↑(Finset.Iic l)) :
    hT.eigenvalues hE l ≤ hS.eigenvalues hF j := by
  have hU := ι.toLinearMap.card_le_finrank_comap_of_linearIndependent hx fun i ↦
    ⟨hxι i (Finset.mem_Iic.1 i.property),
      hxl i (Finset.mem_Iic.1 i.property)⟩
  rw [Fintype.card_coe, Fin.card_Iic] at hU
  obtain ⟨y, hyU, hy1, hyle⟩ :=
    hS.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hF j _ hU
  have hT' := hT.le_re_inner_apply_self_of_mem_spanIndices hE
    (fun s hs ↦ hT.eigenvalues_antitone hE (by simpa using hs)) (Submodule.mem_comap.1 hyU)
  rw [LinearIsometry.coe_toLinearMap, ← hST, ι.norm_map, hy1, one_pow, mul_one] at hT'
  exact hT'.trans hyle

/-- **Compressions, upper bound.** Let `S` be the compression of the symmetric operator `T`
along a linear isometry `ι`, and let `x` be a family whose members `x i`, `i ≥ j`, are linearly
independent. If, for each `i ≥ j`, `x i` lies in the range of `ι` and in the span of the
eigenvectors of `T` with index at least `l`, then `λ_j(S) ≤ λ_l(T)`. -/
theorem eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Ici (hT : T.IsSymmetric)
    (hS : S.IsSymmetric) (hE : finrank 𝕜 E = n) (hF : finrank 𝕜 F = m) (ι : F →ₗᵢ[𝕜] E)
    (hST : ∀ x, ⟪S x, x⟫_𝕜 = ⟪T (ι x), ι x⟫_𝕜) {x : Fin m → E} {j : Fin m}
    (hx : LinearIndependent 𝕜 (x ∘ ((↑) : Finset.Ici j → Fin m)))
    (hxι : ∀ i ≥ j, x i ∈ LinearMap.range ι.toLinearMap) {l : Fin n}
    (hxl : ∀ i ≥ j, x i ∈ (hT.eigenvectorBasis hE).spanIndices ↑(Finset.Ici l)) :
    hS.eigenvalues hF j ≤ hT.eigenvalues hE l := by
  have hU := ι.toLinearMap.card_le_finrank_comap_of_linearIndependent hx fun i ↦
    ⟨hxι i (Finset.mem_Ici.1 i.property),
      hxl i (Finset.mem_Ici.1 i.property)⟩
  rw [Fintype.card_coe, Fin.card_Ici] at hU
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.inf_ne_bot_of_finrank_lt
      (V := ((hT.eigenvectorBasis hE).spanIndices ↑(Finset.Ici l)).comap ι.toLinearMap)
      (W := (hS.eigenvectorBasis hF).spanIndices ↑(Finset.Iic j)) (by
        rw [(hS.eigenvectorBasis hF).finrank_spanIndices, Fin.card_Iic, hF]
        omega))
  have hT' := hT.re_inner_apply_self_le_of_mem_spanIndices hE
    (fun s hs ↦ hT.eigenvalues_antitone hE (by simpa using hs))
    (Submodule.mem_comap.1 (Submodule.mem_inf.1 hz).1)
  have hS' := hS.le_re_inner_apply_self_of_mem_spanIndices hF
    (fun s hs ↦ hS.eigenvalues_antitone hF (by simpa using hs)) (Submodule.mem_inf.1 hz).2
  rw [LinearIsometry.coe_toLinearMap, ← hST, ι.norm_map] at hT'
  exact le_of_mul_le_mul_right (hS'.trans hT') (pow_pos (norm_pos_iff.2 hz0) 2)

end LinearMap.IsSymmetric

end
