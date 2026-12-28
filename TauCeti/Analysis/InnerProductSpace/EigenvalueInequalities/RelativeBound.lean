/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic

/-!
# Eigenvalues under a relatively bounded perturbation

Let `T` be a positive and `W` a symmetric operator on a finite-dimensional inner product space
over `𝕜 = ℝ` or `ℂ`, and suppose that `W` is bounded relative to `T`:

  `‖W x‖ ≤ b ‖T x‖` for every `x`, with `0 ≤ b`.

This allows `W` to be large where `T` is large, so it is not a bound for the norm of `W`, and
Weyl's inequality only gives an error proportional to `‖W‖`. The relative bound moves each
eigenvalue of `T` by an amount proportional to that eigenvalue instead: the eigenvalues of `T + W`
lie in the union of the intervals `[(1 - b) λ, (1 + b) λ]`, where `λ` runs over the eigenvalues
of `T`.

The hypothesis is the operator inequality `W² ≤ b² T²`
(`LinearMap.IsSymmetric.comp_self_le_smul_comp_self_iff`). It implies `± W ≤ b T`, which is the
operator monotonicity of the square root. In finite dimension there is a direct argument: if
`(A - W) x = μ x` with `A` positive and `μ < 0`, then
`‖W x‖² = ‖A x‖² - 2 μ re ⟪A x, x⟫ + μ² ‖x‖² > ‖A x‖²`. Hence the quadratic form of `T + W` lies
between those of `(1 - b) T` and `(1 + b) T`, and by the min-max principle, if `b ≤ 1`, the
decreasingly sorted eigenvalues satisfy `|λₖ(T + W) - λₖ(T)| ≤ b λₖ(T)`. The comparison is index by
index, so it controls multiplicities as well as the set of eigenvalues.

The main results allow in addition a scalar shift `c` and an error `δ`: they concern a symmetric
operator `H` with `‖H x - (T x + W x + c x)‖ ≤ δ ‖x‖` for every `x`.

## Main results

* `LinearMap.IsSymmetric.comp_self_le_smul_comp_self_iff`: `W² ≤ b² T²` if and only if
  `‖W x‖ ≤ b ‖T x‖` for every `x`.
* `LinearMap.IsPositive.le_of_norm_apply_le`: if `‖W x‖ ≤ ‖A x‖` for every `x`, then `W ≤ A`.
* `LinearMap.IsPositive.abs_re_inner_apply_self_le`: `|re ⟪W x, x⟫| ≤ b re ⟪T x, x⟫`.
* `LinearMap.ker_add_eq_ker_of_norm_apply_le`: if `b < 1`, then `ker (T + W) = ker T`.
* `LinearMap.IsSymmetric.exists_hasEigenvalue_norm_sub_le`: if `‖T x - z x‖ ≤ b ‖T x‖` with
  `x ≠ 0`, then `T` has an eigenvalue `λ` with `|λ - z| ≤ b |λ|`. Here `T` is only symmetric.
* `LinearMap.IsSymmetric.exists_hasEigenvalue_norm_sub_le_of_hasEigenvalue_add` and
  `LinearMap.IsSymmetric.exists_hasEigenvalue_abs_sub_le`: the resulting inclusions for the
  eigenvalues of `T + W` and of `H`.
* `LinearMap.IsPositive.abs_eigenvalues_sub_le_of_norm_apply_le`: if `b ≤ 1`, the sorted eigenvalues
  satisfy `|λₖ(H) - c - λₖ(T)| ≤ b λₖ(T) + δ`.
* `LinearMap.IsPositive.exists_hasEigenvalue_mem_Icc`: every eigenvalue of `H` lies in
  `[c + (1 - b) λ - δ, c + (1 + b) λ + δ]` for some eigenvalue `λ` of `T`.
* `LinearMap.IsPositive.finrank_pointSpectralSubspace_Icc_eq`: if `b ≤ 1`, a band of eigenvalues of
  `T` separated from the others by more than the errors contains as many eigenvalues as the
  corresponding band of `H`, counted with multiplicity.
* `LinearMap.IsPositive.finrank_pointSpectralSubspace_Icc_eq_finrank_ker` and
  `LinearMap.IsPositive.abs_sub_le_or_le_of_hasEigenvalue`: if `b ≤ 1`, the nonzero eigenvalues
  of `T` are at least `γ` and `2 δ < (1 - b) γ`, then exactly `dim ker T` eigenvalues of `H` lie in
  `[c - δ, c + δ]`, and the others are at least `c + (1 - b) γ - δ`.

## References

* S. Bravyi, M. B. Hastings and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), (3.1) and Lemma 3.1,
  p. 12.
* T. Kato, *Notes on some inequalities for linear operators*, Math. Ann. 125 (1952), 208–212, for
  the passage from `‖W x‖ ≤ ‖A x‖` to the quadratic forms.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Theorem 4.2.6, for the min-max
  principle.
-/

public section

open Module (finrank)
open Module.End (HasEigenvalue)
open scoped InnerProductSpace

namespace LinearMap

/-! ### Kernels -/

section Kernel

variable {R E F G : Type*} [Ring R] [AddCommGroup E] [Module R E]
  [NormedAddCommGroup F] [Module R F] [NormedAddCommGroup G] [Module R G] {b : ℝ}

/-- If `‖W x‖ ≤ b ‖T x‖` for every `x`, then `W` vanishes on the kernel of `T`. -/
theorem ker_le_ker_of_norm_apply_le {T : E →ₗ[R] F} {W : E →ₗ[R] G}
    (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖) : ker T ≤ ker W := by
  intro x hx
  rw [mem_ker] at hx ⊢
  simpa [hx] using h x

/-- A relatively bounded perturbation with constant `b < 1` does not change the kernel. The bound
`b < 1` is needed, since `W = -T` satisfies the hypothesis with `b = 1`. -/
theorem ker_add_eq_ker_of_norm_apply_le {T W : E →ₗ[R] F} (hb : b < 1)
    (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖) : ker (T + W) = ker T := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [mem_ker, LinearMap.add_apply] at hx
    have hnorm : ‖T x‖ = ‖W x‖ := by rw [eq_neg_of_add_eq_zero_left hx, norm_neg]
    rw [mem_ker, ← norm_eq_zero]
    nlinarith [norm_nonneg (T x), h x]
  · rw [mem_ker, LinearMap.add_apply, mem_ker.1 hx,
      mem_ker.1 (ker_le_ker_of_norm_apply_le h hx), add_zero]

end Kernel

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A T W H : E →ₗ[𝕜] E} {b : ℝ}

/-! ### Comparison of quadratic forms -/

/-- For symmetric operators, the relative bound `‖W x‖ ≤ b ‖T x‖` for every `x` is the operator
inequality `W² ≤ b² T²`. -/
theorem IsSymmetric.comp_self_le_smul_comp_self_iff (hT : T.IsSymmetric) (hW : W.IsSymmetric)
    (hb : 0 ≤ b) :
    W ∘ₗ W ≤ ((b ^ 2 : ℝ) : 𝕜) • (T ∘ₗ T) ↔ ∀ x, ‖W x‖ ≤ b * ‖T x‖ := by
  have hsq {S : E →ₗ[𝕜] E} (hS : S.IsSymmetric) : (S ∘ₗ S).IsSymmetric := fun x y ↦ by
    simp only [comp_apply, hS (S x) y, hS x (S y)]
  have hform {S : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (x : E) :
      RCLike.re ⟪S (S x), x⟫_𝕜 = ‖S x‖ ^ 2 := by
    rw [hS (S x) x, inner_self_eq_norm_sq]
  rw [le_def, IsPositive,
    and_iff_right (((hsq hT).smul (RCLike.conj_ofReal _)).sub (hsq hW))]
  refine forall_congr' fun x ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, comp_apply, inner_sub_left, map_sub,
    inner_smul_real_left, RCLike.smul_re, hform hT, hform hW, sub_nonneg, ← mul_pow]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero

variable [FiniteDimensional 𝕜 E]

/-- If `A` is positive, `W` is symmetric and `‖W x‖ ≤ ‖A x‖` for every `x`, then `W ≤ A`. In other
words `W² ≤ A²` implies `W ≤ A`. -/
theorem IsPositive.le_of_norm_apply_le (hA : A.IsPositive) (hW : W.IsSymmetric)
    (h : ∀ x, ‖W x‖ ≤ ‖A x‖) : W ≤ A := by
  have hAW := hA.isSymmetric.sub hW
  refine ⟨hAW, fun x ↦ ?_⟩
  rw [hAW.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (not_lt.1 fun hμ ↦ ?_) (sq_nonneg _)
  -- An eigenvector `e` of `A - W` for a negative eigenvalue `μ` satisfies `W e = A e - μ e`,
  -- so `‖W e‖² = ‖A e‖² - 2 μ re ⟪A e, e⟫ + μ² > ‖A e‖²`.
  set e := hAW.eigenvectorBasis rfl i
  set μ := hAW.eigenvalues rfl i
  have he : A e - W e = (μ : 𝕜) • e := hAW.apply_eigenvectorBasis rfl i
  have hWe : ‖W e‖ ^ 2 = ‖A e‖ ^ 2 - 2 * (μ * RCLike.re ⟪A e, e⟫_𝕜) + μ ^ 2 := by
    have hWe' : W e = A e - (μ : 𝕜) • e := by rw [← he, sub_sub_cancel]
    have hnorm : ‖(μ : 𝕜) • e‖ ^ 2 = μ ^ 2 := by
      rw [norm_smul, (hAW.eigenvectorBasis rfl).norm_eq_one, mul_one, RCLike.norm_ofReal, sq_abs]
    rw [hWe', @norm_sub_sq 𝕜, hnorm, inner_smul_real_right, RCLike.smul_re]
  have hle := pow_le_pow_left₀ (norm_nonneg _) (h e) 2
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hμ.le (neg_nonpos.2 (hA.re_inner_nonneg_left e)),
    pow_pos (neg_pos.2 hμ) 2]

/-- A symmetric operator `W` with `‖W x‖ ≤ b ‖T x‖` for a positive operator `T` satisfies
`|re ⟪W x, x⟫| ≤ b re ⟪T x, x⟫`. -/
theorem IsPositive.abs_re_inner_apply_self_le (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hb : 0 ≤ b) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖) (x : E) :
    |RCLike.re ⟪W x, x⟫_𝕜| ≤ b * RCLike.re ⟪T x, x⟫_𝕜 := by
  have hbT : ((b : 𝕜) • T).IsPositive := hT.smul_of_nonneg (by simpa using hb)
  have hnorm (x : E) : ‖((b : 𝕜) • T) x‖ = b * ‖T x‖ := by
    rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hb]
  have h₁ := (hbT.le_of_norm_apply_le hW fun x ↦ (h x).trans_eq (hnorm x).symm).2 x
  have h₂ := (hbT.le_of_norm_apply_le hW.neg fun x ↦ by
    simpa only [LinearMap.neg_apply, norm_neg, hnorm] using h x).2 x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, inner_sub_left,
    inner_neg_left, map_sub, map_neg, inner_smul_real_left, RCLike.smul_re] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A relatively bounded symmetric perturbation of a positive operator with constant `b ≤ 1` is
positive. -/
theorem IsPositive.add_of_norm_apply_le (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖) : (T + W).IsPositive := by
  refine ⟨hT.isSymmetric.add hW, fun x ↦ ?_⟩
  rw [LinearMap.add_apply, inner_add_left, map_add]
  nlinarith [(abs_le.1 (hT.abs_re_inner_apply_self_le hW hb h x)).1, hT.re_inner_nonneg_left x]

/-! ### Eigenvalues -/

/-- **Relative residual bound.** Let `T` be a symmetric operator and `x ≠ 0` a vector whose
residual at a scalar `z` is small relative to `T x`, that is `‖T x - z x‖ ≤ b ‖T x‖`. Then some
eigenvalue `λ` of `T` satisfies `|λ - z| ≤ b |λ|`. -/
theorem IsSymmetric.exists_hasEigenvalue_norm_sub_le (hT : T.IsSymmetric) (hb : 0 ≤ b) {z : 𝕜}
    {x : E} (hx : x ≠ 0) (h : ‖T x - z • x‖ ≤ b * ‖T x‖) :
    ∃ μ : ℝ, HasEigenvalue T (μ : 𝕜) ∧ ‖(μ : 𝕜) - z‖ ≤ b * |μ| := by
  by_contra! hcon
  set w := hT.eigenvectorBasis rfl
  set μ := hT.eigenvalues rfl
  have hTw (i) : T (w i) = (μ i : 𝕜) • w i := hT.apply_eigenvectorBasis rfl i
  -- Compare the coordinates of `T x - z x` and `b T x` in an orthonormal eigenbasis.
  have hlt (i) : b ^ 2 * ‖(μ i : 𝕜)‖ ^ 2 < ‖(μ i : 𝕜) - z‖ ^ 2 := by
    rw [← mul_pow, RCLike.norm_ofReal]
    exact pow_lt_pow_left₀ (hcon (μ i) (hT.hasEigenvalue_eigenvalues rfl i)) (by positivity)
      two_ne_zero
  obtain ⟨j, hj⟩ : ∃ j, w.repr x j ≠ 0 := by
    by_contra! hzero
    exact hx (w.repr.map_eq_zero_iff.1 (PiLp.ext hzero))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hres : ‖T x - z • x‖ ^ 2 = ∑ i, ‖(μ i : 𝕜) - z‖ ^ 2 * ‖w.repr x i‖ ^ 2 :=
    (T - z • id).sq_norm_apply_eq_sum_of_eigenbasis w (fun i ↦ by simp [hTw, sub_smul]) x
  rw [mul_pow, hres, T.sq_norm_apply_eq_sum_of_eigenbasis w hTw, Finset.mul_sum] at hsq
  refine hsq.not_gt (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlt i).le (sq_nonneg _)
  · rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (hlt j) (by positivity)

/-- **Eigenvalues of a relatively bounded perturbation.** If `T` is symmetric and
`‖W x‖ ≤ b ‖T x‖` for every `x`, then for every eigenvalue `z` of `T + W` some eigenvalue `λ` of
`T` satisfies `|λ - z| ≤ b |λ|`. The perturbation `W` need not be symmetric. -/
theorem IsSymmetric.exists_hasEigenvalue_norm_sub_le_of_hasEigenvalue_add
    (hT : T.IsSymmetric) (hb : 0 ≤ b) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖) {z : 𝕜}
    (hz : HasEigenvalue (T + W) z) :
    ∃ μ : ℝ, HasEigenvalue T (μ : 𝕜) ∧ ‖(μ : 𝕜) - z‖ ≤ b * |μ| := by
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  refine hT.exists_hasEigenvalue_norm_sub_le hb hx.2 ?_
  rw [← hx.apply_eq_smul, LinearMap.add_apply, sub_add_cancel_left, norm_neg]
  exact h x

section Shift

variable {n : ℕ} {c δ : ℝ}

/-- The quadratic form of an operator within `δ` of `T + W + c`, with `W` bounded relative to `T`,
lies between those of `(1 - b) T + c - δ` and `(1 + b) T + c + δ`. -/
private theorem IsPositive.re_inner_apply_self_bounds (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hb : 0 ≤ b) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖)
    (hR : ∀ x, ‖H x - (T x + W x + (c : 𝕜) • x)‖ ≤ δ * ‖x‖) {x : E} (hx : ‖x‖ = 1) :
    (1 - b) * RCLike.re ⟪T x, x⟫_𝕜 + c - δ ≤ RCLike.re ⟪H x, x⟫_𝕜 ∧
      RCLike.re ⟪H x, x⟫_𝕜 ≤ (1 + b) * RCLike.re ⟪T x, x⟫_𝕜 + c + δ := by
  have hWx := abs_le.1 (hT.abs_re_inner_apply_self_le hW hb h x)
  have hRx : |RCLike.re ⟪H x - (T x + W x + (c : 𝕜) • x), x⟫_𝕜| ≤ δ := by
    refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    simpa [hx] using hR x
  rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_real_left, map_sub, map_add,
    map_add, RCLike.smul_re, inner_self_eq_norm_sq, hx] at hRx
  have hRx' := abs_le.1 hRx
  constructor <;> linarith [hWx.1, hWx.2, hRx'.1, hRx'.2]

/-- **Sorted eigenvalues of a relatively bounded perturbation.** Let `T` be positive, `W`
symmetric with `‖W x‖ ≤ b ‖T x‖` for every `x`, where `0 ≤ b ≤ 1`, and `H` a symmetric operator
with `‖H x - (T x + W x + c x)‖ ≤ δ ‖x‖`. Then the decreasingly sorted eigenvalues satisfy
`|λₖ(H) - c - λₖ(T)| ≤ b λₖ(T) + δ`. -/
theorem IsPositive.abs_eigenvalues_sub_le_of_norm_apply_le (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hH : H.IsSymmetric) (hb : 0 ≤ b) (hb1 : b ≤ 1) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖)
    (hR : ∀ x, ‖H x - (T x + W x + (c : 𝕜) • x)‖ ≤ δ * ‖x‖) (hn : finrank 𝕜 E = n)
    (k : Fin n) :
    |hH.eigenvalues hn k - c - hT.isSymmetric.eigenvalues hn k| ≤
      b * hT.isSymmetric.eigenvalues hn k + δ := by
  refine abs_le.2 ⟨?_, ?_⟩
  · obtain ⟨V, hV, hVT⟩ :=
      hT.isSymmetric.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k
    obtain ⟨x, hxV, hx, hxH⟩ := hH.exists_unit_vector_re_inner_le_eigenvalue hn k V hV
    have hle := (hT.re_inner_apply_self_bounds hW hb h hR hx).1
    nlinarith [mul_le_mul_of_nonneg_left (hVT x hxV hx) (sub_nonneg.2 hb1)]
  · obtain ⟨V, hV, hVH⟩ := hH.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k
    obtain ⟨x, hxV, hx, hxT⟩ :=
      hT.isSymmetric.exists_unit_vector_re_inner_le_eigenvalue hn k V hV
    have hle := (hT.re_inner_apply_self_bounds hW hb h hR hx).2
    nlinarith [hVH x hxV hx, mul_le_mul_of_nonneg_left hxT (add_nonneg zero_le_one hb)]

/-- **Eigenvalues of a relatively bounded perturbation, with shift and error.** Let `T`, `W` and `H`
be symmetric with `‖W x‖ ≤ b ‖T x‖` and `‖H x - (T x + W x + c x)‖ ≤ δ ‖x‖` for every `x`. Then for
every eigenvalue `ν` of `H` some eigenvalue `λ` of `T` satisfies `|ν - c - λ| ≤ b |λ| + δ`. -/
theorem IsSymmetric.exists_hasEigenvalue_abs_sub_le (hT : T.IsSymmetric) (hW : W.IsSymmetric)
    (hH : H.IsSymmetric) (hb : 0 ≤ b) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖)
    (hR : ∀ x, ‖H x - (T x + W x + (c : 𝕜) • x)‖ ≤ δ * ‖x‖) {ν : ℝ}
    (hν : HasEigenvalue H (ν : 𝕜)) :
    ∃ μ : ℝ, HasEigenvalue T (μ : 𝕜) ∧ |ν - c - μ| ≤ b * |μ| + δ := by
  -- By Weyl's inequality some eigenvalue `ν'` of `S = T + W + c` is within `δ` of `ν`.
  have hS : (T + W + (c : 𝕜) • id).IsSymmetric :=
    (hT.add hW).add (IsSymmetric.id.smul (RCLike.conj_ofReal c))
  obtain ⟨k, hk⟩ := hH.exists_eigenvalues_eq rfl hν
  have hweyl := hH.abs_eigenvalue_sub_eigenvalue_le hS rfl hR k
  rw [RCLike.ofReal_inj.1 hk] at hweyl
  obtain ⟨x, hx⟩ := (hS.hasEigenvalue_eigenvalues rfl k).exists_hasEigenvector
  set ν' := hS.eigenvalues rfl k
  have hTx : T x - ((ν' - c : ℝ) : 𝕜) • x = -W x := by
    have hSx : T x + W x + (c : 𝕜) • x = (ν' : 𝕜) • x := hx.apply_eq_smul
    rw [RCLike.ofReal_sub, sub_smul, ← hSx]
    abel
  obtain ⟨μ, hμ, hle⟩ := hT.exists_hasEigenvalue_norm_sub_le hb hx.2
    ((congrArg norm hTx).trans_le ((norm_neg _).trans_le (h x)))
  rw [← RCLike.ofReal_sub, RCLike.norm_ofReal, abs_le] at hle
  rw [abs_le] at hweyl
  exact ⟨μ, hμ, abs_le.2 ⟨by linarith [hle.2, hweyl.1], by linarith [hle.1, hweyl.2]⟩⟩

/-- **Spectral inclusion for a relatively bounded perturbation, with shift and error.** Let `T` be
positive and `W`, `H` symmetric with `‖W x‖ ≤ b ‖T x‖` and `‖H x - (T x + W x + c x)‖ ≤ δ ‖x‖` for
every `x`. Then every eigenvalue of `H` lies in the interval
`[c + (1 - b) λ - δ, c + (1 + b) λ + δ]` for some eigenvalue `λ` of `T`. -/
theorem IsPositive.exists_hasEigenvalue_mem_Icc (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hH : H.IsSymmetric) (hb : 0 ≤ b) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖)
    (hR : ∀ x, ‖H x - (T x + W x + (c : 𝕜) • x)‖ ≤ δ * ‖x‖) {ν : ℝ}
    (hν : HasEigenvalue H (ν : 𝕜)) :
    ∃ μ : ℝ, HasEigenvalue T (μ : 𝕜) ∧
      ν ∈ Set.Icc (c + (1 - b) * μ - δ) (c + (1 + b) * μ + δ) := by
  obtain ⟨μ, hμ, hle⟩ := hT.isSymmetric.exists_hasEigenvalue_abs_sub_le hW hH hb h hR hν
  rw [abs_of_nonneg (eigenvalue_nonneg_of_nonneg hμ hT.re_inner_nonneg_right), abs_le] at hle
  exact ⟨μ, hμ, by linarith [hle.1], by linarith [hle.2]⟩

/-! ### Separated bands -/

/-- **Separated bands, index by index.** Let `T`, `W` and `H` be as in
`LinearMap.IsPositive.abs_eigenvalues_sub_le_of_norm_apply_le`, with `0 ≤ b ≤ 1`. Suppose that the
eigenvalues of `T` below `p` are at most `o`, those above `q` are at least `r`, and that the gaps
are larger than the errors: `(1 + b) o + δ < (1 - b) p - δ` and `(1 + b) q + δ < (1 - b) r - δ`.
Then the `k`-th sorted eigenvalue of `H` lies in the band `[c + (1 - b) p - δ, c + (1 + b) q + δ]`
exactly when that of `T` lies in `[p, q]`. -/
theorem IsPositive.eigenvalues_mem_Icc_iff (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hH : H.IsSymmetric) (hb : 0 ≤ b) (hb1 : b ≤ 1) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖)
    (hR : ∀ x, ‖H x - (T x + W x + (c : 𝕜) • x)‖ ≤ δ * ‖x‖) {o p q r : ℝ}
    (hlow : ∀ μ : ℝ, HasEigenvalue T (μ : 𝕜) → μ < p → μ ≤ o)
    (hhigh : ∀ μ : ℝ, HasEigenvalue T (μ : 𝕜) → q < μ → r ≤ μ)
    (hop : (1 + b) * o + δ < (1 - b) * p - δ) (hqr : (1 + b) * q + δ < (1 - b) * r - δ)
    (hn : finrank 𝕜 E = n) (k : Fin n) :
    hH.eigenvalues hn k ∈ Set.Icc (c + (1 - b) * p - δ) (c + (1 + b) * q + δ) ↔
      hT.isSymmetric.eigenvalues hn k ∈ Set.Icc p q := by
  have hle := abs_le.1 (hT.abs_eigenvalues_sub_le_of_norm_apply_le hW hH hb hb1 h hR hn k)
  have hk := hT.isSymmetric.hasEigenvalue_eigenvalues hn k
  set μ := hT.isSymmetric.eigenvalues hn k
  have hb' : 0 ≤ 1 - b := sub_nonneg.2 hb1
  have hb'' : 0 ≤ 1 + b := add_nonneg zero_le_one hb
  refine ⟨fun hν ↦ ⟨not_lt.1 fun hμ ↦ ?_, not_lt.1 fun hμ ↦ ?_⟩, fun hμ ↦ ⟨?_, ?_⟩⟩
  · nlinarith [mul_le_mul_of_nonneg_left (hlow μ hk hμ) hb'', hν.1, hle.2]
  · nlinarith [mul_le_mul_of_nonneg_left (hhigh μ hk hμ) hb', hν.2, hle.1]
  · nlinarith [mul_le_mul_of_nonneg_left hμ.1 hb', hle.1]
  · nlinarith [mul_le_mul_of_nonneg_left hμ.2 hb'', hle.2]

/-- **Separated bands keep their multiplicity.** Under the hypotheses of
`LinearMap.IsPositive.eigenvalues_mem_Icc_iff`, in particular `b ≤ 1`, the eigenvalues of `H` in the
band `[c + (1 - b) p - δ, c + (1 + b) q + δ]` are as many as those of `T` in `[p, q]`, counted with
multiplicity. -/
theorem IsPositive.finrank_pointSpectralSubspace_Icc_eq (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hH : H.IsSymmetric) (hb : 0 ≤ b) (hb1 : b ≤ 1) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖)
    (hR : ∀ x, ‖H x - (T x + W x + (c : 𝕜) • x)‖ ≤ δ * ‖x‖) {o p q r : ℝ}
    (hlow : ∀ μ : ℝ, HasEigenvalue T (μ : 𝕜) → μ < p → μ ≤ o)
    (hhigh : ∀ μ : ℝ, HasEigenvalue T (μ : 𝕜) → q < μ → r ≤ μ)
    (hop : (1 + b) * o + δ < (1 - b) * p - δ) (hqr : (1 + b) * q + δ < (1 - b) * r - δ) :
    finrank 𝕜 (Module.End.pointSpectralSubspace H
        (Set.Icc (c + (1 - b) * p - δ) (c + (1 + b) * q + δ))) =
      finrank 𝕜 (Module.End.pointSpectralSubspace T (Set.Icc p q)) := by
  rw [hH.finrank_pointSpectralSubspace rfl, hT.isSymmetric.finrank_pointSpectralSubspace rfl]
  simp only [hT.eigenvalues_mem_Icc_iff hW hH hb hb1 h hR hlow hhigh hop hqr]

/-- **The perturbed spectrum outside a separated band.** Let `T`, `W` and `H` be as in
`LinearMap.IsPositive.abs_eigenvalues_sub_le_of_norm_apply_le`, with `0 ≤ b ≤ 1`. If the eigenvalues
of `T` below `p` are at most `o` and those above `q` are at least `r`, then an eigenvalue of `H` is
at most `c + (1 + b) o + δ`, or lies in the band `[c + (1 - b) p - δ, c + (1 + b) q + δ]`, or is at
least `c + (1 - b) r - δ`. -/
theorem IsPositive.le_or_mem_Icc_or_le_of_hasEigenvalue (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hH : H.IsSymmetric) (hb : 0 ≤ b) (hb1 : b ≤ 1) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖)
    (hR : ∀ x, ‖H x - (T x + W x + (c : 𝕜) • x)‖ ≤ δ * ‖x‖) {o p q r : ℝ}
    (hlow : ∀ μ : ℝ, HasEigenvalue T (μ : 𝕜) → μ < p → μ ≤ o)
    (hhigh : ∀ μ : ℝ, HasEigenvalue T (μ : 𝕜) → q < μ → r ≤ μ) {ν : ℝ}
    (hν : HasEigenvalue H (ν : 𝕜)) :
    ν ≤ c + (1 + b) * o + δ ∨ ν ∈ Set.Icc (c + (1 - b) * p - δ) (c + (1 + b) * q + δ) ∨
      c + (1 - b) * r - δ ≤ ν := by
  obtain ⟨μ, hμ, hνμ⟩ := hT.exists_hasEigenvalue_mem_Icc hW hH hb h hR hν
  have hb' : 0 ≤ 1 - b := sub_nonneg.2 hb1
  have hb'' : 0 ≤ 1 + b := add_nonneg zero_le_one hb
  rcases lt_or_ge μ p with hp | hp
  · exact .inl (by linarith [mul_le_mul_of_nonneg_left (hlow μ hμ hp) hb'', hνμ.2])
  rcases lt_or_ge q μ with hq | hq
  · exact .inr (.inr (by linarith [mul_le_mul_of_nonneg_left (hhigh μ hμ hq) hb', hνμ.1]))
  · exact .inr (.inl ⟨by linarith [mul_le_mul_of_nonneg_left hp hb', hνμ.1],
      by linarith [mul_le_mul_of_nonneg_left hq hb'', hνμ.2]⟩)

/-! ### The band at the bottom of the spectrum -/

/-- **The low-lying eigenvalues, index by index.** Let `T`, `W` and `H` be as in
`LinearMap.IsPositive.abs_eigenvalues_sub_le_of_norm_apply_le`, with `0 ≤ b ≤ 1`. If the nonzero
eigenvalues of `T` are at least `γ` and `2 δ < (1 - b) γ`, then the `k`-th sorted eigenvalue of `H`
is within `δ` of `c` exactly when that of `T` is zero. -/
theorem IsPositive.abs_eigenvalues_sub_le_iff (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hH : H.IsSymmetric) (hb : 0 ≤ b) (hb1 : b ≤ 1) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖)
    (hR : ∀ x, ‖H x - (T x + W x + (c : 𝕜) • x)‖ ≤ δ * ‖x‖) {γ : ℝ}
    (hγ : ∀ μ : ℝ, HasEigenvalue T (μ : 𝕜) → μ ≠ 0 → γ ≤ μ) (hδ : 2 * δ < (1 - b) * γ)
    (hn : finrank 𝕜 E = n) (k : Fin n) :
    |hH.eigenvalues hn k - c| ≤ δ ↔ hT.isSymmetric.eigenvalues hn k = 0 := by
  have hle := abs_le.1 (hT.abs_eigenvalues_sub_le_of_norm_apply_le hW hH hb hb1 h hR hn k)
  refine ⟨fun hν ↦ by_contra fun hμ ↦ ?_, fun hμ ↦ abs_le.2 ?_⟩
  · have hγk := hγ _ (hT.isSymmetric.hasEigenvalue_eigenvalues hn k) hμ
    nlinarith [mul_le_mul_of_nonneg_left hγk (sub_nonneg.2 hb1), hle.1, (abs_le.1 hν).2]
  · rw [hμ] at hle
    exact ⟨by linarith [hle.1], by linarith [hle.2]⟩

/-- **The low-lying eigenvalues keep the multiplicity of the kernel.** Let `T`, `W` and `H` be as in
`LinearMap.IsPositive.abs_eigenvalues_sub_le_of_norm_apply_le`, with `0 ≤ b ≤ 1`. If the nonzero
eigenvalues of `T` are at least `γ` and `2 δ < (1 - b) γ`, then exactly `dim ker T` eigenvalues of
`H`, counted with multiplicity, lie in `[c - δ, c + δ]`. -/
theorem IsPositive.finrank_pointSpectralSubspace_Icc_eq_finrank_ker (hT : T.IsPositive)
    (hW : W.IsSymmetric) (hH : H.IsSymmetric) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖)
    (hR : ∀ x, ‖H x - (T x + W x + (c : 𝕜) • x)‖ ≤ δ * ‖x‖) {γ : ℝ}
    (hγ : ∀ μ : ℝ, HasEigenvalue T (μ : 𝕜) → μ ≠ 0 → γ ≤ μ) (hδ : 2 * δ < (1 - b) * γ) :
    finrank 𝕜 (Module.End.pointSpectralSubspace H (Set.Icc (c - δ) (c + δ))) =
      finrank 𝕜 (ker T) := by
  rw [hH.finrank_pointSpectralSubspace rfl, ← Module.End.eigenspace_zero, ← RCLike.ofReal_zero,
    ← Module.End.pointSpectralSubspace_singleton, hT.isSymmetric.finrank_pointSpectralSubspace rfl]
  have hIcc (ν : ℝ) : ν ∈ Set.Icc (c - δ) (c + δ) ↔ |ν - c| ≤ δ := by
    rw [abs_sub_comm, Set.mem_Icc_iff_abs_le]
  simp only [hIcc, Set.mem_singleton_iff, hT.abs_eigenvalues_sub_le_iff hW hH hb hb1 h hR hγ hδ]

/-- **The gap above the low-lying eigenvalues.** Let `T`, `W` and `H` be as in
`LinearMap.IsPositive.abs_eigenvalues_sub_le_of_norm_apply_le`, with `0 ≤ b ≤ 1`. If the nonzero
eigenvalues of `T` are at least `γ`, then every eigenvalue of `H` is within `δ` of `c` or is at
least `c + (1 - b) γ - δ`. -/
theorem IsPositive.abs_sub_le_or_le_of_hasEigenvalue (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hH : H.IsSymmetric) (hb : 0 ≤ b) (hb1 : b ≤ 1) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖)
    (hR : ∀ x, ‖H x - (T x + W x + (c : 𝕜) • x)‖ ≤ δ * ‖x‖) {γ : ℝ}
    (hγ : ∀ μ : ℝ, HasEigenvalue T (μ : 𝕜) → μ ≠ 0 → γ ≤ μ) {ν : ℝ}
    (hν : HasEigenvalue H (ν : 𝕜)) : |ν - c| ≤ δ ∨ c + (1 - b) * γ - δ ≤ ν := by
  obtain ⟨μ, hμ, hνμ⟩ := hT.exists_hasEigenvalue_mem_Icc hW hH hb h hR hν
  rcases eq_or_ne μ 0 with rfl | hμ0
  · exact .inl (abs_le.2 ⟨by linarith [hνμ.1], by linarith [hνμ.2]⟩)
  · exact .inr (by linarith [mul_le_mul_of_nonneg_left (hγ μ hμ hμ0) (sub_nonneg.2 hb1), hνμ.1])

end Shift

end LinearMap
