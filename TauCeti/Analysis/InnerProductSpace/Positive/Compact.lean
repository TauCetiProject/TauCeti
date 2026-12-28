/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Positive operators dominated by a compact operator

Let `C` be a compact operator on a real or complex inner product space and let `D i` be a family
of positive operators with `0 ≤ D i ≤ C` in the Loewner order. If the quadratic forms
`re ⟪D i x, x⟫` tend to `0` for every `x`, then they tend to `0` uniformly on the closed unit
ball (`ContinuousLinearMap.tendstoUniformlyOn_re_inner_of_nonneg_of_le`), and the operators
themselves tend to `0` in operator norm
(`ContinuousLinearMap.tendsto_norm_of_nonneg_of_le`). No completeness is assumed.

The first statement compares `x` with a point `x'` of a finite net of the unit ball for the
seminorm `‖C ·‖`: the quadratic form of `D i` is at most `re ⟪C h, h⟫ ≤ ‖C h‖ ‖h‖` on
`h = x - x'`, and the parallelogram law bounds the form at `x` by twice its values at `x'` and
at `h`. The second follows from `‖D x‖² ≤ ‖C‖ re ⟪D x, x⟫`
(`ContinuousLinearMap.norm_apply_sq_le_of_nonneg_of_le`).

The norm of a nonzero compact positive operator on a complete space is an eigenvalue
(`ContinuousLinearMap.IsPositive.hasEigenvalue_norm_of_isCompactOperator`). Hence a compact positive
operator `T` with `re ⟪T x, x⟫ < c ‖x‖ ^ 2` for every nonzero `x` satisfies `‖T‖ < c`
(`ContinuousLinearMap.IsPositive.norm_lt_of_isCompactOperator`).

The convergence statement is the operator-theoretic core of the fact that pointwise convergence of
Galerkin solution operators of a symmetric coercive problem implies their norm convergence.

## Main results

* `ContinuousLinearMap.tendstoUniformlyOn_re_inner_of_nonneg_of_le`: uniform convergence of the
  quadratic forms on the closed unit ball.
* `ContinuousLinearMap.tendsto_norm_of_nonneg_of_le`: convergence in operator norm.
* `ContinuousLinearMap.IsPositive.hasEigenvalue_norm_of_isCompactOperator`: the norm of a nonzero
  compact positive operator is an eigenvalue.
* `ContinuousLinearMap.IsPositive.norm_lt_of_isCompactOperator`: for a compact positive operator, a
  strict pointwise bound on the quadratic form gives a strict bound on the norm.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Proposition 7.6, pp. 50–51.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Let `C` be a compact operator and `0 ≤ D i ≤ C` in the Loewner order. If the quadratic forms
`re ⟪D i x, x⟫` tend to `0` along `l` for every `x`, they tend to `0` uniformly on the closed unit
ball. -/
theorem tendstoUniformlyOn_re_inner_of_nonneg_of_le {l : Filter ι} {D : ι → E →L[𝕜] E}
    {C : E →L[𝕜] E} (hC : IsCompactOperator C) (hD : ∀ i, 0 ≤ D i) (hDC : ∀ i, D i ≤ C)
    (hlim : ∀ x, Tendsto (fun i ↦ RCLike.re ⟪D i x, x⟫_𝕜) l (𝓝 0)) :
    TendstoUniformlyOn (fun i x ↦ RCLike.re ⟪D i x, x⟫_𝕜) 0 l (closedBall 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hnet : TotallyBounded (C '' closedBall 0 1) :=
    (hC.isCompact_closure_image_closedBall (f := C.toLinearMap) 1).totallyBounded.subset
      subset_closure
  obtain ⟨t, hts, htfin, hcover⟩ := finite_approx_of_totallyBounded hnet (ε / 8) (by positivity)
  choose! g hg using fun y (hy : y ∈ t) ↦ hts hy
  have hev : ∀ᶠ i in l, ∀ y ∈ t, RCLike.re ⟪D i (g y), g y⟫_𝕜 < ε / 4 :=
    (eventually_all_finite htfin).2 fun y _ ↦ (hlim (g y)).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev] with i hi x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem C hx))
  obtain ⟨hgy, hCgy⟩ := hg y hy
  set h := x - g y
  have hhnorm : ‖h‖ ≤ 2 := by
    rw [mem_closedBall_zero_iff] at hx hgy
    linarith [norm_sub_le x (g y)]
  have hCh : ‖C h‖ < ε / 8 := by
    rw [map_sub, hCgy, ← dist_eq_norm]
    exact hxy
  -- The quadratic form of `D i` at `h` is controlled by that of `C`.
  have hDh : RCLike.re ⟪D i h, h⟫_𝕜 ≤ ε / 4 := by
    have h1 := (le_def.mp (hDC i)).re_inner_nonneg_left h
    simp only [sub_apply, inner_sub_left, map_sub, sub_nonneg] at h1
    have h2 := re_inner_le_norm (𝕜 := 𝕜) (C h) h
    nlinarith [norm_nonneg (C h), norm_nonneg h]
  -- The parallelogram law for the positive form of `D i`.
  have hpar := (nonneg_iff_isPositive.mp (hD i)).re_inner_nonneg_left (g y - h)
  have hx' : x = g y + h := by simp [h]
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs,
    abs_of_nonneg ((nonneg_iff_isPositive.mp (hD i)).re_inner_nonneg_left x), hx']
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] at hpar ⊢
  linarith [hi y hy]

/-- Let `C` be a compact operator and `0 ≤ D i ≤ C` in the Loewner order. If the quadratic forms
`re ⟪D i x, x⟫` tend to `0` along `l` for every `x`, then `‖D i‖ → 0`. -/
theorem tendsto_norm_of_nonneg_of_le {l : Filter ι} {D : ι → E →L[𝕜] E} {C : E →L[𝕜] E}
    (hC : IsCompactOperator C) (hD : ∀ i, 0 ≤ D i) (hDC : ∀ i, D i ≤ C)
    (hlim : ∀ x, Tendsto (fun i ↦ RCLike.re ⟪D i x, x⟫_𝕜) l (𝓝 0)) :
    Tendsto (fun i ↦ ‖D i‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_re_inner_of_nonneg_of_le hC hD hDC hlim) (ε ^ 2 / (4 * (‖C‖ + 1)))
    (by positivity)
  filter_upwards [hunif] with i hi
  rw [dist_zero_right, norm_norm]
  refine (opNorm_le_of_unit_norm (half_pos hε).le fun x hx ↦ ?_).trans_lt (half_lt_self hε)
  have hq := hi x (by simp [hx])
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hq
  have hsq := norm_apply_sq_le_of_nonneg_of_le (hD i) (hDC i) x
  have hle : ‖C‖ * RCLike.re ⟪D i x, x⟫_𝕜 ≤ (ε / 2) ^ 2 := by
    have hq' := (le_abs_self _).trans hq.le
    calc ‖C‖ * RCLike.re ⟪D i x, x⟫_𝕜 ≤ (‖C‖ + 1) * (ε ^ 2 / (4 * (‖C‖ + 1))) := by
          gcongr
          · exact (nonneg_iff_isPositive.mp (hD i)).re_inner_nonneg_left x
          · linarith
      _ = (ε / 2) ^ 2 := by field_simp; ring
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (half_pos hε).le two_ne_zero |>.mp (hsq.trans hle)

/-- **The norm of a nonzero compact positive operator is an eigenvalue.** -/
theorem IsPositive.hasEigenvalue_norm_of_isCompactOperator [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : T.IsPositive) (hTc : IsCompactOperator T) (h0 : T ≠ 0) :
    Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) (‖T‖ : 𝕜) := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 h0
  have : Nontrivial E := nontrivial_of_ne _ _ hx
  refine (hTc.hasEigenvalue_or_mem_resolventSet (by simpa using h0)).resolve_right fun hr ↦ ?_
  obtain ⟨ε, hε, hle⟩ := T.rayleighQuotient_le_of_norm_mem_resolventSet hr
  have hsup : ‖T‖ ≤ ‖T‖ - ε := by
    conv_lhs => rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
    refine ciSup_le fun x ↦ ?_
    have hx : 0 ≤ T.rayleighQuotient x := div_nonneg (hT.re_inner_nonneg_left x) (sq_nonneg _)
    exact (abs_of_nonneg hx).trans_le (hle x)
  linarith

/-- **A strict bound on the quadratic form of a compact positive operator is uniform.** A compact
positive operator `T` with `re ⟪T x, x⟫ < c ‖x‖ ^ 2` for every nonzero `x` has norm less than `c`,
because `‖T‖` is an eigenvalue of `T` unless `T = 0`. -/
theorem IsPositive.norm_lt_of_isCompactOperator [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : T.IsPositive) (hTc : IsCompactOperator T) {c : ℝ} (hc : 0 < c)
    (h : ∀ x ≠ 0, RCLike.re ⟪T x, x⟫_𝕜 < c * ‖x‖ ^ 2) : ‖T‖ < c := by
  rcases eq_or_ne T 0 with rfl | h0
  · rwa [norm_zero]
  obtain ⟨x, hx⟩ := (hT.hasEigenvalue_norm_of_isCompactOperator hTc h0).exists_hasEigenvector
  have hlt := h x hx.right
  have hTx : T x = (‖T‖ : 𝕜) • x := hx.apply_eq_smul
  rw [hTx, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq] at hlt
  exact lt_of_mul_lt_mul_right hlt (sq_nonneg _)

end ContinuousLinearMap
