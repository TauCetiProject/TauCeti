/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Analysis.Calculus.Newton
import Mathlib.Topology.Algebra.Module.TransferInstance
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.Normed.Group.RelativeApproximation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The affine-covariant local Newton theorem

Let `f : E → F` have an invertible derivative `f' x` at every point `x` of a set `D ⊆ E`,
satisfying the affine-covariant Lipschitz condition
`‖f'(x)⁻¹ (f'(y) - f'(x)) (y - x)‖ ≤ ω ‖y - x‖²` for `x, y ∈ D`. If `x⋆` is a zero of `f` and
the segment `[x, x⋆]` lies in `D`, one Newton step from `x` satisfies
`‖N(x) - x⋆‖ ≤ (ω / 2) ‖x - x⋆‖²`. Hence the Newton iterates from `x₀ ∈ D` with
`ρ = ‖x₀ - x⋆‖ < 2 / ω` and `B(x⋆, ρ) ⊆ D` stay in `D` and converge quadratically to `x⋆`, and
for convex `D ∋ x⋆` the zero `x⋆` is the only zero of `f` in `D ∩ B(x⋆, 2 / ω)` with invertible
derivative. The convergence theorem needs neither convexity of `D` nor `x⋆ ∈ D`: the segments
from the iterates to `x⋆` lie in `B(x⋆, ρ)` apart from their first endpoint.

The one-step estimate applies the mean value inequality to
`g(t) = f'(x)⁻¹ (f(x + t h) - f(x) - t f'(x) h)` with `h = x⋆ - x`, whose derivative is bounded by
`ω t ‖h‖²`, so `‖g(1)‖ ≤ (ω / 2) ‖h‖²`; no integral is used, so neither space needs to be
complete.

## Main results

* `StarConvex.newtonMap_bounds_of_affineCovariant` bounds the step when the normalized
  derivative is close to the identity. At points of continuity in the closure it also
  bounds the new residual or the distance to a zero.
* `TauCeti.norm_newtonMap_sub_le_of_affineCovariant`: the one-step estimate
  `‖newtonMap f x - x⋆‖ ≤ (ω / 2) ‖x - x⋆‖²`.
* `TauCeti.newtonSeq_mem_and_norm_sub_le_of_affineCovariant`: the iterates stay in `D` and
  satisfy the a priori bound `(ω / 2) ‖x_k - x⋆‖ ≤ ((ω / 2) ‖x₀ - x⋆‖) ^ (2 ^ k)`.
* `TauCeti.newtonSeq_affineCovariant`: the Newton iterates stay in `D`, satisfy the quadratic
  error bound, lie in `B(x⋆, ρ)` from the first step on when `x₀ ≠ x⋆`, and converge to `x⋆`.
* `TauCeti.eq_of_affineCovariant_of_eq_zero`: for convex `D ∋ x⋆`, `x⋆` is the only zero of `f`
  in `D ∩ B(x⋆, 2 / ω)` with invertible derivative.

## References

* P. Deuflhard, A. Hohmann, *Numerical Analysis in Modern Scientific Computing: An Introduction*,
  2nd ed., Texts in Applied Mathematics 43, Springer, 2003, Theorem 4.10, pp. 88–89.
* P. Deuflhard, *Newton Methods for Nonlinear Problems: Affine Invariance and Adaptive
  Algorithms*, Springer Series in Computational Mathematics 35, Springer, 2011, Theorem 2.3,
  p. 50.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]

open ContinuousLinearMap in
/-- **Newton step with an approximate linearization.** Suppose `D` is star-convex about
`x`, and `f` has derivative `f' x` at `x` and derivative `f' w` within `D` at each `w ∈ D`.
Suppose geometric series of operators of norm less than one converge on `E` and
`‖A⁻¹ ∘ f' x - 1‖ ≤ c < 1`. A directional bound on `D` controls the distance from the
new iterate to each zero in the closure where `f` is continuous within `D`. The residual
bound requires `newtonMap f x ∈ closure D` and continuity of `f` there within `D`. -/
theorem _root_.StarConvex.newtonMap_bounds_of_affineCovariant
    [HasSummableGeomSeries (E →L[ℝ] E)]
    {f : E → F} {f' : E → E →L[ℝ] F} {D : Set E} {L c : ℝ} {x : E} {A : E ≃L[ℝ] F}
    (hD : StarConvex ℝ x D) (hfx : HasFDerivAt f (f' x) x)
    (hf : ∀ w ∈ D, HasFDerivWithinAt f (f' w) D w)
    (hM : ‖(A.symm : F →L[ℝ] E) ∘L f' x - .id ℝ E‖ ≤ c) (hlt : c < 1)
    (hbound : ∀ w ∈ D, ‖A.symm ((f' w - f' x) (w - x))‖ ≤ L * ‖w - x‖ ^ 2) :
    (1 - c) * ‖newtonMap f x - x‖ ≤ ‖A.symm (f x)‖ ∧
    (newtonMap f x ∈ closure D → ContinuousWithinAt f D (newtonMap f x) →
      ‖A.symm (f (newtonMap f x))‖ ≤ L / 2 * ‖newtonMap f x - x‖ ^ 2) ∧
    ∀ z ∈ closure D, ContinuousWithinAt f D z → f z = 0 →
      (1 - c) * ‖z - newtonMap f x‖ ≤ L / 2 * ‖z - x‖ ^ 2 := by
  let B : F →L[ℝ] E := A.symm
  let M : E →L[ℝ] E := B ∘L f' x
  have hMinv : M.IsInvertible := by
    have h : ‖1 - M‖ < 1 := by rw [norm_sub_rev]; exact hM.trans_lt hlt
    exact isInvertible_iff_isUnit.mpr (by simpa using isUnit_one_sub_of_norm_lt_one h)
  have hl (v : E) : (1 - c) * ‖v‖ ≤ ‖M v‖ := by
    refine (one_sub_mul_norm_le_and_norm_le_one_add_mul_norm
      (x := M v) (y := v) (c := c) ?_).1
    simpa only [sub_apply, id_apply] using (M - ContinuousLinearMap.id ℝ E).le_of_opNorm_le hM v
  have : T2Space F := A.toHomeomorph.t2Space
  have : ContinuousSMul ℝ F := A.symm.continuousSMul
  have hinv : (fderiv ℝ f x).IsInvertible := by
    rw [hfx.fderiv, ← isInvertible_equiv_comp (e := A.symm)]
    exact hMinv
  have hdir := fderiv_apply_newtonDir hinv
  rw [hfx.fderiv] at hdir
  have he (y : E) (hy : y ∈ closure D) (hc : ContinuousWithinAt f D y) :
      ‖B (f y) - M (y - newtonMap f x)‖ ≤ L / 2 * ‖y - x‖ ^ 2 := by
    have h := hD.norm_apply_sub_sub_le_of_affineCovariant B hf hbound hy
      (B.continuous.continuousAt.comp_continuousWithinAt hc)
    have hrem : B (f y - f x - f' x (y - x)) = B (f y) - M (y - newtonMap f x) := by
      rw [← sub_newtonDir]
      simp only [M, comp_apply, map_sub, hdir]
      abel
    rwa [← hrem]
  refine ⟨?_, fun hn hc ↦ ?_, fun z hz hc hzero ↦ (hl _).trans ?_⟩
  · rw [norm_sub_rev (newtonMap f x), ← sub_newtonDir, sub_sub_cancel]
    simpa only [M, B, comp_apply, hdir, ContinuousLinearEquiv.coe_coe] using hl (newtonDir f x)
  · simpa [B] using he _ hn hc
  · simpa only [hzero, map_zero, zero_sub, norm_neg] using he z hz hc

end

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **One affine-covariant Newton step.** Let the segment `[x, x⋆]` lie in `D`, `f` have
derivative `f' y` at every `y ∈ D`, `f' x` be invertible, and
`‖f'(x)⁻¹ (f'(y) - f'(x)) (y - x)‖ ≤ ω ‖y - x‖²` for `y ∈ D`. If `x⋆` is a zero of `f`, then
`‖newtonMap f x - x⋆‖ ≤ (ω / 2) ‖x - x⋆‖²`. -/
theorem norm_newtonMap_sub_le_of_affineCovariant {f : E → F} {f' : E → E →L[ℝ] F} {D : Set E}
    {ω : ℝ} {x xStar : E} (hS : segment ℝ x xStar ⊆ D) (hf : ∀ y ∈ D, HasFDerivAt f (f' y) y)
    (hinv : (f' x).IsInvertible)
    (hcov : ∀ y ∈ D, ‖(f' x).inverse ((f' y - f' x) (y - x))‖ ≤ ω * ‖y - x‖ ^ 2)
    (hzero : f xStar = 0) :
    ‖newtonMap f x - xStar‖ ≤ ω / 2 * ‖x - xStar‖ ^ 2 := by
  have key := (f' x).inverse.norm_apply_sub_sub_le_of_affineCovariant hS hf hcov
  have hfx : fderiv ℝ f x = f' x := (hf x (hS (left_mem_segment ℝ x xStar))).fderiv
  have h1 : (f' x).inverse (f xStar - f x - f' x (xStar - x)) = newtonMap f x - xStar := by
    rw [newtonMap_def, hfx]
    simp only [hzero, zero_sub, map_sub, map_neg, hinv.inverse_apply_self]
    abel
  rwa [h1, norm_sub_rev xStar] at key

/-- The rate `q = (ω / 2) ρ` of the affine-covariant Newton iteration from `ρ < 2 / ω`. -/
private lemma affineCovariant_rate {ω ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 2 / ω) :
    0 < ω ∧ 0 ≤ ω / 2 * ρ ∧ ω / 2 * ρ < 1 := by
  have hω : 0 < ω := (div_pos_iff_of_pos_left two_pos).1 (hρ0.trans_lt hρ)
  refine ⟨hω, by positivity, ?_⟩
  rw [lt_div_iff₀ hω] at hρ
  linarith

omit [NormedSpace ℝ E] in
/-- An a priori bound `(ω / 2) ‖y - x⋆‖ ≤ q ^ (2 ^ (k + 1))` with `0 < q = (ω / 2) ρ < 1` puts `y`
in the open ball `B(x⋆, ρ)` when `ω > 0`. -/
private lemma mem_ball_of_affineCovariant_bound {ω ρ : ℝ} {y xStar : E} (k : ℕ)
    (hω : 0 < ω) (h0 : 0 < ω / 2 * ρ) (hq1 : ω / 2 * ρ < 1)
    (hy : ω / 2 * ‖y - xStar‖ ≤ (ω / 2 * ρ) ^ 2 ^ (k + 1)) : y ∈ ball xStar ρ := by
  refine mem_ball_iff_norm.2 (lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ ω / 2))
  exact hy.trans_lt (pow_lt_self_of_lt_one₀ h0 hq1 (Nat.one_lt_two_pow (Nat.succ_ne_zero k)))

/-- **A priori bound of the affine-covariant Newton iteration.** Let `f` have invertible derivative
`f' x` at every `x ∈ D`, with `‖f'(x)⁻¹ (f'(y) - f'(x)) (y - x)‖ ≤ ω ‖y - x‖²` for `x, y ∈ D`, and
let `x⋆` be a zero of `f`. From `x₀ ∈ D` with `ρ = ‖x₀ - x⋆‖ < 2 / ω` and `B(x⋆, ρ) ⊆ D`, the
Newton iterates stay in `D`, satisfy `‖x_{k+1} - x⋆‖ ≤ (ω / 2) ‖x_k - x⋆‖²` and
`(ω / 2) ‖x_k - x⋆‖ ≤ ((ω / 2) ρ) ^ (2 ^ k)`. `D` need not be convex. -/
theorem newtonSeq_mem_and_norm_sub_le_of_affineCovariant {f : E → F} {f' : E → E →L[ℝ] F}
    {D : Set E} {ω : ℝ} {xStar x₀ : E}
    (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x) (hinv : ∀ x ∈ D, (f' x).IsInvertible)
    (hcov : ∀ x ∈ D, ∀ y ∈ D, ‖(f' x).inverse ((f' y - f' x) (y - x))‖ ≤ ω * ‖y - x‖ ^ 2)
    (hzero : f xStar = 0) (hx₀ : x₀ ∈ D) (hρ : ‖x₀ - xStar‖ < 2 / ω)
    (hball : ball xStar ‖x₀ - xStar‖ ⊆ D) (k : ℕ) :
    newtonSeq f x₀ k ∈ D ∧
      ‖newtonSeq f x₀ (k + 1) - xStar‖ ≤ ω / 2 * ‖newtonSeq f x₀ k - xStar‖ ^ 2 ∧
      ω / 2 * ‖newtonSeq f x₀ k - xStar‖ ≤ (ω / 2 * ‖x₀ - xStar‖) ^ 2 ^ k := by
  set ρ := ‖x₀ - xStar‖
  obtain ⟨hω, hq0, hq1⟩ := affineCovariant_rate (norm_nonneg _) hρ
  have hstep (y : E) (hy : y ∈ D) (hyρ : ‖y - xStar‖ ≤ ρ) :
      ‖newtonMap f y - xStar‖ ≤ ω / 2 * ‖y - xStar‖ ^ 2 := by
    refine norm_newtonMap_sub_le_of_affineCovariant ?_ hf (hinv y hy) (hcov y hy) hzero
    rcases (norm_nonneg (y - xStar)).eq_or_lt with h0 | h0
    · rw [← sub_eq_zero.1 (norm_eq_zero.1 h0.symm), segment_same]
      exact singleton_subset_iff.2 hy
    rw [segment_eq_image']
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases ht0.eq_or_lt with rfl | ht0
    · simpa using hy
    refine hball (mem_ball_iff_norm.2 ?_)
    rw [show y + t • (xStar - y) - xStar = (1 - t) • (y - xStar) by module, norm_smul,
      Real.norm_of_nonneg (by linarith)]
    nlinarith
  -- the a priori bound at step `k` keeps the iterate within distance `ρ` of `x⋆`
  have hle (y : E) (k : ℕ) (hy : ω / 2 * ‖y - xStar‖ ≤ (ω / 2 * ρ) ^ 2 ^ k) : ‖y - xStar‖ ≤ ρ :=
    le_of_mul_le_mul_left (hy.trans (pow_le_of_le_one hq0 hq1.le (by positivity)))
      (by positivity)
  have H (k : ℕ) : newtonSeq f x₀ k ∈ D ∧
      ω / 2 * ‖newtonSeq f x₀ k - xStar‖ ≤ (ω / 2 * ρ) ^ 2 ^ k := by
    induction k with
    | zero => simpa [ρ] using hx₀
    | succ k ih =>
      obtain ⟨hk, hek⟩ := ih
      have hs := hstep _ hk (hle _ k hek)
      rw [← newtonSeq_succ] at hs
      have hb : ω / 2 * ‖newtonSeq f x₀ (k + 1) - xStar‖ ≤ (ω / 2 * ρ) ^ 2 ^ (k + 1) := by
        calc ω / 2 * ‖newtonSeq f x₀ (k + 1) - xStar‖
            ≤ (ω / 2 * ‖newtonSeq f x₀ k - xStar‖) ^ 2 := by nlinarith
          _ ≤ ((ω / 2 * ρ) ^ 2 ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hek 2
          _ = (ω / 2 * ρ) ^ 2 ^ (k + 1) := by rw [← pow_mul, pow_succ]
      refine ⟨?_, hb⟩
      rcases hq0.eq_or_lt with h0 | h0
      · rw [← h0, zero_pow (by positivity)] at hb
        have : newtonSeq f x₀ (k + 1) = xStar := sub_eq_zero.1 (norm_le_zero_iff.1
          (nonpos_of_mul_nonpos_right hb (by positivity)))
        have hρ0 : ρ = 0 := (mul_eq_zero.1 h0.symm).resolve_left (by positivity)
        rwa [this, ← sub_eq_zero.1 (norm_eq_zero.1 hρ0)]
      · exact hball (mem_ball_of_affineCovariant_bound k hω h0 hq1 hb)
  refine ⟨(H k).1, ?_, (H k).2⟩
  rw [newtonSeq_succ]
  exact hstep _ (H k).1 (hle _ k (H k).2)

/-- **Affine-covariant local convergence of Newton's method** (Deuflhard–Hohmann, Theorem 4.10;
Deuflhard, Theorem 2.3). Let `f` have invertible derivative `f' x` at every `x ∈ D`, with
`‖f'(x)⁻¹ (f'(y) - f'(x)) (y - x)‖ ≤ ω ‖y - x‖²` for `x, y ∈ D`, and let `x⋆` be a zero of `f`.
From `x₀ ∈ D` with `ρ = ‖x₀ - x⋆‖ < 2 / ω` and `B(x⋆, ρ) ⊆ D`, the Newton iterates stay in `D`,
satisfy `‖x_{k+1} - x⋆‖ ≤ (ω / 2) ‖x_k - x⋆‖²`, lie in `B(x⋆, ρ)` from `k = 1` on when
`x₀ ≠ x⋆`, and converge to `x⋆`. The sources assume `D` convex and `x⋆ ∈ D`; neither is needed
here, and neither space needs to be complete. -/
theorem newtonSeq_affineCovariant {f : E → F} {f' : E → E →L[ℝ] F} {D : Set E} {ω : ℝ}
    {xStar x₀ : E}
    (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x) (hinv : ∀ x ∈ D, (f' x).IsInvertible)
    (hcov : ∀ x ∈ D, ∀ y ∈ D, ‖(f' x).inverse ((f' y - f' x) (y - x))‖ ≤ ω * ‖y - x‖ ^ 2)
    (hzero : f xStar = 0) (hx₀ : x₀ ∈ D) (hρ : ‖x₀ - xStar‖ < 2 / ω)
    (hball : ball xStar ‖x₀ - xStar‖ ⊆ D) :
    (∀ k, newtonSeq f x₀ k ∈ D ∧
      ‖newtonSeq f x₀ (k + 1) - xStar‖ ≤ ω / 2 * ‖newtonSeq f x₀ k - xStar‖ ^ 2) ∧
    (x₀ ≠ xStar → ∀ k, newtonSeq f x₀ (k + 1) ∈ ball xStar ‖x₀ - xStar‖) ∧
    Tendsto (newtonSeq f x₀) atTop (𝓝 xStar) := by
  have H := newtonSeq_mem_and_norm_sub_le_of_affineCovariant hf hinv hcov hzero hx₀ hρ hball
  set ρ := ‖x₀ - xStar‖
  obtain ⟨hω, hq0, hq1⟩ := affineCovariant_rate (norm_nonneg _) hρ
  refine ⟨fun k ↦ ⟨(H k).1, (H k).2.1⟩, fun hne k ↦ ?_, ?_⟩
  · exact mem_ball_of_affineCovariant_bound k hω
      (mul_pos (by positivity) (norm_pos_iff.2 (sub_ne_zero.2 hne))) hq1 (H (k + 1)).2.2
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun k : ℕ ↦ 2 / ω * (ω / 2 * ρ) ^ 2 ^ k) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul (2 / ω)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    rw [div_mul_eq_mul_div, le_div_iff₀ hω]
    linarith [(H k).2.2]

/-- **Uniqueness of the zero** (Deuflhard–Hohmann, Theorem 4.10; Deuflhard, Theorem 2.3). Let `D`
be convex, `f` have derivative `f' x` at every `x ∈ D`, and let `x⋆ ∈ D` be a zero of `f`. Then
every zero `z ∈ D ∩ B(x⋆, 2 / ω)` of `f` with invertible `f' z` and
`‖f'(z)⁻¹ (f'(y) - f'(z)) (y - z)‖ ≤ ω ‖y - z‖²` for `y ∈ D` equals `x⋆`; the sources assume
both conditions at every point of `D`. -/
theorem eq_of_affineCovariant_of_eq_zero {f : E → F} {f' : E → E →L[ℝ] F} {D : Set E} {ω : ℝ}
    {xStar z : E} (hDc : Convex ℝ D) (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x)
    (hxStar : xStar ∈ D) (hzero : f xStar = 0) (hz : z ∈ D) (hinv : (f' z).IsInvertible)
    (hcov : ∀ y ∈ D, ‖(f' z).inverse ((f' y - f' z) (y - z))‖ ≤ ω * ‖y - z‖ ^ 2)
    (hzb : z ∈ ball xStar (2 / ω)) (hfz : f z = 0) :
    z = xStar := by
  have hs := norm_newtonMap_sub_le_of_affineCovariant (hDc.segment_subset hz hxStar) hf hinv hcov
    hzero
  rw [newtonMap_eq_self_of_eq_zero hfz] at hs
  rw [mem_ball_iff_norm] at hzb
  by_contra hne
  have h0 : 0 < ‖z - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hω : 0 < ω := (div_pos_iff_of_pos_left two_pos).1 (h0.trans hzb)
  rw [lt_div_iff₀ hω] at hzb
  nlinarith

end TauCeti
