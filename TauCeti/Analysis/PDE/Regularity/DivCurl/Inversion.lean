/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivCurl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.ExactPullback
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.Geometry.Euclidean.Inversion.Pullback
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# The div–curl estimate up to the boundary of the unit ball, with an error of order zero

Let `a` be a `C¹` one-form on a finite-dimensional real inner product space `E`, with values in a
finite-dimensional real normed space `V`, whose normal component `a x x` vanishes on the unit
sphere. For `1 < p < ∞`,
`‖∇a‖_{Lᵖ(B)} ≤ C (‖div a‖_{Lᵖ(B)} + ‖da‖_{Lᵖ(B)} + ‖a‖_{Lᵖ(B)})`
on the unit ball `B`, with a constant independent of `a`.

The proof extends `a` across the sphere by its pullback under the inversion `ι x = x / ‖x‖ ^ 2`, cut
off away from the ball. Because the normal component of `a` vanishes on the sphere, the extension is
locally Lipschitz. Since pullback commutes with the exterior derivative and `ι` is conformal, the
divergence and the exterior derivative of the extension outside the ball are bounded by those of
`a` at `ι x`, up to a term of order zero, and the estimate on the whole space applies.

## Main statement

* The estimate above, in the namespace `TauCeti`:
  `exists_eLpNorm_fderiv_ball_le_eLpNorm_sum_add_eLpNorm_sub_flip_add_eLpNorm_of_apply_self_eq_zero`

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3.
-/

public section

noncomputable section

open ContinuousLinearMap EuclideanGeometry MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {E V ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {a : E → E →L[ℝ] V} {x : E}

/-- A smooth cut-off function equal to `1` on the unit ball and to `0` off the ball of radius
`2`. -/
private def cutoff (E : Type*) [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The pullback of the one-form `a` under the inversion in the unit sphere. -/
private def invPullback (a : E → E →L[ℝ] V) (x : E) : E →L[ℝ] V :=
  (a (inversion 0 1 x)).comp (fderiv ℝ (inversion 0 1) x)

/-- The extension of the one-form `a` from the closed unit ball by its cut-off pullback under the
inversion. -/
private def reflectExt (a : E → E →L[ℝ] V) : E → E →L[ℝ] V :=
  open Classical in {x : E | ‖x‖ ≤ 1}.piecewise a fun x ↦ cutoff E x • invPullback a x

/-- The sum of the norms of the divergence, the exterior derivative and the values of a one-form. -/
private def divCurlSize [Fintype ι] (e : OrthonormalBasis ι ℝ E) (a : E → E →L[ℝ] V) (y : E) : ℝ :=
  ‖∑ k, fderiv ℝ a y (e k) (e k)‖ + ‖fderiv ℝ a y - (fderiv ℝ a y).flip‖ + ‖a y‖

omit [FiniteDimensional ℝ E] in
private theorem invPullback_eq (a : E → E →L[ℝ] V) (x : E) :
    invPullback a x = (a (inversion 0 1 x)).comp (fderiv ℝ (inversion 0 1) x) := by
  rw [invPullback]

omit [FiniteDimensional ℝ E] in
private theorem invPullback_eq_fun (a : E → E →L[ℝ] V) :
    invPullback a = fun x ↦ (a (inversion 0 1 x)).comp (fderiv ℝ (inversion 0 1) x) :=
  funext (invPullback_eq a)

omit [FiniteDimensional ℝ E] in
/-- The derivative of the pullback. -/
private theorem fderiv_invPullback (ha : ContDiff ℝ 1 a) (hx : x ≠ 0) :
    fderiv ℝ (invPullback a) x =
      (fderiv ℝ a (inversion 0 1 x)).bilinearComp (fderiv ℝ (inversion 0 1) x)
          (fderiv ℝ (inversion 0 1) x) +
        (compL ℝ E E V (a (inversion 0 1 x))).comp (fderiv ℝ (fderiv ℝ (inversion 0 1)) x) := by
  have hφ : ContDiffAt ℝ 2 (inversion (0 : E) 1) x := contDiffAt_inversion hx
  rw [invPullback_eq_fun]
  exact ((ha.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_clm_comp_fderiv
    (hφ.differentiableAt two_ne_zero)
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)).fderiv

omit [FiniteDimensional ℝ E] in
/-- The exterior derivative of the pullback. -/
private theorem fderiv_invPullback_sub_flip (ha : ContDiff ℝ 1 a) (hx : x ≠ 0) :
    fderiv ℝ (invPullback a) x - (fderiv ℝ (invPullback a) x).flip =
      (fderiv ℝ a (inversion 0 1 x) - (fderiv ℝ a (inversion 0 1 x)).flip).bilinearComp
        (fderiv ℝ (inversion 0 1) x) (fderiv ℝ (inversion 0 1) x) := by
  rw [invPullback_eq_fun]
  exact ContDiffAt.fderiv_comp_clm_comp_fderiv_sub_flip
    (ha.contDiffAt.differentiableAt one_ne_zero) (contDiffAt_inversion (n := 2) hx) (by simp)

omit [FiniteDimensional ℝ E] in
private theorem divCurlSize_eq [Fintype ι] (e : OrthonormalBasis ι ℝ E) (a : E → E →L[ℝ] V) :
    divCurlSize e a = ((fun y ↦ ‖∑ k, fderiv ℝ a y (e k) (e k)‖) +
      fun y ↦ ‖fderiv ℝ a y - (fderiv ℝ a y).flip‖) + fun y ↦ ‖a y‖ := by
  ext y
  simp only [divCurlSize, Pi.add_apply]

omit [FiniteDimensional ℝ E] in
private theorem norm_div_add_norm_le_divCurlSize [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (a : E → E →L[ℝ] V) (y : E) :
    ‖∑ k, fderiv ℝ a y (e k) (e k)‖ + ‖a y‖ ≤ divCurlSize e a y := by
  rw [divCurlSize]
  gcongr
  exact le_add_of_nonneg_right (opNorm_nonneg _)

omit [FiniteDimensional ℝ E] in
private theorem norm_curl_add_norm_le_divCurlSize [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (a : E → E →L[ℝ] V) (y : E) :
    ‖fderiv ℝ a y - (fderiv ℝ a y).flip‖ + ‖a y‖ ≤ divCurlSize e a y := by
  rw [divCurlSize]
  gcongr
  exact le_add_of_nonneg_left (norm_nonneg _)

private theorem cutoff_eq_one (hx : ‖x‖ ≤ 1) : cutoff E x = 1 :=
  (cutoff E).one_of_mem_closedBall (by simpa [cutoff] using hx)

private theorem cutoff_eq_zero (hx : 2 ≤ ‖x‖) : cutoff E x = 0 :=
  (cutoff E).zero_of_le_dist (by simpa [cutoff] using hx)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem ne_zero_of_one_le_norm (hx : 1 ≤ ‖x‖) : x ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans_le hx)

omit [FiniteDimensional ℝ E] in
private theorem norm_fderiv_inversion_le_one (hx : 1 ≤ ‖x‖) :
    ‖fderiv ℝ (inversion (0 : E) 1) x‖ ≤ 1 := by
  refine (norm_fderiv_inversion_le 0 x 1).trans ?_
  rw [dist_zero_right, one_div]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx)

omit [FiniteDimensional ℝ E] in
private theorem norm_invPullback_le (hx : 1 ≤ ‖x‖) :
    ‖invPullback a x‖ ≤ ‖a (inversion 0 1 x)‖ := by
  rw [invPullback_eq]
  exact (opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_fderiv_inversion_le_one hx))

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_invPullback (ha : ContDiff ℝ 1 a) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (invPullback a) x := by
  rw [invPullback_eq_fun]
  exact (ha.contDiffAt.comp x (contDiffAt_inversion hx)).clm_comp
    ((contDiffAt_inversion (n := 2) hx).fderiv_right (by norm_num))

private theorem locallyLipschitz_reflectExt (ha : ContDiff ℝ 1 a)
    (h0 : ∀ x, ‖x‖ = 1 → a x x = 0) : LocallyLipschitz (reflectExt a) := by
  classical
  intro x
  obtain ⟨K, t, ht, hK⟩ := ha.locallyLipschitz x
  -- Near `x` the cut-off pullback is Lipschitz on the exterior of the open unit ball.
  obtain ⟨L, u, hu, hL⟩ : ∃ L : ℝ≥0, ∃ u ∈ 𝓝 x,
      LipschitzOnWith L (fun x ↦ cutoff E x • invPullback a x) (u ∩ {y | 1 ≤ ‖y‖}) := by
    rcases lt_or_ge ‖x‖ 1 with hx | hx
    · refine ⟨0, {y | ‖y‖ < 1}, (isOpen_lt continuous_norm continuous_const).mem_nhds hx, ?_⟩
      intro y hy
      simp only [mem_inter_iff, mem_ofPred_eq] at hy
      exact absurd hy.2 (not_le.2 hy.1)
    · obtain ⟨L, u, hu, hL⟩ := ((cutoff E).contDiff.contDiffAt.smul
        (contDiffAt_invPullback ha (ne_zero_of_one_le_norm hx))).exists_lipschitzOnWith
      exact ⟨L, u, hu, hL.mono inter_subset_left⟩
  obtain ⟨ε, hε, hεtu⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht hu)
  refine ⟨max K L, ball x ε, ball_mem_nhds x hε, ?_⟩
  unfold reflectExt
  convert LipschitzOnWith.piecewise_of_convex (convex_ball x ε) continuous_norm.continuousOn
    (hK.mono (inter_subset_left.trans (hεtu.trans inter_subset_left)))
    (hL.mono (inter_subset_inter_left _ (hεtu.trans inter_subset_right))) fun y _ hy ↦ ?_
  rw [cutoff_eq_one hy.le, one_smul, invPullback_eq, inversion_of_mem_sphere (by simpa using hy),
    comp_fderiv_inversion_eq_self one_ne_zero (by simpa using hy) (by simpa using h0 y hy)]

private theorem reflectExt_eventuallyEq_of_norm_lt (hx : ‖x‖ < 1) : reflectExt a =ᶠ[𝓝 x] a := by
  classical
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  exact piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.1 hy).le

private theorem reflectExt_eventuallyEq_of_lt_norm (hx : 1 < ‖x‖) :
    reflectExt a =ᶠ[𝓝 x] fun x ↦ cutoff E x • invPullback a x := by
  classical
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact piecewise_eq_of_notMem _ _ _ (not_le.2 hy)

private theorem reflectExt_eq_zero (hx : 2 ≤ ‖x‖) : reflectExt a x = 0 := by
  rw [(reflectExt_eventuallyEq_of_lt_norm (one_lt_two.trans_le hx)).eq_of_nhds, cutoff_eq_zero hx,
    zero_smul]

private theorem hasCompactSupport_reflectExt : HasCompactSupport (reflectExt a) :=
  .intro (isCompact_closedBall (0 : E) 2) fun x hx ↦
    reflectExt_eq_zero (not_le.1 (by simpa using hx)).le

private theorem fderiv_reflectExt_of_lt_norm (ha : ContDiff ℝ 1 a) (hx : 1 < ‖x‖) :
    fderiv ℝ (reflectExt a) x = cutoff E x • fderiv ℝ (invPullback a) x +
      (fderiv ℝ (cutoff E) x).smulRight (invPullback a x) := by
  rw [(reflectExt_eventuallyEq_of_lt_norm hx).fderiv_eq]
  exact fderiv_fun_smul (((cutoff E).contDiff (n := 1)).contDiffAt.differentiableAt one_ne_zero)
    ((contDiffAt_invPullback ha (ne_zero_of_one_le_norm hx.le)).differentiableAt one_ne_zero)

private theorem fderiv_reflectExt_eq_zero (hx : 2 < ‖x‖) : fderiv ℝ (reflectExt a) x = 0 := by
  have h : reflectExt a =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact reflectExt_eq_zero (le_of_lt hy)
  rw [h.fderiv_eq, fderiv_const_apply]

/-- The first derivative of the cut-off and the second derivative of the inversion are bounded on
the shell between the spheres of radius `1` and `2`. -/
private theorem exists_norm_le_shell (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 →
      ‖fderiv ℝ (cutoff E) x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ (inversion (0 : E) 1)) x‖ ≤ M := by
  have hK : IsCompact ({x : E | 1 ≤ ‖x‖} ∩ closedBall 0 2) :=
    (isCompact_closedBall 0 2).inter_left (isClosed_le continuous_const continuous_norm)
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    ((cutoff E).contDiff.continuous_fderiv (n := 1) one_ne_zero).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ (inversion (0 : E) 1))) fun x hx ↦
      (((contDiffAt_inversion (n := 2) (R := 1) (ne_zero_of_one_le_norm hx.1)).fderiv_right
        (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  refine ⟨max 0 (max M₁ M₂), le_max_left _ _, fun x h1 h2 ↦ ?_⟩
  have hx : x ∈ {x : E | 1 ≤ ‖x‖} ∩ closedBall 0 2 := ⟨h1, by simpa using h2⟩
  exact ⟨(hM₁ x hx).trans (by simp), (hM₂ x hx).trans (by simp)⟩

/-- Outside the unit ball the exterior derivative of the extension is bounded by the exterior
derivative and the values of the one-form at the inverted point. -/
private theorem norm_curl_reflectExt_le (ha : ContDiff ℝ 1 a) {M : ℝ}
    (hM : ‖fderiv ℝ (cutoff E) x‖ ≤ M) (hx : 1 < ‖x‖) :
    ‖fderiv ℝ (reflectExt a) x - (fderiv ℝ (reflectExt a) x).flip‖ ≤
      ‖fderiv ℝ a (inversion 0 1 x) - (fderiv ℝ a (inversion 0 1 x)).flip‖ +
        2 * M * ‖a (inversion 0 1 x)‖ := by
  set S := (fderiv ℝ (cutoff E) x).smulRight (invPullback a x)
  set W := fderiv ℝ a (inversion 0 1 x) - (fderiv ℝ a (inversion 0 1 x)).flip
  have hx0 : x ≠ 0 := ne_zero_of_one_le_norm hx.le
  have hD := norm_fderiv_inversion_le_one hx.le
  have hsplit : fderiv ℝ (reflectExt a) x - (fderiv ℝ (reflectExt a) x).flip =
      cutoff E x • W.bilinearComp (fderiv ℝ (inversion 0 1) x) (fderiv ℝ (inversion 0 1) x) +
        (S - S.flip) := by
    rw [fderiv_reflectExt_of_lt_norm ha hx, ← fderiv_invPullback_sub_flip ha hx0]
    ext v w
    simp [S, smul_sub]
    abel
  have hS : ‖S‖ ≤ M * ‖a (inversion 0 1 x)‖ := by
    rw [norm_smulRight_apply]
    exact mul_le_mul hM (norm_invPullback_le hx.le) (norm_nonneg _) ((norm_nonneg _).trans hM)
  have hW : ‖W.bilinearComp (fderiv ℝ (inversion 0 1) x) (fderiv ℝ (inversion 0 1) x)‖ ≤ ‖W‖ := by
    refine opNorm_le_bound₂ _ (opNorm_nonneg W) fun v w ↦ ?_
    refine (W.le_opNorm₂ _ _).trans ?_
    gcongr <;> exact (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hD)
  rw [hsplit]
  calc _ ≤ ‖cutoff E x • W.bilinearComp (fderiv ℝ (inversion 0 1) x)
          (fderiv ℝ (inversion 0 1) x)‖ + (‖S‖ + ‖S.flip‖) :=
        (opNorm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ ‖W‖ + (M * ‖a (inversion 0 1 x)‖ + M * ‖a (inversion 0 1 x)‖) := by
        rw [opNorm_flip]
        refine add_le_add ((opNorm_smul_le _ _).trans ?_) (add_le_add hS hS)
        rw [Real.norm_of_nonneg (cutoff E).nonneg]
        exact (mul_le_of_le_one_left (opNorm_nonneg _) (cutoff E).le_one).trans hW
    _ = ‖W‖ + 2 * M * ‖a (inversion 0 1 x)‖ := by ring

/-- Outside the unit ball the divergence of the extension is bounded by the divergence and the
values of the one-form at the inverted point. -/
private theorem norm_div_reflectExt_le [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (ha : ContDiff ℝ 1 a) {M : ℝ} (hM : ‖fderiv ℝ (cutoff E) x‖ ≤ M)
    (hM' : ‖fderiv ℝ (fderiv ℝ (inversion (0 : E) 1)) x‖ ≤ M) (hx : 1 < ‖x‖) :
    ‖∑ k, fderiv ℝ (reflectExt a) x (e k) (e k)‖ ≤
      ‖∑ k, fderiv ℝ a (inversion 0 1 x) (e k) (e k)‖ +
        Fintype.card ι * (2 * M) * ‖a (inversion 0 1 x)‖ := by
  have hx0 : x ≠ 0 := ne_zero_of_one_le_norm hx.le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  set r : ℝ := (1 / dist x 0) ^ 4
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    simp only [r, dist_zero_right, one_div]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx.le)
  have hterm : ∀ k, fderiv ℝ (reflectExt a) x (e k) (e k) =
      cutoff E x • fderiv ℝ a (inversion 0 1 x) (fderiv ℝ (inversion 0 1) x (e k))
          (fderiv ℝ (inversion 0 1) x (e k)) +
        (cutoff E x • a (inversion 0 1 x) (fderiv ℝ (fderiv ℝ (inversion 0 1)) x (e k) (e k)) +
          fderiv ℝ (cutoff E) x (e k) • invPullback a x (e k)) := fun k ↦ by
    rw [fderiv_reflectExt_of_lt_norm ha hx, fderiv_invPullback ha hx0]
    simp [add_assoc]
  have hbound : ∀ k,
      ‖cutoff E x • a (inversion 0 1 x) (fderiv ℝ (fderiv ℝ (inversion 0 1)) x (e k) (e k)) +
          fderiv ℝ (cutoff E) x (e k) • invPullback a x (e k)‖ ≤
        2 * M * ‖a (inversion 0 1 x)‖ := fun k ↦ by
    have h1 : ‖fderiv ℝ (fderiv ℝ (inversion (0 : E) 1)) x (e k) (e k)‖ ≤ M := by
      simpa using (le_opNorm₂ _ (e k) (e k)).trans
        (by simpa using hM' : ‖fderiv ℝ (fderiv ℝ (inversion (0 : E) 1)) x‖ * ‖e k‖ * ‖e k‖ ≤ M)
    have h2 : ‖fderiv ℝ (cutoff E) x (e k)‖ ≤ M := by
      simpa using (le_opNorm (fderiv ℝ (cutoff E) x) (e k)).trans (by simpa using hM)
    have h3 : ‖invPullback a x (e k)‖ ≤ ‖a (inversion 0 1 x)‖ := by
      simpa using (le_opNorm (invPullback a x) (e k)).trans
        (by simpa using norm_invPullback_le hx.le)
    calc _ ≤ 1 * (‖a (inversion 0 1 x)‖ * M) + M * ‖a (inversion 0 1 x)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (cutoff E).nonneg]
          gcongr
          · exact (cutoff E).le_one
          · exact (le_opNorm _ _).trans (by gcongr)
      _ = _ := by ring
  simp_rw [hterm, Finset.sum_add_distrib (f := fun k ↦ cutoff E x •
    fderiv ℝ a (inversion 0 1 x) (fderiv ℝ (inversion 0 1) x (e k))
      (fderiv ℝ (inversion 0 1) x (e k))), ← Finset.smul_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [sum_apply_fderiv_inversion, norm_smul, norm_smul, Real.norm_of_nonneg (cutoff E).nonneg,
      Real.norm_of_nonneg hr0, ← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left hr0 (cutoff E).le_one).trans hr1)
  · refine (norm_sum_le_of_le _ fun k _ ↦ hbound k).trans_eq ?_
    simp [mul_assoc]

variable [MeasurableSpace E] [BorelSpace E]

/-- The inversion pushes the volume of the shell between the spheres of radius `1` and `2` forward
to at most a multiple of the volume of the unit ball. -/
private theorem map_inversion_shell_le :
    ((volume : Measure E).restrict {x | 1 < ‖x‖ ∧ ‖x‖ ≤ 2}).map (inversion 0 1) ≤
      ENNReal.ofReal (4 ^ Module.finrank ℝ E) • volume.restrict (ball (0 : E) 1) := by
  have hne : ∀ x ∈ {x : E | 1 < ‖x‖ ∧ ‖x‖ ≤ 2}, x ≠ 0 := fun x hx ↦
    ne_zero_of_one_le_norm hx.1.le
  have hmeas : MeasurableSet {x : E | 1 < ‖x‖ ∧ ‖x‖ ≤ 2} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have h := map_restrict_le_smul_restrict_of_leftInvOn_of_norm_fderiv_le (volume : Measure E)
    (f := inversion 0 1) (g := inversion 0 1) (s := {x : E | 1 < ‖x‖ ∧ ‖x‖ ≤ 2})
    (t := ball 0 1 \ {0}) (L := 4)
    (ContinuousOn.aemeasurable (fun x hx ↦
      (contDiffAt_inversion (n := 0) (hne x hx)).continuousAt.continuousWithinAt) hmeas)
    (isOpen_ball.sdiff isClosed_singleton)
    (fun y hy ↦ ((contDiffAt_inversion (n := 1) hy.2).differentiableAt
      one_ne_zero).differentiableWithinAt)
    (fun x hx ↦ ⟨by simpa [norm_inversion_zero_one] using inv_lt_one_of_one_lt₀ hx.1,
      by
        rw [mem_singleton_iff, ← norm_eq_zero, norm_inversion_zero_one]
        exact inv_ne_zero (norm_ne_zero_iff.2 (hne x hx))⟩)
    (fun x _ ↦ inversion_inversion 0 one_ne_zero x) fun x hx ↦ by
      refine (norm_fderiv_inversion_le _ _ _).trans ?_
      rw [dist_zero_right, norm_inversion_zero_one, one_div, inv_inv]
      nlinarith [hx.1, hx.2]
  refine h.trans ?_
  gcongr
  exact sdiff_subset

/-- An `Lᵖ` bound for a function given on the unit ball, vanishing off the ball of radius `2` and
dominated in between by a function of the inverted point. -/
private theorem eLpNorm_le_of_le_inversion {W : Type*} [NormedAddCommGroup W] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f g : E → W} {G : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : AEStronglyMeasurable f volume)
    (hball : ∀ x, ‖x‖ < 1 → f x = g x)
    (hshell : ∀ x, 1 < ‖x‖ → ‖x‖ ≤ 2 → ‖f x‖ ≤ K * G (inversion 0 1 x))
    (hzero : ∀ x, 2 < ‖x‖ → f x = 0) :
    eLpNorm f p volume ≤ eLpNorm g p (volume.restrict (ball 0 1)) +
      ENNReal.ofReal K * (ENNReal.ofReal (4 ^ Module.finrank ℝ E) ^ (1 / p).toReal *
        eLpNorm G p (volume.restrict (ball 0 1))) := by
  set S : Set E := {x | 1 < ‖x‖ ∧ ‖x‖ ≤ 2}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)
  have hsplit : f =ᵐ[volume] (ball 0 1).indicator f + S.indicator f := by
    have hsph : ∀ᵐ x ∂(volume : Measure E), x ∉ sphere (0 : E) 1 :=
      measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero)
    filter_upwards [hsph] with x hx
    rcases lt_trichotomy ‖x‖ 1 with h | h | h
    · simp [S, h, h.not_gt]
    · exact absurd (by simpa using h) hx
    · by_cases h2 : ‖x‖ ≤ 2
      · simp [S, h, h2, h.not_gt]
      · simp [S, h2, h.not_gt, hzero x (not_le.1 h2)]
  have h1 : eLpNorm f p (volume.restrict (ball 0 1)) = eLpNorm g p (volume.restrict (ball 0 1)) :=
    eLpNorm_congr_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hball x (by simpa using hx)
  have hι : AEMeasurable (inversion (0 : E) 1) (volume.restrict S) :=
    ContinuousOn.aemeasurable (fun x hx ↦ (contDiffAt_inversion (n := 0)
      (ne_zero_of_one_le_norm hx.1.le)).continuousAt.continuousWithinAt) hS
  have h2 : eLpNorm f p (volume.restrict S) ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (4 ^ Module.finrank ℝ E) ^ (1 / p).toReal *
        eLpNorm G p (volume.restrict (ball 0 1))) :=
    calc _ ≤ eLpNorm (K • (G ∘ inversion 0 1)) p (volume.restrict S) :=
          eLpNorm_mono_ae_real hf.restrict <| by
            filter_upwards [ae_restrict_mem hS] with x hx
            exact hshell x hx.1 hx.2
      _ = ENNReal.ofReal K * eLpNorm (G ∘ inversion 0 1) p (volume.restrict S) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hK]
      _ ≤ _ := by
          gcongr
          exact eLpNorm_comp_le_of_map_le_smul hι map_inversion_shell_le p
  calc eLpNorm f p volume
      = eLpNorm ((ball 0 1).indicator f + S.indicator f) p volume := eLpNorm_congr_ae hsplit
    _ ≤ eLpNorm ((ball 0 1).indicator f) p volume + eLpNorm (S.indicator f) p volume :=
        eLpNorm_add_le hp
    _ ≤ _ := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
          eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, h1]
        gcongr

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_norm_fderiv_reflectExt_le (ha : ContDiff ℝ 1 a)
    (h0 : ∀ x, ‖x‖ = 1 → a x x = 0) : ∃ K : ℝ, ∀ x, ‖fderiv ℝ (reflectExt a) x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (locallyLipschitz_reflectExt ha
    h0).exists_lipschitzWith_of_hasCompactSupport hasCompactSupport_reflectExt
  exact ⟨K, fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hK⟩

/-- The derivative of a compactly supported one-form is in `L²` if it is bounded. -/
private theorem memLp_fderiv_of_norm_le [FiniteDimensional ℝ V] {R : E → E →L[ℝ] V}
    (hR : HasCompactSupport R) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ R x‖ ≤ K) :
    MemLp (fderiv ℝ R) 2 volume := by
  have hm := (measurable_fderiv ℝ R).stronglyMeasurable
  exact HasCompactSupport.memLp_of_bound (E := E →L[ℝ] E →L[ℝ] V) (hR.fderiv (𝕜 := ℝ))
    hm.aestronglyMeasurable K (ae_of_all _ hK)

section Bounds

variable [Fintype ι] (e : OrthonormalBasis ι ℝ E) {p : ℝ≥0∞} {K M : ℝ}

private theorem eLpNorm_divCurlSize_le (ha : ContDiff ℝ 1 a) (hp : 1 ≤ p) (μ : Measure E) :
    eLpNorm (divCurlSize e a) p μ ≤ eLpNorm (fun x ↦ ∑ k, fderiv ℝ a x (e k) (e k)) p μ +
      eLpNorm (fun x ↦ fderiv ℝ a x - (fderiv ℝ a x).flip) p μ + eLpNorm a p μ := by
  have hDa : Continuous (fderiv ℝ a) := ha.continuous_fderiv one_ne_zero
  have hdiv : Continuous fun x ↦ ∑ k, fderiv ℝ a x (e k) (e k) := by fun_prop
  have hcurl : Continuous fun x ↦ fderiv ℝ a x - (fderiv ℝ a x).flip :=
    hDa.sub ((flipₗᵢ ℝ E E V).continuous.comp hDa)
  -- Instance synthesis does not find this, although the topology is the one of the norm.
  have : TopologicalSpace.PseudoMetrizableSpace (E →L[ℝ] E →L[ℝ] V) :=
    PseudoEMetricSpace.pseudoMetrizableSpace (X := E →L[ℝ] E →L[ℝ] V)
  rw [divCurlSize_eq]
  refine (eLpNorm_add_le hp).trans
    (add_le_add ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_)) ?_)
  · exact (eLpNorm_norm _ hdiv.aestronglyMeasurable).le
  · exact (eLpNorm_norm (fun x ↦ fderiv ℝ a x - (fderiv ℝ a x).flip)
      hcurl.aestronglyMeasurable).le
  · exact (eLpNorm_norm _ ha.continuous.aestronglyMeasurable).le

/-- The `Lᵖ` norm of the divergence of the extension. -/
private theorem eLpNorm_div_reflectExt_le [FiniteDimensional ℝ V] (ha : ContDiff ℝ 1 a)
    (hp : 1 ≤ p)
    (hM : ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 →
      ‖fderiv ℝ (cutoff E) x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ (inversion (0 : E) 1)) x‖ ≤ M)
    (hK : 1 ≤ K) (hKM : Fintype.card ι * (2 * M) ≤ K) :
    eLpNorm (fun x ↦ ∑ k, fderiv ℝ (reflectExt a) x (e k) (e k)) p volume ≤
      eLpNorm (fun x ↦ ∑ k, fderiv ℝ a x (e k) (e k)) p (volume.restrict (ball 0 1)) +
        ENNReal.ofReal K * (ENNReal.ofReal (4 ^ Module.finrank ℝ E) ^ (1 / p).toReal *
          eLpNorm (divCurlSize e a) p (volume.restrict (ball 0 1))) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine eLpNorm_le_of_le_inversion hp hK0 (by fun_prop)
    (fun x hx ↦ by simp [(reflectExt_eventuallyEq_of_norm_lt hx).fderiv_eq]) (fun x h1 h2 ↦ ?_)
    fun x hx ↦ by simp [fderiv_reflectExt_eq_zero hx]
  obtain ⟨hM1, hM2⟩ := hM x h1.le h2
  refine (norm_div_reflectExt_le e ha hM1 hM2 h1).trans ?_
  calc _ ≤ K * ‖∑ k, fderiv ℝ a (inversion 0 1 x) (e k) (e k)‖ + K * ‖a (inversion 0 1 x)‖ :=
        add_le_add (le_mul_of_one_le_left (norm_nonneg _) hK)
          (mul_le_mul_of_nonneg_right hKM (norm_nonneg _))
    _ ≤ K * divCurlSize e a (inversion 0 1 x) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_div_add_norm_le_divCurlSize e a _) hK0

/-- The `Lᵖ` norm of the exterior derivative of the extension. -/
private theorem eLpNorm_curl_reflectExt_le [FiniteDimensional ℝ V] (ha : ContDiff ℝ 1 a)
    (hp : 1 ≤ p) (hM : ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 → ‖fderiv ℝ (cutoff E) x‖ ≤ M)
    (hK : 1 ≤ K) (hKM : 2 * M ≤ K) :
    eLpNorm (fun x ↦ fderiv ℝ (reflectExt a) x - (fderiv ℝ (reflectExt a) x).flip) p volume ≤
      eLpNorm (fun x ↦ fderiv ℝ a x - (fderiv ℝ a x).flip) p (volume.restrict (ball 0 1)) +
        ENNReal.ofReal K * (ENNReal.ofReal (4 ^ Module.finrank ℝ E) ^ (1 / p).toReal *
          eLpNorm (divCurlSize e a) p (volume.restrict (ball 0 1))) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hmeas := (measurable_fderiv ℝ (reflectExt a)).stronglyMeasurable
  refine eLpNorm_le_of_le_inversion hp hK0 (hmeas.sub
    ((flipₗᵢ ℝ E E V).continuous.comp_stronglyMeasurable hmeas)).aestronglyMeasurable
    (fun x hx ↦ by simp [(reflectExt_eventuallyEq_of_norm_lt hx).fderiv_eq]) (fun x h1 h2 ↦ ?_)
    fun x hx ↦ by simp [fderiv_reflectExt_eq_zero hx]
  refine (norm_curl_reflectExt_le ha (hM x h1.le h2) h1).trans ?_
  calc _ ≤ K * ‖fderiv ℝ a (inversion 0 1 x) - (fderiv ℝ a (inversion 0 1 x)).flip‖ +
          K * ‖a (inversion 0 1 x)‖ :=
        add_le_add (le_mul_of_one_le_left (opNorm_nonneg _) hK)
          (mul_le_mul_of_nonneg_right hKM (norm_nonneg _))
    _ ≤ K * divCurlSize e a (inversion 0 1 x) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_curl_add_norm_le_divCurlSize e a _) hK0

end Bounds

/-- **The div–curl estimate up to the boundary of the unit ball, with an error of order zero.** For
`1 < p < ∞` there is a constant `C`, depending only on `E`, `V` and `p`, such that every `C¹`
one-form `a` with `a x x = 0` on the unit sphere satisfies
`‖∇a‖_{Lᵖ(B)} ≤ C (‖div a‖_{Lᵖ(B)} + ‖da‖_{Lᵖ(B)} + ‖a‖_{Lᵖ(B)})` on the unit ball `B`, where
`div a = ∑ₖ ∂ₖ (a eₖ)` for an orthonormal basis `eₖ`, and `da = Da - (Da).flip`. -/
theorem
    exists_eLpNorm_fderiv_ball_le_eLpNorm_sum_add_eLpNorm_sub_flip_add_eLpNorm_of_apply_self_eq_zero
    [FiniteDimensional ℝ V] [Fintype ι] {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (e : OrthonormalBasis ι ℝ E) {a : E → E →L[ℝ] V}, ContDiff ℝ 1 a →
      (∀ x, ‖x‖ = 1 → a x x = 0) →
      eLpNorm (fderiv ℝ a) p (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun x ↦ ∑ k, fderiv ℝ a x (e k) (e k)) p (volume.restrict (ball 0 1)) +
          eLpNorm (fun x ↦ fderiv ℝ a x - (fderiv ℝ a x).flip) p (volume.restrict (ball 0 1)) +
          eLpNorm a p (volume.restrict (ball 0 1))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_weakFDeriv_le_eLpNorm_sum_add_eLpNorm_sub_flip (ι := ι)
    (V := V) (E := E) hp hp_top
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_shell E
  set K : ℝ := 1 + 2 * M + Fintype.card ι * (2 * M)
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * M + Fintype.card ι * (2 * M) := by positivity
    linarith
  have hK2 : 2 * M ≤ K := by
    have : 0 ≤ Fintype.card ι * (2 * M) := by positivity
    linarith
  have hK3 : Fintype.card ι * (2 * M) ≤ K := by linarith
  set J : ℝ≥0 := K.toNNReal * (4 ^ Module.finrank ℝ E : ℝ).toNNReal ^ (1 / p).toReal
  refine ⟨C * (1 + 2 * J), fun e a ha h0 ↦ ?_⟩
  set ν : Measure E := volume.restrict (ball 0 1)
  set D := eLpNorm (fun x ↦ ∑ k, fderiv ℝ a x (e k) (e k)) p ν
  set W := eLpNorm (fun x ↦ fderiv ℝ a x - (fderiv ℝ a x).flip) p ν
  set A := eLpNorm a p ν
  have hL := locallyLipschitz_reflectExt ha h0
  have hR : MemLp (reflectExt a) 2 volume :=
    hL.continuous.memLp_of_hasCompactSupport hasCompactSupport_reflectExt
  obtain ⟨L, hL'⟩ := exists_norm_fderiv_reflectExt_le ha h0
  have hG := eLpNorm_divCurlSize_le e ha hp.le ν
  have hJ : ∀ t : ℝ≥0∞, ENNReal.ofReal K *
      (ENNReal.ofReal (4 ^ Module.finrank ℝ E) ^ (1 / p).toReal * t) = J * t := fun t ↦ by
    simp only [J, ENNReal.coe_mul, ENNReal.ofReal, ← mul_assoc]
    rw [ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg]
  have hdiv := eLpNorm_div_reflectExt_le e ha hp.le hM hK1 hK3
  have hcurl := eLpNorm_curl_reflectExt_le e ha hp.le (fun x h1 h2 ↦ (hM x h1 h2).1) hK1 hK2
  rw [hJ] at hdiv hcurl
  calc eLpNorm (fderiv ℝ a) p ν = eLpNorm (fderiv ℝ (reflectExt a)) p ν :=
        eLpNorm_congr_ae <| by
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          exact (reflectExt_eventuallyEq_of_norm_lt (by simpa using hx)).fderiv_eq.symm
    _ ≤ eLpNorm (fderiv ℝ (reflectExt a)) p volume :=
        eLpNorm_mono_measure (fderiv ℝ (reflectExt a)) Measure.restrict_le_self
    _ ≤ C * ((D + J * eLpNorm (divCurlSize e a) p ν) +
          (W + J * eLpNorm (divCurlSize e a) p ν)) :=
        (hC e hR hL.locallyLipschitzOn.hasWeakFDerivOn_fderiv
          (memLp_fderiv_of_norm_le hasCompactSupport_reflectExt hL')).trans (by gcongr)
    _ ≤ C * ((D + W + A) + 2 * J * (D + W + A)) := by
        refine mul_le_mul' le_rfl ?_
        rw [show (D + J * eLpNorm (divCurlSize e a) p ν) + (W + J * eLpNorm (divCurlSize e a) p ν) =
          (D + W) + 2 * J * eLpNorm (divCurlSize e a) p ν by ring]
        exact add_le_add le_self_add (mul_le_mul' le_rfl hG)
    _ = _ := by push_cast; ring

end TauCeti
