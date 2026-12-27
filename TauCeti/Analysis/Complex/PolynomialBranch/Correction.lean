/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.Analysis.Complex.PolynomialBranch.Basic
public import TauCeti.Analysis.Complex.RootsOfUnity.ParametricDescent
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.DivNormPow
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Corrections supported near a branch

This file contains the local estimates behind the last step of the Micallef–White theorem, in
which a finite family of branches `z ↦ (z ^ m, f z)` is made polynomial by a `C¹` change of the
target coordinates.

* `TauCeti.branchCorrection χ s m a r`: for a bump function `χ`, the function
  `(z, w) ↦ χ ((s / ‖z‖ ^ m) • (w - a z)) • r z`, which is equal to `r z` for
  `‖w - a z‖ ≤ ‖z‖ ^ m / s` and vanishes for `‖w - a z‖ ≥ 2 ‖z‖ ^ m / s`, if the radii of `χ` are
  `1` and `2`. If `r` is `o(‖z‖ ^ m)` to first order and the branch `a` is `o(‖z‖ ^ k)` to first
  order, with `k ≤ m`, then the correction is `o(‖z‖ ^ k)` to first order, uniformly in `w`
  (`TauCeti.isC1LittleOPowProd_branchCorrection`). The derivative of the cutoff is
  `O(‖z‖ ^ (-m))` in the direction of `w`; in the direction of `z` it is the sum of a term
  `O(‖z‖ ^ (-1))`, from the scale `‖z‖ ^ m`, and a term `o(‖z‖ ^ (k - 1 - m))`, from the
  derivative of `a`. The factor `r` compensates all of these.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix E.
* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. **141** (1995), 35–85.
-/

public section

open Asymptotics Filter Topology

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W]

/-! ### The correction -/

section Correction

variable [NormedSpace ℝ W] [HasContDiffBump W]

/-- The correction `(z, w) ↦ χ ((s / ‖z‖ ^ m) • (w - a z)) • r z` along the branch `w = a z`: it
is `r z` near the branch, at distances comparable with `‖z‖ ^ m`, and is cut off by `χ` further
away. -/
noncomputable def branchCorrection (χ : ContDiffBump (0 : W)) (s : ℝ) (m : ℕ) (a r : ℂ → W)
    (p : ℂ × W) : W :=
  χ ((s / ‖p.1‖ ^ m) • (p.2 - a p.1)) • r p.1

variable {χ : ContDiffBump (0 : W)} {s : ℝ} {m : ℕ} {a r : ℂ → W}

/-- The value of the correction at `(z, w)`. -/
theorem branchCorrection_apply (z : ℂ) (w : W) :
    branchCorrection χ s m a r (z, w) = χ ((s / ‖z‖ ^ m) • (w - a z)) • r z :=
  (rfl)

/-- The correction is bounded by the remainder. -/
theorem norm_branchCorrection_le (z : ℂ) (w : W) :
    ‖branchCorrection χ s m a r (z, w)‖ ≤ ‖r z‖ := by
  rw [branchCorrection_apply, norm_smul, Real.norm_of_nonneg χ.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one

/-- Near the branch, the correction is `r`. -/
theorem branchCorrection_eq_of_norm_le (hs : 0 ≤ s) {z : ℂ} (hz : z ≠ 0) {w : W}
    (h : s * ‖w - a z‖ ≤ χ.rIn * ‖z‖ ^ m) : branchCorrection χ s m a r (z, w) = r z := by
  have hz' : 0 < ‖z‖ ^ m := pow_pos (norm_pos_iff.2 hz) m
  rw [branchCorrection_apply, χ.one_of_mem_closedBall, one_smul]
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ hz']
  exact h

/-- Away from the branch, the correction vanishes. -/
theorem branchCorrection_eq_zero_of_le_norm (hs : 0 ≤ s) {z : ℂ} (hz : z ≠ 0) {w : W}
    (h : χ.rOut * ‖z‖ ^ m ≤ s * ‖w - a z‖) : branchCorrection χ s m a r (z, w) = 0 := by
  have hz' : 0 < ‖z‖ ^ m := pow_pos (norm_pos_iff.2 hz) m
  rw [branchCorrection_apply, χ.zero_of_le_dist, zero_smul]
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ hz']
  exact h

end Correction

section Estimate

variable [NormedSpace ℝ W] {s : ℝ} {m k : ℕ} {a r : ℂ → W}

/-- The estimate of the derivative of the cutoff: on the support of the cutoff, multiplication by
`‖z‖ ^ m` compensates the derivative of its argument. -/
private theorem norm_cutoff_argument_le (hs : 0 < s) {R : ℝ} {z : ℂ} (hz : z ≠ 0) {u v₂ : W}
    {A : ℂ →L[ℝ] W} {v₁ : ℂ} (hu : ‖(s / ‖z‖ ^ m) • u‖ ≤ R) :
    ‖z‖ ^ m * ‖(s / ‖z‖ ^ m) • (v₂ - A v₁) +
        ((-(s * m) / ‖z‖ ^ (m + 1)) * fderiv ℝ (‖·‖ : ℂ → ℝ) z v₁) • u‖ ≤
      s * (‖v₂‖ + ‖A‖ * ‖v₁‖) + m * R * (‖z‖ ^ (m - 1) * ‖v₁‖) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hzm : 0 < ‖z‖ ^ m := pow_pos hzpos m
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hu
  have hN : ‖fderiv ℝ (‖·‖ : ℂ → ℝ) z v₁‖ ≤ ‖v₁‖ :=
    ((fderiv ℝ (‖·‖ : ℂ → ℝ) z).le_opNorm v₁).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_fderiv_norm_le z))
  have h1 : ‖v₂ - A v₁‖ ≤ ‖v₂‖ + ‖A‖ * ‖v₁‖ :=
    (norm_sub_le _ _).trans (add_le_add_right (A.le_opNorm v₁) _)
  have hm : (m : ℝ) * ‖z‖ ^ m = m * ‖z‖ ^ (m - 1) * ‖z‖ := by
    rcases m with - | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
  calc _ ≤ ‖z‖ ^ m * (s / ‖z‖ ^ m * ‖v₂ - A v₁‖ +
        s * m / ‖z‖ ^ (m + 1) * ‖fderiv ℝ (‖·‖ : ℂ → ℝ) z v₁‖ * ‖u‖) := by
        gcongr
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, norm_mul, neg_div, norm_neg,
          Real.norm_of_nonneg (r := s / _) (by positivity),
          Real.norm_of_nonneg (r := s * m / _) (by positivity)]
    _ = s * ‖v₂ - A v₁‖ + m * ‖fderiv ℝ (‖·‖ : ℂ → ℝ) z v₁‖ *
        (‖z‖ ^ m / ‖z‖ * (s / ‖z‖ ^ m * ‖u‖)) := by
        field_simp
        ring
    _ ≤ s * (‖v₂‖ + ‖A‖ * ‖v₁‖) + m * ‖v₁‖ * (‖z‖ ^ m / ‖z‖ * R) := by gcongr
    _ = s * (‖v₂‖ + ‖A‖ * ‖v₁‖) + m * R * (‖z‖ ^ (m - 1) * ‖v₁‖) := by
        congr 1
        rw [show m * ‖v₁‖ * (‖z‖ ^ m / ‖z‖ * R) = m * ‖z‖ ^ m / ‖z‖ * (R * ‖v₁‖) by ring, hm,
          mul_div_cancel_right₀ _ hzpos.ne']
        ring

variable [FiniteDimensional ℝ W] {χ : ContDiffBump (0 : W)}

/-- The derivative of the correction away from the origin. -/
private theorem hasFDerivAt_branchCorrection {z : ℂ} (hz : z ≠ 0) (w : W)
    (ha : DifferentiableAt ℝ a z) (hr : DifferentiableAt ℝ r z) :
    ∃ T : ℂ × W →L[ℝ] W, HasFDerivAt (branchCorrection χ s m a r) T (z, w) ∧ ∀ v,
      T v = χ ((s / ‖z‖ ^ m) • (w - a z)) • fderiv ℝ r z v.1 +
        fderiv ℝ χ ((s / ‖z‖ ^ m) • (w - a z)) ((s / ‖z‖ ^ m) • (v.2 - fderiv ℝ a z v.1) +
          ((-(s * m) / ‖z‖ ^ (m + 1)) * fderiv ℝ (‖·‖ : ℂ → ℝ) z v.1) • (w - a z)) • r z := by
  have hn : DifferentiableAt ℝ (‖·‖ : ℂ → ℝ) z :=
    (contDiffAt_norm ℝ hz (n := 1)).differentiableAt one_ne_zero
  have hfst : HasFDerivAt (Prod.fst : ℂ × W → ℂ) (.fst ℝ ℂ W) (z, w) := hasFDerivAt_fst
  have hy := (HasFDerivAt.comp (z, w) (hasFDerivAt_div_norm_pow s m hz hn) hfst).fun_smul
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (z, w))).fun_sub
      (HasFDerivAt.comp (z, w) ha.hasFDerivAt hfst))
  have hχ := ((χ.contDiff (n := 1)).differentiable one_ne_zero
    ((s / ‖z‖ ^ m) • (w - a z))).hasFDerivAt
  refine ⟨_, (HasFDerivAt.comp (z, w) hχ hy).fun_smul
    (HasFDerivAt.comp (z, w) hr.hasFDerivAt hfst), fun v ↦ ?_⟩
  simp

/-- The pointwise estimate of the derivative of the correction, in terms of bounds for the
remainder `r`, for the slope of the branch and for the derivative of the cutoff. -/
private theorem norm_fderiv_branchCorrection_le (hs : 0 < s) (hkm : k ≤ m) {B κ : ℝ}
    (hB : ∀ y, ‖fderiv ℝ χ y‖ ≤ B) (hκ : 0 ≤ κ) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1)
    (hza : DifferentiableAt ℝ a z) (hzr : DifferentiableAt ℝ r z) (hr0 : ‖r z‖ ≤ κ * ‖z‖ ^ m)
    (hr1 : ‖fderiv ℝ r z‖ ≤ κ * ‖z‖ ^ (m - 1)) (ha1 : ‖fderiv ℝ a z‖ ≤ ‖z‖ ^ (k - 1)) (w : W)
    (v : ℂ × W) : ‖fderiv ℝ (branchCorrection χ s m a r) (z, w) v‖ ≤
      κ * (1 + B * (s + m * χ.rOut)) * (‖z‖ ^ (k - 1) * ‖v.1‖ + ‖v.2‖) := by
  obtain ⟨T, hT, hTv⟩ := hasFDerivAt_branchCorrection (χ := χ) (s := s) (m := m) hz w hza hzr
  rw [hT.fderiv, hTv]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hR := χ.rOut_pos
  have hpow : ‖z‖ ^ (m - 1) ≤ ‖z‖ ^ (k - 1) :=
    pow_le_pow_of_le_one (norm_nonneg z) hz1.le (Nat.sub_le_sub_right hkm 1)
  set y := (s / ‖z‖ ^ m) • (w - a z)
  set u := (s / ‖z‖ ^ m) • (v.2 - fderiv ℝ a z v.1) +
    ((-(s * m) / ‖z‖ ^ (m + 1)) * fderiv ℝ (‖·‖ : ℂ → ℝ) z v.1) • (w - a z)
  have h1 : ‖χ y • fderiv ℝ r z v.1‖ ≤ κ * (‖z‖ ^ (k - 1) * ‖v.1‖ + ‖v.2‖) := by
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    calc χ y * ‖fderiv ℝ r z v.1‖ ≤ 1 * (κ * ‖z‖ ^ (k - 1) * ‖v.1‖) := by
          gcongr
          · exact χ.le_one
          · exact ((fderiv ℝ r z).le_opNorm _).trans (by gcongr; exact hr1.trans (by gcongr))
      _ = κ * (‖z‖ ^ (k - 1) * ‖v.1‖) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (norm_nonneg _)
  have h2 : ‖fderiv ℝ χ y u • r z‖ ≤
      κ * (B * (s + m * χ.rOut)) * (‖z‖ ^ (k - 1) * ‖v.1‖ + ‖v.2‖) := by
    by_cases hyR : fderiv ℝ χ y = 0
    · rw [hyR, zero_apply, zero_smul, norm_zero]
      positivity
    have hyR' : ‖y‖ ≤ χ.rOut := by
      have := support_fderiv_subset ℝ (Function.mem_support.2 hyR)
      rwa [χ.tsupport_eq, mem_closedBall_zero_iff] at this
    have hu := norm_cutoff_argument_le (A := fderiv ℝ a z) (v₁ := v.1) (v₂ := v.2) hs hz hyR'
    calc ‖fderiv ℝ χ y u • r z‖ ≤ B * ‖u‖ * (κ * ‖z‖ ^ m) := by
          rw [norm_smul]
          gcongr
          exact ((fderiv ℝ χ y).le_opNorm u).trans (by gcongr; exact hB y)
      _ = κ * B * (‖z‖ ^ m * ‖u‖) := by ring
      _ ≤ κ * B * (s * (‖v.2‖ + ‖z‖ ^ (k - 1) * ‖v.1‖) +
            m * χ.rOut * (‖z‖ ^ (k - 1) * ‖v.1‖ + ‖v.2‖)) := by
          gcongr
          refine hu.trans ?_
          gcongr
          exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
            (le_add_of_nonneg_right (norm_nonneg _))
      _ = _ := by ring
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Corrections along a branch.** If `r` is `o(‖z‖ ^ m)` to first order and the branch `w = a z`
is `o(‖z‖ ^ k)` to first order, with `k ≤ m`, then the correction equal to `r z` near the branch
and cut off at distance comparable with `‖z‖ ^ m` is `o(‖z‖ ^ k)` to first order, uniformly in
`w`. -/
theorem isC1LittleOPowProd_branchCorrection (hs : 0 < s) (hkm : k ≤ m) (ha : IsC1LittleOPow a k)
    (hr : IsC1LittleOPow r m) : IsC1LittleOPowProd k (branchCorrection χ s m a r) where
  norm_le ε hε := by
    filter_upwards [isLittleO_iff.1 (hr.mono hkm).isLittleO hε] with z hz w
    simpa using (norm_branchCorrection_le z w).trans hz
  contDiffAt := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ha.eventually_contDiffAt,
      nhdsWithin_le_nhds hr.eventually_contDiffAt] with z (hz : z ≠ 0) hza hzr w
    have hfst : ContDiffAt ℝ 1 (Prod.fst : ℂ × W → ℂ) (z, w) := contDiffAt_fst
    have hnorm : ContDiffAt ℝ 1 (fun p : ℂ × W ↦ s / ‖p.1‖ ^ m) (z, w) :=
      contDiffAt_const.div ((hfst.norm ℝ hz).pow m) (pow_ne_zero m (norm_ne_zero_iff.2 hz))
    exact (χ.contDiff.contDiffAt.comp (z, w)
      (hnorm.smul (contDiffAt_snd.sub (hza.comp (z, w) hfst)))).smul (hzr.comp (z, w) hfst)
  norm_fderiv_le ε hε := by
    obtain ⟨B, hB⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hR := χ.rOut_pos
    have hC : 0 < 1 + B * (s + m * χ.rOut) := by positivity
    have hκ : 0 < ε / (1 + B * (s + m * χ.rOut)) := by positivity
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ha.eventually_contDiffAt,
      nhdsWithin_le_nhds hr.eventually_contDiffAt,
      nhdsWithin_le_nhds (isLittleO_iff.1 hr.isLittleO hκ),
      nhdsWithin_le_nhds (isLittleO_iff.1 hr.isLittleO_fderiv hκ),
      nhdsWithin_le_nhds (isLittleO_iff.1 ha.isLittleO_fderiv one_pos),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)]
      with z hz hza hzr hr0 hr1 ha1 hz1 w v
    simp only [norm_pow, norm_norm, one_mul] at hr0 hr1 ha1
    refine (norm_fderiv_branchCorrection_le hs hkm hB hκ.le hz (mem_ball_zero_iff.1 hz1)
      (hza.differentiableAt one_ne_zero) (hzr.differentiableAt one_ne_zero) hr0 hr1 ha1 w
      v).trans_eq ?_
    rw [div_mul_cancel₀ _ hC.ne']

end Estimate

end TauCeti
