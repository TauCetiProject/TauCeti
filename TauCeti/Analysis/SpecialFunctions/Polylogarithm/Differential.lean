/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.BranchIndependence
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy

/-!
# Real differentials of single-valued polylogarithms

The differential of Zagier's single-valued polylogarithm in direction `v` has two contributions.
Differentiating the polylogarithm lowers its weight and introduces `v / z`, whereas
differentiating a power of `log ‖z‖` introduces the real part of this quotient.

* `TauCeti.Polylog.fderiv_singleValued` expresses the differential in principal values, including
  the lower boundary values on the cut. There the differential is continuous by real analyticity
  of the single-valued function, so one can take limits from below in the formula.
* `TauCeti.Polylog.fderiv_singleValued_proj` allows the values on any one sheet of the universal
  cover. This form uses a local inverse of the covering projection to differentiate the
  branch-independent combination.
* `TauCeti.Polylog.fderiv_singleValued_three` expresses the trilogarithm differential in terms
  of the single-valued dilogarithm and real logarithms.

The formulas also hold in weights zero and one with the empty sum and the truncated
weight-one convention of `TauCeti.Polylog.singleValued`.

## References

* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §3.3, (27)–(28), p. 58.
* Alexander B. Goncharov, *Explicit regulator maps on polylogarithmic motivic complexes*,
  arXiv:math/0003086, §4, Proposition 4.1 and Lemma 4.2.
-/

public section

namespace TauCeti.Polylog

open Filter Finset Topology ThricePuncturedSphere

/-- Differentiate a local Bernoulli expression. The term indexed by `k` uses `f k` of
weight `n - k`, with Euler derivative `a k` at the point in question. -/
private theorem fderiv_singleValued_of_eventuallyEq (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    (f : ℕ → ℂ → ℂ) (a : ℕ → ℂ)
    (he : ∀ᶠ w in 𝓝 z, singleValued n w = parityProj n
      (∑ k ∈ range n, (bernoulliCoeff k : ℂ) * f k w * (Real.log ‖w‖ : ℂ) ^ k))
    (hd : ∀ k < n, HasDerivAt (f k) (a k / z) z) (v : ℂ) :
    fderiv ℝ (singleValued n) z v = parityProj n
      ((∑ k ∈ range n, (bernoulliCoeff k : ℂ) * a k * (Real.log ‖z‖ : ℂ) ^ k * (v / z)) +
        ∑ k ∈ Icc 1 (n - 1), (k : ℂ) * (bernoulliCoeff k : ℂ) * f k z *
          (Real.log ‖z‖ : ℂ) ^ (k - 1) * ((v / z).re : ℂ)) := by
  have hl := Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_log_norm_of_ne hz)
  have ht (k : ℕ) (hk : k ∈ range n) :=
    (((hd k (mem_range.mp hk)).hasFDerivAt.restrictScalars ℝ).const_mul
      (bernoulliCoeff k : ℂ)).mul (hl.pow k)
  have hs := HasFDerivAt.fun_sum ht
  rw [(((parityProj n).hasFDerivAt.comp z hs).congr_of_eventuallyEq he).fderiv,
    ContinuousLinearMap.comp_apply, sum_apply]
  congr 1
  -- The logarithmic derivative term at index zero vanishes.
  have hsub : Icc 1 (n - 1) ⊆ range n := by
    intro k hk
    simp only [mem_Icc, mem_range] at hk ⊢
    omega
  rw [sum_subset hsub (by
    intro k hk hk'
    have : k = 0 := by simp only [mem_range, mem_Icc] at hk hk'; omega
    simp [this]), ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  simp [Complex.inner, Complex.sq_norm, nsmul_eq_mul, div_eq_mul_inv]
  ring

/-- **Real differential of Zagier's single-valued polylogarithm** in direction `v`, in terms of
principal polylogarithms. At a point of the cut `(1, ∞)` the values in both sums are the lower
boundary values, and the formula gives the full differential in every direction. -/
theorem fderiv_singleValued (n : ℕ) {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) (v : ℂ) :
    fderiv ℝ (singleValued n) z v = parityProj n
      ((∑ k ∈ range n, (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k - 1) z *
          (Real.log ‖z‖ : ℂ) ^ k * (v / z)) +
        ∑ k ∈ Icc 1 (n - 1), (k : ℂ) * (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z *
          (Real.log ‖z‖ : ℂ) ^ (k - 1) * ((v / z).re : ℂ)) := by
  let D (w : ℂ) := parityProj n
    ((∑ k ∈ range n, (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k - 1) w *
        (Real.log ‖w‖ : ℂ) ^ k * (v / w)) +
      ∑ k ∈ Icc 1 (n - 1), (k : ℂ) * (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) w *
        (Real.log ‖w‖ : ℂ) ^ (k - 1) * ((v / w).re : ℂ))
  have hoff (w : ℂ) (hw : w ≠ 0) (hs : 1 - w ∈ Complex.slitPlane) :
      fderiv ℝ (singleValued n) w v = D w :=
    fderiv_singleValued_of_eventuallyEq n hw (fun k ↦ polylog ((n : ℤ) - k))
      (fun k ↦ polylog ((n : ℤ) - k - 1) w)
      (.of_forall fun u ↦ by rw [singleValued_eq_parityProj, bernoulliSum_def])
      (fun _ _ ↦ hasDerivAt_polylog _ hs hw) v
  by_cases hs : 1 - z ∈ Complex.slitPlane
  · exact hoff z hz₀ hs
  have him : z.im = 0 := by
    by_contra h
    exact hs (Complex.mem_slitPlane_iff.mpr (.inr (by simpa using h)))
  have hreal : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
  let s := {w : ℂ | w.im < 0}
  have : (𝓝[s] z).NeBot := hreal ▸ (Real.tendsto_ofReal_sub_mul_I_nhdsWithin_im_neg z.re).neBot
  have hD : ContinuousWithinAt D s z := by
    have hp (j : ℤ) : ContinuousWithinAt (polylog j) s z :=
      (continuousWithinAt_polylog_im_nonpos j (.inl hz₁)).mono fun _ hw ↦ hw.out.le
    have hl : ContinuousAt (fun w : ℂ ↦ Real.log ‖w‖) z :=
      (hasFDerivAt_log_norm_of_ne hz₀).continuousAt
    unfold D
    apply (parityProj n).continuous.continuousAt.comp_continuousWithinAt
    apply ContinuousWithinAt.add <;> refine tendsto_finsetSum _ fun k _ ↦ ?_
    · exact ((((hp _).const_mul _).mul (hl.ofReal.continuousWithinAt.pow _)).mul
        (continuousWithinAt_const.div continuousWithinAt_id hz₀))
    · exact ((((hp _).const_mul _).mul (hl.ofReal.continuousWithinAt.pow _)).mul
        (continuousWithinAt_const.div continuousWithinAt_id hz₀).re.ofReal)
  have hc := (analyticAt_singleValued n hz₀ hz₁).contDiffAt (n := 1)
  refine tendsto_nhds_unique_of_eventuallyEq
    (((hc.continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := v))).continuousWithinAt (s := s)) hD ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w.im ≠ 0 := hw.out.ne
  exact hoff w (fun h ↦ hw' (by simp [h]))
    (Complex.mem_slitPlane_iff.mpr (.inr (by simpa using hw')))

/-- **Real differential on any coherent branch.** For a lift `p` of `z`, let `L k` be the
continued value of weight `n - k`. The Euler derivative of weight one is the rational
`z / (1 - z)`, since entry zero of the continued tower stores the logarithm. -/
theorem fderiv_singleValued_proj (n : ℕ) (p : UniversalCover basePt) (v : ℂ) :
    let z : ℂ := p.proj
    let L (k : ℕ) := polylogBranch n p ⟨n - k, Nat.sub_lt_succ n k⟩
    fderiv ℝ (singleValued n) z v = parityProj n
      ((∑ k ∈ range n, (bernoulliCoeff k : ℂ) *
          (if n - k = 1 then z / (1 - z) else L (k + 1)) * (Real.log ‖z‖ : ℂ) ^ k * (v / z)) +
        ∑ k ∈ Icc 1 (n - 1), (k : ℂ) * (bernoulliCoeff k : ℂ) * L k *
          (Real.log ‖z‖ : ℂ) ^ (k - 1) * ((v / z).re : ℂ)) := by
  intro z L
  have hπ : IsLocalHomeomorph fun q : UniversalCover basePt ↦ (q.proj : ℂ) :=
    isOpenEmbedding_coe.isLocalHomeomorph.comp
      (UniversalCover.isCoveringMap basePt).isLocalHomeomorph
  let σ := hπ.localInverseAt p
  have hz : z ∈ σ.source := hπ.apply_self_mem_localInverseAt_source
  have hσ : σ z = p := hπ.localInverseAt_apply_self
  have hsec : (fun w ↦ ((σ w).proj : ℂ)) =ᶠ[𝓝 z] id :=
    eventually_of_mem (σ.open_source.mem_nhds hz) fun _ hw ↦ hπ.apply_localInverseAt_of_mem hw
  have hg := isPolylogTowerGerm_polylogBranch_comp_of_continuousAt n (σ.continuousAt hz) hsec
  let f (k : ℕ) (w : ℂ) := polylogBranch n (σ w) ⟨n - k, Nat.sub_lt_succ n k⟩
  have he : ∀ᶠ w in 𝓝 z, singleValued n w = parityProj n
      (∑ k ∈ range n, (bernoulliCoeff k : ℂ) * f k w * (Real.log ‖w‖ : ℂ) ^ k) := by
    filter_upwards [hsec] with w hw
    have hw' : ((σ w).proj : ℂ) = w := hw
    simpa only [hw', f, parityProj_apply] using singleValued_proj_eq_polylogBranch n (σ w)
  have hd (k : ℕ) (hk : k < n) :
      HasDerivAt (f k) ((if n - k = 1 then z / (1 - z) else L (k + 1)) / z) z := by
    let i : Fin n := ⟨n - (k + 1), by omega⟩
    have hi : (⟨n - k, Nat.sub_lt_succ n k⟩ : Fin (n + 1)) = i.succ := by
      ext
      simp only [Fin.val_succ, i]
      omega
    unfold f
    rw [hi]
    split_ifs with h
    · have : NeZero n := ⟨by omega⟩
      have hi₀ : i = 0 := Fin.ext (by simp only [i, Fin.val_zero]; omega)
      rw [hi₀, Fin.succ_zero_eq_one']
      exact hg.hasDerivAt_one.congr_deriv (by have := hg.ne_zero; field_simp)
    · have hi' : (i : ℕ) ≠ 0 := by simp only [i]; omega
      simpa only [Function.comp_apply, hσ, i, Fin.castSucc_mk, L] using hg.hasDerivAt_succ hi'
  simpa only [f, hσ, L] using fderiv_singleValued_of_eventuallyEq n hg.ne_zero f _ he hd v

/-- The differential of the single-valued trilogarithm away from `0` and `1`.
The dilogarithm terms combine into `L₂`, including on the principal cut. -/
theorem fderiv_singleValued_three {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) (v : ℂ) :
    fderiv ℝ (singleValued 3) z v =
      -singleValued 2 z * (v / z).im +
        Real.log ‖z‖ * Real.log ‖1 - z‖ / 3 * (v / z).re +
        Real.log ‖z‖ ^ 2 / 3 * (v / (1 - z)).re := by
  have h : z / (1 - z) * (v / z) = v / (1 - z) := by field_simp
  rw [fderiv_singleValued 3 hz₀ hz₁, singleValued_two_eq_blochWigner,
    blochWigner_eq_im_polylog_two_sub_polylog_one_mul_log, ← h]
  norm_num [sum_range_succ, parityProj_of_odd (by decide : Odd 3),
    show Icc 1 (2 : ℕ) = {1, 2} by decide,
    Complex.log_re, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
  ring

end TauCeti.Polylog
