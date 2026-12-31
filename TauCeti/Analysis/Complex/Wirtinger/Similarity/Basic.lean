/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Potential
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
public import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.ContinuousLog.ArgumentPrinciple
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Topology.Algebra.Module.LocalFactorization

/-!
# The scalar similarity principle

A real-differentiable solution of `bar∂ f = a f`, for `Cᵏ` coefficient `a` on an open
domain (`k ≥ 1`), becomes holomorphic near each point after multiplication by a
nowhere-zero `Cᵏ` integrating factor depending on the point. On a preconnected domain,
a nonzero solution has isolated zeros and factors near each point as a nonnegative
integral power of the complex coordinate times a factor `Cᵏ` at the point and nonzero
there. The exponent of such a factorization is unique, already among factors that are only
continuous at the point (`ContinuousAt.eq_of_frequently_sub_pow_smul_eq` in
`TauCeti.Topology.Algebra.Module.LocalFactorization`), so a factorization whose factor is only
continuous at the point has a `Cᵏ` factor with the same exponent
(`TauCeti.exists_contDiffAt_pow_mul_of_conjWirtingerDeriv_apply_one_eq_mul_of_continuousAt`).
For a solution on the plane that is nonzero outside a compact set, the zero set is finite, by the
general finiteness criterion for local power factorizations
`TauCeti.finite_setOfPred_eq_zero_of_eventually_eq_pow_mul`. No curvature equation or analyticity
of the coefficient is needed.

Every solution `g` of `bar∂ g = a` is an integrating factor: `exp (-g) f` is holomorphic
(`TauCeti.differentiableAt_exp_neg_mul_of_conjWirtingerDeriv_apply_one_eq_mul`). Locally such a
`g` comes from the Cauchy transform; the holomorphic zero factorization is Mathlib's
`AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff`.

A `C¹` function that solves the equation only up to an error `ε` on a disc still has a bounded
integrating factor `exp (-g)`, whose product with `f` is uniformly close to a holomorphic function
on smaller discs, with a distance linear in `ε`
(`TauCeti.exists_contDiff_analyticOnNhd_norm_exp_neg_mul_sub_le`).

## References

* I. N. Vekua, *Generalized Analytic Functions*, Chapter I.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Chapter III.
-/

public noncomputable section

open Complex Filter Set Topology
open scoped ContDiff

namespace TauCeti

variable {k : ℕ∞} {U : Set ℂ}

/-- The conjugate Wirtinger derivative of `exp (-g) f` is
`exp (-g) (bar∂ f - (bar∂ g) f)`. -/
theorem conjWirtingerDeriv_exp_neg_mul_apply_one {f g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hf : DifferentiableAt ℝ f z) :
    conjWirtingerDeriv (fun w ↦ exp (-g w) * f w) z 1 =
      exp (-g z) * (conjWirtingerDeriv f z 1 - conjWirtingerDeriv g z 1 * f z) := by
  have hd : HasFDerivAt (fun w ↦ exp (-g w) * f w)
      (exp (-g z) • fderiv ℝ f z + f z • (exp (-g z) • -fderiv ℝ g z)) z :=
    hg.hasFDerivAt.neg.cexp.mul hf.hasFDerivAt
  simp only [conjWirtingerDeriv_apply, smul_eq_mul]
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, neg_apply]
  ring

/-- **The integrating factor of a scalar Cauchy–Riemann equation.** If `bar∂ f = a f` and
`bar∂ g = a` at a point `w`, then `exp (-g) f` is complex differentiable at `w`. -/
theorem differentiableAt_exp_neg_mul_of_conjWirtingerDeriv_apply_one_eq_mul {a f g : ℂ → ℂ}
    {w : ℂ} (hg : DifferentiableAt ℝ g w) (hf : DifferentiableAt ℝ f w)
    (hgeq : conjWirtingerDeriv g w 1 = a w) (heq : conjWirtingerDeriv f w 1 = a w * f w) :
    DifferentiableAt ℂ (fun w ↦ exp (-g w) * f w) w := by
  refine (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
    (f := fun w ↦ exp (-g w) * f w) ((hg.neg.cexp).mul hf)).mpr ?_
  rw [conjWirtingerDeriv_exp_neg_mul_apply_one hg hf, hgeq, heq, sub_self, mul_zero]

/-- **A bounded integrating factor for a nearly solved Cauchy–Riemann equation.** Let `f` be `C¹`
on the disc `|z - c| < R` with `‖bar∂ f - a f‖ ≤ ε` there, for a `C¹` coefficient `a` with
`‖a‖ ≤ B`, and let `ρ < R`. There are a `C¹` function `g` with `‖g‖ ≤ 4 R B` on the closed disc
`|z - c| ≤ ρ` and a function `k` analytic there such that `exp (-g) f` is within
`4 R exp (4 R B) ε` of `k` on that disc. -/
theorem exists_contDiff_analyticOnNhd_norm_exp_neg_mul_sub_le {f a : ℂ → ℂ} {c : ℂ} {ρ R B ε : ℝ}
    (hρR : ρ < R) (hf : ContDiffOn ℝ 1 f (Metric.ball c R))
    (ha : ContDiffOn ℝ 1 a (Metric.ball c R)) (hB : ∀ z ∈ Metric.ball c R, ‖a z‖ ≤ B)
    (hε : ∀ z ∈ Metric.ball c R, ‖conjWirtingerDeriv f z 1 - a z * f z‖ ≤ ε) :
    ∃ g k : ℂ → ℂ, ContDiff ℝ 1 g ∧ AnalyticOnNhd ℂ k (Metric.closedBall c ρ) ∧
      ∀ z ∈ Metric.closedBall c ρ, ‖g z‖ ≤ 4 * R * B ∧
        ‖exp (-g z) * f z - k z‖ ≤ 4 * R * (Real.exp (4 * R * B) * ε) := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · exact ⟨0, 0, contDiff_const, by simp [Metric.closedBall_eq_empty.2 hρ],
      by simp [Metric.closedBall_eq_empty.2 hρ]⟩
  have hR' : (ρ + R) / 2 < R := by linarith
  obtain ⟨g, hg, hga⟩ := exists_contDiff_conjWirtingerDeriv_apply_one_eq_and_norm_le hR' ha hB
  have hsub : Metric.closedBall c ((ρ + R) / 2) ⊆ Metric.ball c R :=
    Metric.closedBall_subset_ball hR'
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε c (Metric.mem_ball_self (hρ.trans_lt hρR)))
  have hF : ContDiffOn ℝ 1 (fun z ↦ exp (-g z) * f z) (Metric.ball c R) :=
    (hg.neg.cexp.contDiffOn).mul hf
  have hdF : ∀ z ∈ Metric.ball c ((ρ + R) / 2),
      ‖conjWirtingerDeriv (fun z ↦ exp (-g z) * f z) z 1‖ ≤ Real.exp (4 * R * B) * ε := by
    intro z hz
    have hzR := hsub (Metric.ball_subset_closedBall hz)
    obtain ⟨hgz, hgB⟩ := hga z (Metric.ball_subset_closedBall hz)
    rw [conjWirtingerDeriv_exp_neg_mul_apply_one (hg.differentiable one_ne_zero z)
      ((hf.differentiableOn one_ne_zero z hzR).differentiableAt (Metric.isOpen_ball.mem_nhds hzR)),
      hgz, norm_mul]
    refine mul_le_mul ?_ (hε z hzR) (norm_nonneg _) (Real.exp_pos _).le
    exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (by rwa [norm_neg]))
  obtain ⟨k, hk, hFk⟩ := exists_analyticOnNhd_norm_sub_le_of_norm_conjWirtingerDeriv_apply_one_le
    (by linarith : ρ < (ρ + R) / 2) (hF.mono (Metric.ball_subset_ball hR'.le)) hdF
  refine ⟨g, k, hg, hk, fun z hz ↦
    ⟨(hga z (Metric.closedBall_subset_closedBall (by linarith) hz)).2, (hFk z hz).trans ?_⟩⟩
  gcongr

/-- A `Cᵏ` integrating factor makes a solution of `bar∂ f = a f` holomorphic locally. -/
theorem exists_contDiff_analyticAt_exp_neg_mul_of_conjWirtingerDeriv_apply_one_eq_mul {a f : ℂ → ℂ}
    (hn : 1 ≤ k) (hU : IsOpen U) (ha : ContDiffOn ℝ k a U)
    (hf : DifferentiableOn ℝ f U)
    (heq : ∀ w ∈ U, conjWirtingerDeriv f w 1 = a w * f w) {z : ℂ} (hz : z ∈ U) :
    ∃ g : ℂ → ℂ, ContDiff ℝ k g ∧
      AnalyticAt ℂ (fun w ↦ exp (-g w) * f w) z := by
  obtain ⟨g, hg, hgeq⟩ := exists_contDiff_conjWirtingerDeriv_apply_one_eventually_eq hn hU ha hz
  refine ⟨g, hg, Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_⟩
  filter_upwards [hgeq, hU.mem_nhds hz] with w hw hwU
  exact differentiableAt_exp_neg_mul_of_conjWirtingerDeriv_apply_one_eq_mul
    (hg.differentiable (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))) w)
    ((hf w hwU).differentiableAt (hU.mem_nhds hwU)) hw (heq w hwU)

private theorem exists_contDiff_analyticAt_exp_neg_mul_not_eventually_eq_zero
    {a f : ℂ → ℂ}
    (hn : 1 ≤ k) (hU : IsOpen U) (ha : ContDiffOn ℝ k a U)
    (hf : DifferentiableOn ℝ f U)
    (heq : ∀ w ∈ U, conjWirtingerDeriv f w 1 = a w * f w) {z : ℂ} (hz : z ∈ U)
    (hne : ¬ ∀ᶠ w in 𝓝 z, f w = 0) :
    ∃ g : ℂ → ℂ, ContDiff ℝ k g ∧ AnalyticAt ℂ (fun w ↦ exp (-g w) * f w) z ∧
      ¬ ∀ᶠ w in 𝓝 z, exp (-g w) * f w = 0 := by
  obtain ⟨g, hg, hA⟩ :=
    exists_contDiff_analyticAt_exp_neg_mul_of_conjWirtingerDeriv_apply_one_eq_mul hn hU ha hf heq hz
  exact ⟨g, hg, hA, by simpa only [mul_eq_zero, exp_ne_zero, false_or] using hne⟩

/-- On a preconnected open domain, a nontrivial solution of a scalar Cauchy–Riemann
equation with `Cᵏ` coefficient, `k ≥ 1`, cannot vanish on any neighborhood. -/
theorem not_eventually_eq_zero_of_conjWirtingerDeriv_apply_one_eq_mul {a f : ℂ → ℂ}
    (hn : 1 ≤ k) (hU : IsOpen U) (hconn : IsPreconnected U) (ha : ContDiffOn ℝ k a U)
    (hf : DifferentiableOn ℝ f U)
    (heq : ∀ w ∈ U, conjWirtingerDeriv f w 1 = a w * f w)
    (hne : ∃ w ∈ U, f w ≠ 0) {z : ℂ} (hz : z ∈ U) : ¬ ∀ᶠ w in 𝓝 z, f w = 0 := by
  let S := {z | ∀ᶠ w in 𝓝 z, f w = 0}
  have hS : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hSc : IsOpen (U \ S) := by
    refine isOpen_iff_mem_nhds.mpr fun w hw ↦ ?_
    obtain ⟨g, _, hg, hgn⟩ :=
      exists_contDiff_analyticAt_exp_neg_mul_not_eventually_eq_zero
        hn hU ha hf heq hw.1 hw.2
    have hi := hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left hgn
    rw [eventually_nhdsWithin_iff] at hi
    filter_upwards [hi, hU.mem_nhds hw.1] with y hy hyU
    refine ⟨hyU, ?_⟩
    intro hyS
    by_cases hyw : y = w
    · exact hw.2 (hyw ▸ hyS)
    · exact hy hyw (by simp [hyS.self_of_nhds])
  intro hzS
  have hsub : U ⊆ S := hconn.subset_left_of_subset_union hS hSc disjoint_sdiff_right
    (by intro w hw; by_cases hs : w ∈ S <;> simp [hw, hs]) ⟨z, hz, hzS⟩
  obtain ⟨w, hwU, hw⟩ := hne
  exact hw (hsub hwU).self_of_nhds

/-- A solution of `bar∂ f = a f` with `Cᵏ` coefficient, `k ≥ 1`, that does not vanish
on any neighborhood of a point is nonzero in a punctured neighborhood of that point. -/
theorem eventually_ne_zero_of_conjWirtingerDeriv_apply_one_eq_mul {a f : ℂ → ℂ}
    (hn : 1 ≤ k) (hU : IsOpen U) (ha : ContDiffOn ℝ k a U)
    (hf : DifferentiableOn ℝ f U)
    (heq : ∀ w ∈ U, conjWirtingerDeriv f w 1 = a w * f w) {z : ℂ} (hz : z ∈ U)
    (hne : ¬ ∀ᶠ w in 𝓝 z, f w = 0) : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
  obtain ⟨g, _, hg, hgn⟩ :=
    exists_contDiff_analyticAt_exp_neg_mul_not_eventually_eq_zero
      hn hU ha hf heq hz hne
  filter_upwards [hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left hgn] with w hw
  exact fun h ↦ hw (by simp [h])

/-- A solution of `bar∂ f = a f` with `Cᵏ` coefficient, `k ≥ 1`, whose germ is nonzero
factors as a nonnegative integral power of the coordinate times a `Cᵏ` factor nonzero
at the point. The exponent `n` may be zero. -/
theorem exists_contDiffAt_pow_mul_of_conjWirtingerDeriv_apply_one_eq_mul {a f : ℂ → ℂ}
    (hn : 1 ≤ k) (hU : IsOpen U) (ha : ContDiffOn ℝ k a U)
    (hf : DifferentiableOn ℝ f U)
    (heq : ∀ w ∈ U, conjWirtingerDeriv f w 1 = a w * f w) {z : ℂ} (hz : z ∈ U)
    (hne : ¬ ∀ᶠ w in 𝓝 z, f w = 0) :
    ∃ (n : ℕ) (v : ℂ → ℂ), ContDiffAt ℝ k v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, f w = (w - z) ^ n * v w := by
  obtain ⟨g, hg, hA, hgn⟩ :=
    exists_contDiff_analyticAt_exp_neg_mul_not_eventually_eq_zero
      hn hU ha hf heq hz hne
  obtain ⟨n, u, hu, hun, he⟩ := hA.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hgn
  refine ⟨n, fun w ↦ exp (g w) * u w,
    hg.contDiffAt.cexp.mul (hu.contDiffAt.restrict_scalars ℝ), mul_ne_zero (exp_ne_zero _) hun, ?_⟩
  filter_upwards [he] with w hw
  have := congrArg (fun c : ℂ ↦ exp (g w) * c) hw
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at this
  simpa only [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using this

/-- **`Cᵏ` factors with a prescribed exponent.** For a solution of `bar∂ f = a f` with `Cᵏ`
coefficient, `k ≥ 1`, a local factorization `f w = (w - z) ^ n * v w` whose factor is only
continuous at `z` and nonzero there can be replaced by one with the same exponent and a factor
`Cᵏ` at `z`: the exponent of such a factorization is unique
(`ContinuousAt.eq_of_frequently_sub_pow_smul_eq`). -/
theorem exists_contDiffAt_pow_mul_of_conjWirtingerDeriv_apply_one_eq_mul_of_continuousAt
    {a f : ℂ → ℂ} (hn : 1 ≤ k) (hU : IsOpen U) (ha : ContDiffOn ℝ k a U)
    (hf : DifferentiableOn ℝ f U)
    (heq : ∀ w ∈ U, conjWirtingerDeriv f w 1 = a w * f w) {z : ℂ} (hz : z ∈ U) {n : ℕ}
    (hfac : ∃ v : ℂ → ℂ, ContinuousAt v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, f w = (w - z) ^ n * v w) :
    ∃ v : ℂ → ℂ, ContDiffAt ℝ k v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, f w = (w - z) ^ n * v w := by
  obtain ⟨v, hv, hv₀, hfv⟩ := hfac
  -- The factorization makes `f` nonzero at points near `z` other than `z`.
  have hne : ¬ ∀ᶠ w in 𝓝 z, f w = 0 := fun h0 ↦ by
    obtain ⟨w, ⟨⟨hw0, hw⟩, hvw⟩, hwz⟩ := ((((h0.and hfv).and (hv.eventually_ne hv₀)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {z}ᶜ))).exists
    exact mul_ne_zero (pow_ne_zero n (sub_ne_zero.2 hwz)) hvw (hw ▸ hw0)
  obtain ⟨m, V, hV, hV₀, hfV⟩ :=
    exists_contDiffAt_pow_mul_of_conjWirtingerDeriv_apply_one_eq_mul hn hU ha hf heq hz hne
  obtain rfl : m = n :=
    hV.continuousAt.eq_of_frequently_sub_pow_smul_eq hV₀ hv hv₀ <|
      Eventually.frequently <| nhdsWithin_le_nhds <| by
      filter_upwards [hfv, hfV] with w hw hwV
      rw [smul_eq_mul, smul_eq_mul, ← hwV, ← hw]
  exact ⟨V, hV, hV₀, hfV⟩

/-- A solution of `bar∂ f = a f` with `Cᵏ` coefficient, `k ≥ 1`, that is nonzero outside a compact
set has finitely many zeros. -/
theorem finite_setOfPred_eq_zero_of_conjWirtingerDeriv_apply_one_eq_mul {a f : ℂ → ℂ}
    (hn : 1 ≤ k) (ha : ContDiff ℝ k a) (hf : Differentiable ℝ f)
    (heq : ∀ w, conjWirtingerDeriv f w 1 = a w * f w)
    (htail : ∀ᶠ w in cocompact ℂ, f w ≠ 0) : {w | f w = 0}.Finite := by
  have hne : ∃ w ∈ univ, f w ≠ 0 := by simpa using htail.exists
  choose n v hvc hv0 hvf using fun z ↦
    exists_contDiffAt_pow_mul_of_conjWirtingerDeriv_apply_one_eq_mul hn isOpen_univ
      ha.contDiffOn hf.differentiableOn (fun w _ ↦ heq w) (mem_univ z)
      (not_eventually_eq_zero_of_conjWirtingerDeriv_apply_one_eq_mul hn isOpen_univ
        isPreconnected_univ ha.contDiffOn hf.differentiableOn (fun w _ ↦ heq w) hne (mem_univ z))
  exact finite_setOfPred_eq_zero_of_eventually_eq_pow_mul
    (fun z ↦ ⟨v z, (hvc z).continuousAt, hv0 z, hvf z⟩) htail

end TauCeti
