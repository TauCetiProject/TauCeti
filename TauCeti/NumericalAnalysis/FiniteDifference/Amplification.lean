/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Analysis.Normed.Group.Pi
import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Data.ZMod.Periodic
import TauCeti.Topology.Algebra.Order.UniformGrid

/-!
# Amplification factors on periodic grids

For continuous periodic symbols `a` and `b` of a two-level difference scheme, the amplification
factor at frequency `θ` is `a θ / b θ`. A grid is regular when none of its frequencies
is a zero of `b`. Only regular grids enter the sampled power bound below. On a singular
grid the convention of assigning the zero matrix to the inverse makes all positive powers
of the step matrix zero.

`TauCeti.exists_forall_norm_sampled_div_pow_le_iff` gives the scalar von Neumann criterion.
If the implicit symbol is nonzero at zero and has only finitely many zeros per period,
a uniform power bound on regular grids forces `‖a θ‖ ≤ ‖b θ‖` everywhere, including
the exceptional frequencies. Conversely the inequality gives the bound with constant one.
`TauCeti.exists_forall_norm_sampled_div_pow_le_iff_of_analyticOnNhd` is the special case of a
real analytic implicit symbol, whose finitely many zeros per period come for free.

`TauCeti.exists_forall_norm_sampled_heatStepSymbol_div_pow_le_iff` gives the sharp mesh
ratio restriction for the weighted heat scheme. Negative weights are allowed, so the
implicit symbol may have zeros.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial
  Differential Equations* (1996), §4.4, Theorem 4.8 and Examples 4.4.2–4.4.3.
  Here the coefficients are fixed and the powers range over all natural numbers.
* I-L. Chern, *Finite Difference Methods for Solving Differential Equations* (2018),
  Theorem 2.2 and the explicit heat scheme on p. 30.
-/

public section

open Filter Set Real

namespace TauCeti

/-- **Scalar von Neumann criterion.** The powers of the supremum norm of the sampled
quotient are uniformly bounded on all regular grids exactly when the numerator is
dominated by the denominator throughout the period. -/
theorem exists_forall_norm_sampled_div_pow_le_iff {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Archimedean R] [TopologicalSpace R] [OrderTopology R]
    {𝕜 : Type*} [NormedDivisionRing 𝕜] {a b : R → 𝕜} {T : R}
    (hT : 0 < T) (ha : Continuous a) (hb : Continuous b)
    (hpa : Function.Periodic a T) (hpb : Function.Periodic b T)
    (hb₀ : b 0 ≠ 0) (hfin : {θ ∈ Ico 0 T | b θ = 0}.Finite) :
    (∃ K : ℝ, ∀ (N : ℕ) [NeZero N], (∀ k : ZMod N, b (T * k.val / N) ≠ 0) →
      ∀ n : ℕ, ‖fun k : ZMod N ↦ a (T * k.val / N) / b (T * k.val / N)‖ ^ n ≤ K) ↔
      ∀ θ, ‖a θ‖ ≤ ‖b θ‖ := by
  constructor
  · rintro ⟨K, hK⟩
    have hp : Function.Periodic (fun θ ↦ ‖a θ‖ ≤ ‖b θ‖) T :=
      fun θ ↦ by simp only [hpa θ, hpb θ]
    apply hp.forall_of_frequently_forall_grid hT (isClosed_le ha.norm hb.norm)
    have hpr : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.2 Nat.exists_infinite_primes
    have hav := hfin.eventually_forall_grid_notMem_of_prime (fun h ↦ hb₀ h.2) T
    refine (hpr.and_eventually hav).mono fun p ⟨hprime, havoid⟩ ↦ ?_
    have : NeZero p := ⟨hprime.ne_zero⟩
    have hreg : ∀ k : ZMod p, b (T * k.val / p) ≠ 0 := by
      intro k hk
      refine havoid hprime k ⟨⟨by positivity, ?_⟩, hk⟩
      exact (div_lt_iff₀ (Nat.cast_pos.2 hprime.pos)).2
        (mul_lt_mul_of_pos_left (Nat.cast_lt.2 k.val_lt) hT)
    have hle : ‖fun k : ZMod p ↦ a (T * k.val / p) / b (T * k.val / p)‖ ≤ 1 := by
      by_contra! hgt
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K hgt
      exact hn.not_ge (hK p hreg n)
    intro k
    have hk := (pi_norm_le_iff_of_nonneg zero_le_one).mp hle k
    rwa [norm_div, div_le_one (norm_pos_iff.mpr (hreg k))] at hk
  · exact fun h ↦ ⟨1, fun N _ _ ↦ norm_sampled_div_pow_le_one h (fun k : ZMod N ↦ T * k.val / N)⟩

/-- **Scalar von Neumann criterion for analytic symbols.** If the denominator is real analytic
and nonzero at `0`, it has only finitely many zeros per period, so the sampled power bound on
regular grids holds exactly when the numerator is dominated by the denominator everywhere. -/
theorem exists_forall_norm_sampled_div_pow_le_iff_of_analyticOnNhd {𝕜 : Type*}
    [NormedDivisionRing 𝕜] [NormedSpace ℝ 𝕜] {a b : ℝ → 𝕜} {T : ℝ} (hT : 0 < T)
    (ha : Continuous a) (hb : AnalyticOnNhd ℝ b univ) (hpa : Function.Periodic a T)
    (hpb : Function.Periodic b T) (hb₀ : b 0 ≠ 0) :
    (∃ K : ℝ, ∀ (N : ℕ) [NeZero N], (∀ k : ZMod N, b (T * k.val / N) ≠ 0) →
      ∀ n : ℕ, ‖fun k : ZMod N ↦ a (T * k.val / N) / b (T * k.val / N)‖ ^ n ≤ K) ↔
      ∀ θ, ‖a θ‖ ≤ ‖b θ‖ :=
  exists_forall_norm_sampled_div_pow_le_iff hT ha hb.continuous hpa hpb hb₀
    ((hb.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ 0) hb₀
      (isCompact_Icc (a := 0) (b := T)) (subset_univ _)).subset
        fun _ h ↦ ⟨Ico_subset_Icc_self h.1, h.2⟩)

/-- Symbol of one explicit heat step with signed mesh ratio `r`. In the weighted scheme
the explicit and implicit stencils use `r = (1 - w) * μ` and `r = -w * μ`, respectively. -/
noncomputable def heatStepSymbol (r θ : ℝ) : ℂ :=
  ↑(1 + r * (2 * cos θ - 2) : ℝ)

/-- The second difference contributes the multiplier `2 cos θ - 2`. -/
theorem heatStepSymbol_def (r θ : ℝ) :
    heatStepSymbol r θ = ↑(1 + r * (2 * cos θ - 2) : ℝ) := (rfl)

/-- A zero time step preserves all modes. -/
@[simp] theorem heatStepSymbol_zero (θ : ℝ) : heatStepSymbol 0 θ = 1 := by
  simp [heatStepSymbol_def]

/-- The constant mode is preserved at every step. -/
@[simp] theorem heatStepSymbol_apply_zero (r : ℝ) : heatStepSymbol r 0 = 1 := by
  simp [heatStepSymbol_def]

/-- The heat step symbol has period `2π` in frequency. -/
theorem heatStepSymbol_periodic (r : ℝ) : Function.Periodic (heatStepSymbol r) (2 * π) :=
  fun θ ↦ by rw [heatStepSymbol_def, heatStepSymbol_def, cos_periodic θ]

/-- The heat step symbol is real analytic in frequency for any signed mesh ratio. -/
theorem analyticOnNhd_heatStepSymbol (r : ℝ) : AnalyticOnNhd ℝ (heatStepSymbol r) univ := by
  intro θ _
  have h : AnalyticAt ℝ (fun x ↦ 1 + r * (2 * cos x - 2)) θ :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul
      ((analyticAt_const.fun_mul analyticAt_cos).fun_sub analyticAt_const))
  rw [funext (heatStepSymbol_def r)]
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    (Complex.ofRealCLM.analyticAt _).comp h

/-- **Weighted heat scheme.** The norm comparison at all frequencies is equivalent
to the mesh ratio condition `2 * (1 - 2 * w) * μ ≤ 1`, with no upper limit on `μ` for
weights at least one half. -/
theorem forall_norm_heatStepSymbol_le_iff (w : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (∀ θ, ‖heatStepSymbol ((1 - w) * μ) θ‖ ≤ ‖heatStepSymbol (-w * μ) θ‖) ↔
      2 * (1 - 2 * w) * μ ≤ 1 := by
  simp only [heatStepSymbol_def, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · intro h
    have hπ := sq_le_sq.mpr (h π)
    rw [cos_pi] at hπ
    rcases hμ.eq_or_lt with hzero | hpos
    · simp [← hzero]
    by_contra! hgt
    linarith only [hπ, mul_pos hpos (sub_pos.mpr hgt)]
  · intro h θ
    have hc := sub_nonneg.mpr (cos_le_one θ)
    apply le_trans _ (le_abs_self _)
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h hc, neg_one_le_cos θ]
    · linarith only [mul_nonneg hμ hc]

/-- **Sharp power bound for the sampled weighted heat amplification factor.**
The threshold holds for all real weights, even when some grids are singular and
therefore excluded from the sampled quotient. -/
theorem exists_forall_norm_sampled_heatStepSymbol_div_pow_le_iff (w : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (∃ K : ℝ, ∀ (N : ℕ) [NeZero N],
      (∀ k : ZMod N, heatStepSymbol (-w * μ) (2 * π * k.val / N) ≠ 0) →
      ∀ n : ℕ, ‖fun k : ZMod N ↦ heatStepSymbol ((1 - w) * μ) (2 * π * k.val / N) /
        heatStepSymbol (-w * μ) (2 * π * k.val / N)‖ ^ n ≤ K) ↔
      2 * (1 - 2 * w) * μ ≤ 1 :=
  (exists_forall_norm_sampled_div_pow_le_iff_of_analyticOnNhd two_pi_pos
    (analyticOnNhd_heatStepSymbol _).continuous (analyticOnNhd_heatStepSymbol _)
    (heatStepSymbol_periodic _) (heatStepSymbol_periodic _) (by simp)).trans
    (forall_norm_heatStepSymbol_le_iff w hμ)

end TauCeti
