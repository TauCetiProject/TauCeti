/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Matern
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Endpoint
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# The principal irregular term of the Matérn correlation

For a scale `θ > 0`, the Matérn correlation `φ_{ν,θ}(t)` is, as `t ↓ 0`, a polynomial in `t²` plus
a multiple of a function which is not an even power of `t`, the principal irregular term, up to an
error of smaller order. The irregular term is

* `Γ(-ν) / Γ(ν) (t / (2 θ))^{2 ν}` when `ν > 0` is not an integer, with a polynomial of degree at
  most `⌊ν⌋` in `t²`; the same holds for `ν ≤ 0`, where this is the leading term;
* `2 (-1)^n / (n! (n + 1)!) (t / (2 θ))^{2 (n + 1)} log t` when `ν = n + 1` is a positive integer,
  with a polynomial of degree at most `n` in `t²`.

Both follow from the derivative `φ_{ν+1,θ}'(t) = -t / (2 ν θ²) φ_{ν,θ}(t)`, which by l'Hôpital's
rule carries an expansion of `φ_{ν,θ}` at `0` over to one of `φ_{ν+1,θ}`. The induction starts from
the behaviour of the modified Bessel function `K_ν` at `0`: at noninteger order from
`(x / 2)^{-ν} K_ν(x) → Γ(-ν) / 2` for `ν < 0`, and at positive integer order from
`K_0(x) ~ -log x`.

## Main results

* `TauCeti.exists_maternCorrelation_sub_isLittleO_rpow`: the expansion for an order `ν`
  which is not a positive integer, with the coefficient of the irregular term.
* `TauCeti.exists_maternCorrelation_sub_isLittleO_pow_mul_log`: the expansion for a positive
  integer order, with the coefficient of the irregular term.
* `TauCeti.maternCorrelation_principalIrregularTerm`,
  `TauCeti.maternCorrelation_principalIrregularTerm_natCast`: the qualitative forms for `ν > 0`,
  with a nonzero multiple of `t^{2 ν}` for `ν ∉ ℕ` and of `t^{2 n} log t` for `ν = n ≥ 1`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999,
  (15)–(16), p. 32, and (33), p. 50.

The statements of the two qualitative forms are those of `maternCorrelation_principalIrregularTerm`
and `maternCorrelation_principalIrregularTerm_natCast` of B. Braams, `lean-MSSS`, file
`MSSS/RandomFields/Matern.lean` (<https://github.com/bjbraams/lean-MSSS>); the proofs here are
different.
-/

public section

open Asymptotics Filter Polynomial
open scoped Nat Topology

namespace TauCeti

/-- Integration of a polynomial in `t²`: if `f` has a limit as `t ↓ 0` and `q` has degree less than
`m`, there is a polynomial `p` of degree less than `m + 1` such that `p(t²)` has derivative
`a t q(t²)` and `f(t) - p(t²) → 0` as `t ↓ 0`. -/
private lemma exists_hasDerivAt_eval_sq {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 L))
    {m : ℕ} {q : ℝ[X]} (hq : q ∈ degreeLT ℝ m) (a : ℝ) :
    ∃ p ∈ degreeLT ℝ (m + 1),
      (∀ t : ℝ, HasDerivAt (fun t ↦ p.eval (t ^ 2)) (a * t * q.eval (t ^ 2)) t) ∧
        Tendsto (fun t ↦ f t - p.eval (t ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨p, hp, hp', hpL⟩ := exists_mem_degreeLT_derivative_eq
    ((degreeLT ℝ m).smul_mem (a / 2) hq) L
  have hd (t : ℝ) : HasDerivAt (fun t ↦ p.eval (t ^ 2)) (a * t * q.eval (t ^ 2)) t := by
    refine ((p.hasDerivAt (t ^ 2)).comp t (hasDerivAt_pow 2 t)).congr_deriv ?_
    rw [hp', eval_smul, smul_eq_mul]
    push_cast
    ring
  refine ⟨p, hp, hd, ?_⟩
  have h0 := (hd 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [zero_pow two_ne_zero, hpL] at h0
  simpa only [sub_self] using hf.sub h0

/-- For `ν ≤ 0` the irregular term is the leading term of the Matérn correlation at `0`; for `ν = 0`
both are `0` off `t = 0`. -/
private lemma maternCorrelation_sub_isLittleO_of_nonpos {ν θ : ℝ} (hν : ν ≤ 0) (hθ : 0 < θ) :
    (fun t ↦ maternCorrelation ν θ t -
      Real.Gamma (-ν) / Real.Gamma ν * (2 * θ) ^ (-(2 * ν)) * t ^ (2 * ν)) =o[𝓝[>] 0]
        fun t ↦ t ^ (2 * ν) := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  rcases hν.eq_or_lt with rfl | hν
  · refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hpos] with t ht
    simp only [maternCorrelation_eq_two_div_Gamma_mul 0 θ ht.ne', Real.Gamma_zero, div_zero,
      zero_mul, sub_zero]
  have hx : Tendsto (fun t : ℝ ↦ t / θ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_iff_eventually.2 fun _ h ↦ by
    simpa only [div_eq_inv_mul] using eventually_nhdsGT_zero_mul_left (inv_pos.2 hθ) h
  have h := (((Complex.tendsto_rpow_mul_re_positiveAxisBesselK_nhdsGT_zero
    (neg_pos.2 hν)).comp hx).const_mul (2 / Real.Gamma ν * (2 * θ) ^ (-(2 * ν)))).sub_const
      (Real.Gamma (-ν) / Real.Gamma ν * (2 * θ) ^ (-(2 * ν)))
  have h0 : 2 / Real.Gamma ν * (2 * θ) ^ (-(2 * ν)) * (Real.Gamma (-ν) / 2) -
      Real.Gamma (-ν) / Real.Gamma ν * (2 * θ) ^ (-(2 * ν)) = 0 := by ring
  rw [h0] at h
  refine (((isLittleO_one_iff ℝ).2 h).mul_isBigO
    (isBigO_refl (fun t : ℝ ↦ t ^ (2 * ν)) (𝓝[>] 0))).congr' ?_ (by simp)
  filter_upwards [hpos] with t ht
  have hpow : (t / θ / 2) ^ ν = t ^ (2 * ν) * (2 * θ) ^ (-(2 * ν)) * (t / θ / 2) ^ (-ν) := by
    have hexp : ν = 2 * ν + -ν := by ring
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.div_rpow ht.le (by positivity),
      div_div, mul_comm θ 2, ← Real.rpow_add (by positivity), ← hexp]
  rw [Function.comp_apply, maternCorrelation_eq_two_div_Gamma_mul ν θ ht.ne', abs_of_pos ht, hpow,
    Complex.ofReal_neg, Complex.positiveAxisBesselK_neg]
  ring

/-- The derivative of the power `t^{2 (ν + 1)}`, with one factor `t` split off. -/
private lemma hasDerivAt_rpow_two_mul_add_one (ν : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t ^ (2 * (ν + 1))) (2 * (ν + 1) * (t * t ^ (2 * ν))) t := by
  refine (Real.hasDerivAt_rpow_const (.inl ht)).congr_deriv ?_
  have he : 2 * (ν + 1) - 1 = 2 * ν + 1 := by ring
  rw [he, Real.rpow_add_one ht, mul_comm t]

/-- The recurrence in the order of the coefficient of the irregular term. For `ν = 0`, `ν = -1` or
`θ = 0` both sides are `0`. -/
private lemma irregularCoeff_add_one (ν θ : ℝ) :
    Real.Gamma (-(ν + 1)) / Real.Gamma (ν + 1) * (2 * θ) ^ (-(2 * (ν + 1))) * (2 * (ν + 1)) =
      -(2 * ν * θ ^ 2)⁻¹ * (Real.Gamma (-ν) / Real.Gamma ν * (2 * θ) ^ (-(2 * ν))) := by
  have hΓ₁ : Real.Gamma (-1) = 0 := by simpa using Real.Gamma_neg_nat_eq_zero 1
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [hΓ₁]
  rcases eq_or_ne (ν + 1) 0 with hν₁ | hν₁
  · obtain rfl : ν = -1 := by linarith
    simp [hΓ₁]
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [Real.zero_rpow, hν₁]
  have hΓ : Real.Gamma (-ν) = -(ν + 1) * Real.Gamma (-(ν + 1)) := by
    rw [← Real.Gamma_add_one (neg_ne_zero.2 hν₁), neg_add, neg_add_cancel_right]
  have hexp : -(2 * (ν + 1)) = -(2 * ν) - (2 : ℕ) := by push_cast; ring
  rw [hΓ, Real.Gamma_add_one hν, hexp, Real.rpow_sub_natCast (mul_ne_zero two_ne_zero hθ)]
  field_simp

/-- **The principal irregular term at an order which is not a positive integer.** Let `θ > 0`, and
let the real number `ν` not be a positive integer. Then, as `t ↓ 0`,
`φ_{ν,θ}(t) = p(t²) + Γ(-ν) / Γ(ν) (2 θ)^{-2 ν} t^{2 ν} + o(t^{2 ν})` for some polynomial `p` of
degree at most `⌊ν⌋₊`, which is `0` for `ν < 0`. If `ν` is `0` or a negative integer, both
`φ_{ν,θ}(t)`, for `t ≠ 0`, and the coefficient `Γ(-ν) / Γ(ν)` are `0`, since `Real.Gamma ν = 0`. -/
theorem exists_maternCorrelation_sub_isLittleO_rpow {ν θ : ℝ} (hν : ∀ n : ℕ, ν ≠ n + 1)
    (hθ : 0 < θ) :
    ∃ p : ℝ[X], p.natDegree ≤ ⌊ν⌋₊ ∧
      (fun t ↦ maternCorrelation ν θ t - p.eval (t ^ 2) -
        Real.Gamma (-ν) / Real.Gamma ν * (2 * θ) ^ (-(2 * ν)) * t ^ (2 * ν)) =o[𝓝[>] 0]
          fun t ↦ t ^ (2 * ν) := by
  let c (ν : ℝ) : ℝ := Real.Gamma (-ν) / Real.Gamma ν * (2 * θ) ^ (-(2 * ν))
  -- induction on `m`, for the orders `ν < m`
  suffices H : ∀ (m : ℕ) (ν : ℝ), (∀ n : ℕ, ν ≠ n + 1) → ν < m → ∃ p ∈ degreeLT ℝ m,
      (fun t ↦ maternCorrelation ν θ t - p.eval (t ^ 2) - c ν * t ^ (2 * ν)) =o[𝓝[>] 0]
        fun t ↦ t ^ (2 * ν) by
    obtain ⟨p, hp, h⟩ := H (⌊ν⌋₊ + 1) ν hν (by exact_mod_cast Nat.lt_floor_add_one ν)
    exact ⟨p, mem_degreeLT_succ_iff_natDegree_le.1 hp, h⟩
  have hbase (m : ℕ) {ν : ℝ} (h0 : ν ≤ 0) : ∃ p ∈ degreeLT ℝ m,
      (fun t ↦ maternCorrelation ν θ t - p.eval (t ^ 2) - c ν * t ^ (2 * ν)) =o[𝓝[>] 0]
        fun t ↦ t ^ (2 * ν) := ⟨0, Submodule.zero_mem _, by
      simpa only [eval_zero, sub_zero] using maternCorrelation_sub_isLittleO_of_nonpos h0 hθ⟩
  intro m
  induction m with
  | zero => exact fun ν _ h0 ↦ hbase 0 (by exact_mod_cast h0.le)
  | succ m ih =>
    intro ν hν hνm
    rcases le_or_gt ν 0 with h0 | h0
    · exact hbase _ h0
    obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + 1 := ⟨ν - 1, (sub_add_cancel ν 1).symm⟩
    obtain ⟨q, hq, hh⟩ := ih μ (fun n h ↦ hν (n + 1) (by rw [h, Nat.cast_add_one]))
      (by push_cast at hνm; linarith)
    have hμ : μ ≠ 0 := by simpa using hν 0
    have h2 : 0 < 2 * (μ + 1) := by positivity
    obtain ⟨p, hp, hpd, hp0⟩ := exists_hasDerivAt_eval_sq
      (continuousAt_maternCorrelation_zero h0 hθ).continuousWithinAt.tendsto hq (-(2 * μ * θ ^ 2)⁻¹)
    refine ⟨p, hp, isLittleO_nhdsGT_of_hasDerivAt
      (f' := fun t ↦ -(2 * μ * θ ^ 2)⁻¹ *
        (t * (maternCorrelation μ θ t - q.eval (t ^ 2) - c μ * t ^ (2 * μ))))
      (g' := fun t ↦ 2 * (μ + 1) * (t * t ^ (2 * μ))) ?_ ?_ ?_ ?_
      ((((isBigO_refl _ _).mul_isLittleO hh).const_mul_left _).const_mul_right h2.ne')⟩
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      refine (((hasDerivAt_maternCorrelation_add_one_of_ne_zero hμ θ ht.ne').sub (hpd t)).sub
        ((hasDerivAt_rpow_two_mul_add_one μ ht.ne').const_mul _)).congr_deriv ?_
      linear_combination -(t * t ^ (2 * μ)) * irregularCoeff_add_one μ θ
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact hasDerivAt_rpow_two_mul_add_one μ ht.ne'
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      positivity
    · simpa [Real.zero_rpow h2.ne'] using hp0.sub
        ((((Real.continuous_rpow_const h2.le).tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
          (c (μ + 1)))

/-- The logarithmic singularity of `K_0` at `0`, with a rescaled argument. -/
private lemma re_positiveAxisBesselK_zero_div_add_log_isLittleO {θ : ℝ} (hθ : 0 < θ) :
    (fun t : ℝ ↦ (Complex.positiveAxisBesselK 0 (t / θ)).re + Real.log t) =o[𝓝[>] 0]
      Real.log := by
  have hlog : (fun _ : ℝ ↦ Real.log θ) =o[𝓝[>] 0] Real.log :=
    isLittleO_const_left.2 (.inr (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))
  have hdiv : (fun t : ℝ ↦ Real.log (t / θ)) =ᶠ[𝓝[>] 0] fun t ↦ Real.log t - Real.log θ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact Real.log_div ht.ne' hθ.ne'
  have hx : Tendsto (fun t : ℝ ↦ t / θ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_iff_eventually.2 fun _ h ↦ by
    simpa only [div_eq_inv_mul] using eventually_nhdsGT_zero_mul_left (inv_pos.2 hθ) h
  have h := ((isLittleO_neg_right.1
    Complex.re_positiveAxisBesselK_zero_isEquivalent_neg_log.isLittleO).comp_tendsto
      hx).trans_isBigO (hdiv.trans_isBigO ((isBigO_refl _ _).sub hlog.isBigO))
  refine (h.add hlog).congr' ?_ EventuallyEq.rfl
  filter_upwards [hdiv] with t ht
  simp only [Function.comp_apply, Pi.sub_apply, ht]
  ring

/-- Near `0`, the logarithm is at most `-1` and dominates `2 (n + 1) log t + 1`. -/
private lemma eventually_log_le (n : ℕ) : ∀ᶠ t : ℝ in 𝓝[>] 0,
    Real.log t ≤ -1 ∧ 2 * (n + 1) * Real.log t + 1 ≤ Real.log t := by
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with t ht
  refine ⟨ht, ?_⟩
  have h : (n : ℝ) * Real.log t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)
  linarith

/-- Near `0`, `t^{2 n + 1} log t` is dominated by minus the derivative of `t^{2 (n + 1)} log t`. -/
private lemma isBigO_deriv_pow_mul_log (n : ℕ) :
    (fun t : ℝ ↦ t ^ (2 * n + 1) * Real.log t) =O[𝓝[>] 0]
      fun t ↦ -((2 * (n + 1) * Real.log t + 1) * t ^ (2 * n + 1)) := by
  refine .of_bound 1 ?_
  filter_upwards [eventually_log_le n] with t ht
  rw [norm_neg, one_mul, norm_mul, norm_mul, mul_comm,
    Real.norm_of_nonpos (by linarith : Real.log t ≤ 0),
    Real.norm_of_nonpos (by linarith : 2 * (n + 1) * Real.log t + 1 ≤ 0)]
  gcongr
  exact ht.2

/-- The induction step for the logarithmic term: if the factor
`k(t) = 2^{-n} / Γ(n + 1) x^n K_n(x)`, `x = |t| / θ`, of the derivative
`φ_{n+1,θ}'(t) = -(t / θ²) k(t)` is `q(t²) + c t^{2 n} log t + o(t^{2 n} log t)`, then
`φ_{n+1,θ}(t)` is `p(t²) - c / (2 (n + 1) θ²) t^{2 (n + 1)} log t + o(t^{2 (n + 1)} log t)`. -/
private lemma exists_maternCorrelation_sub_isLittleO_of_deriv (n : ℕ) (θ : ℝ) {c : ℝ} {m : ℕ}
    {q : ℝ[X]} (hq : q ∈ degreeLT ℝ m)
    (hh : (fun t ↦ 2 ^ (-(n : ℝ)) / Real.Gamma (n + 1) * (|t| / θ) ^ (n : ℝ) *
      (Complex.positiveAxisBesselK (n : ℝ) (|t| / θ)).re - q.eval (t ^ 2) -
        c * (t ^ (2 * n) * Real.log t)) =o[𝓝[>] 0] fun t ↦ t ^ (2 * n) * Real.log t) :
    ∃ p ∈ degreeLT ℝ (m + 1), (fun t ↦ maternCorrelation (n + 1) θ t - p.eval (t ^ 2) -
      -(c / (2 * (n + 1) * θ ^ 2)) * (t ^ (2 * (n + 1)) * Real.log t)) =o[𝓝[>] 0]
        fun t ↦ t ^ (2 * (n + 1)) * Real.log t := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (maternCorrelation (n + 1) θ) (𝓝[>] 0) (𝓝 L) := by
    rcases le_or_gt θ 0 with hθ | hθ
    · exact ⟨0, tendsto_const_nhds.congr' (hpos.mono fun t ht ↦
        (maternCorrelation_of_nonpos _ hθ ht.ne').symm)⟩
    · exact ⟨_, (continuousAt_maternCorrelation_zero (by positivity) hθ).continuousWithinAt⟩
  obtain ⟨p, hp, hpd, hp0⟩ := exists_hasDerivAt_eval_sq hL hq (-(θ ^ 2)⁻¹)
  have hG : ∀ᶠ t : ℝ in 𝓝[>] 0, HasDerivAt (fun t : ℝ ↦ t ^ (2 * (n + 1)) * Real.log t)
      ((2 * (n + 1) * Real.log t + 1) * t ^ (2 * n + 1)) t := by
    filter_upwards [hpos] with t ht
    refine ((hasDerivAt_pow (2 * (n + 1)) t).mul (Real.hasDerivAt_log ht.ne')).congr_deriv ?_
    have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [hsub, mul_add_one 2 n, pow_add, pow_add]
    push_cast
    field_simp
  have hG' := isBigO_deriv_pow_mul_log n
  have hlog : (fun _ : ℝ ↦ (1 : ℝ)) =o[𝓝[>] 0] Real.log :=
    isLittleO_const_left.2 (.inr (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))
  have hone := ((isBigO_refl (fun t : ℝ ↦ t ^ (2 * n + 1)) _).mul_isLittleO hlog).trans_isBigO hG'
  simp only [mul_one] at hone
  refine ⟨p, hp, isLittleO_neg_right.1 (isLittleO_nhdsGT_of_hasDerivAt
    (f' := fun t ↦ -(θ ^ 2)⁻¹ * (t * (2 ^ (-(n : ℝ)) / Real.Gamma (n + 1) * (|t| / θ) ^ (n : ℝ) *
      (Complex.positiveAxisBesselK (n : ℝ) (|t| / θ)).re - q.eval (t ^ 2) -
        c * (t ^ (2 * n) * Real.log t))) + c / (2 * (n + 1) * θ ^ 2) * t ^ (2 * n + 1))
    ((hpos.and hG).mono fun t ht ↦ (((hasDerivAt_maternCorrelation_add_one n θ ht.1.ne').sub
      (hpd t)).sub (ht.2.const_mul _)).congr_deriv ?_)
    (hG.mono fun t ht ↦ ht.neg) ?_ ?_ ?_)⟩
  · have hc : c / (2 * (n + 1) * θ ^ 2) * (2 * (n + 1)) = (θ ^ 2)⁻¹ * c := by
      field_simp
    linear_combination (t ^ (2 * n + 1) * Real.log t) * hc
  · filter_upwards [hpos, eventually_log_le n] with t ht hl
    exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  · have hG₀ : Tendsto (fun t : ℝ ↦ t ^ (2 * (n + 1)) * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.rpow_natCast, mul_comm] using
        tendsto_log_mul_rpow_nhdsGT_zero (r := (2 * (n + 1) : ℕ)) (by positivity)
    simpa using hp0.sub (hG₀.const_mul (-(c / (2 * (n + 1) * θ ^ 2))))
  · refine ((IsLittleO.trans_isBigO ?_ hG').const_mul_left _).add (hone.const_mul_left _)
    exact ((isBigO_refl (fun t : ℝ ↦ t) _).mul_isLittleO hh).congr_right fun t ↦ by ring

/-- **The principal irregular term at positive integer order.** For a natural number `n` and
`θ > 0`, as `t ↓ 0`, `φ_{n+1,θ}(t)` is `p(t²)`, for some polynomial `p` of degree at most `n`, plus
`2 (-1)^n / (n! (n + 1)! (2 θ)^{2 (n + 1)}) t^{2 (n + 1)} log t + o(t^{2 (n + 1)} log t)`. -/
theorem exists_maternCorrelation_sub_isLittleO_pow_mul_log (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      (fun t ↦ maternCorrelation (n + 1) θ t - p.eval (t ^ 2) -
        2 * (-1) ^ n / (n ! * (n + 1)! * (2 * θ) ^ (2 * (n + 1))) *
          (t ^ (2 * (n + 1)) * Real.log t)) =o[𝓝[>] 0]
          fun t ↦ t ^ (2 * (n + 1)) * Real.log t := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  simp only [← mem_degreeLT_succ_iff_natDegree_le]
  induction n with
  | zero =>
    obtain ⟨p, hp, h⟩ := exists_maternCorrelation_sub_isLittleO_of_deriv 0 θ (c := -1)
      (Submodule.zero_mem (degreeLT ℝ 0)) <| by
        refine (re_positiveAxisBesselK_zero_div_add_log_isLittleO hθ).congr' ?_ ?_
        · filter_upwards [hpos] with t ht
          simp [abs_of_pos ht]
        · simp
    refine ⟨p, hp, h.congr_left fun t ↦ ?_⟩
    simp only [Nat.cast_zero, Nat.factorial, pow_zero, zero_add, mul_one, mul_pow, Nat.cast_one]
    ring
  | succ n ih =>
    obtain ⟨q, hq, hh⟩ := ih
    obtain ⟨p, hp, h⟩ := exists_maternCorrelation_sub_isLittleO_of_deriv (n + 1) θ
      (c := (2 * (n + 1) : ℝ)⁻¹ * (2 * (-1) ^ n / (n ! * (n + 1)! * (2 * θ) ^ (2 * (n + 1)))))
      ((degreeLT ℝ _).smul_mem (2 * (n + 1) : ℝ)⁻¹ hq) <| by
        refine (hh.const_mul_left (2 * (n + 1) : ℝ)⁻¹).congr' ?_ EventuallyEq.rfl
        filter_upwards [hpos] with t ht
        -- the derivative factor of order `n + 1` is `φ_{n+1,θ}(t) / (2 (n + 1))`
        rw [maternCorrelation_of_ne_zero _ _ ht.ne', Nat.cast_add_one,
          Real.Gamma_add_one n.cast_add_one_ne_zero, sub_eq_neg_add 1,
          Real.rpow_add_one two_ne_zero, eval_smul, smul_eq_mul]
        simp only [div_eq_mul_inv, mul_inv]
        ring
    refine ⟨p, hp, ?_⟩
    push_cast at h ⊢
    refine h.congr_left fun t ↦ ?_
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    field_simp
    ring

/-- **Principal irregular term, `ν ∉ ℕ`.** For `ν, θ > 0` with `ν` not an integer, the Matérn
correlation is, as `t ↓ 0`, a polynomial of degree at most `⌊ν⌋` in `t²` plus a nonzero multiple of
`t^{2 ν}`, up to `o(t^{2 ν})`. -/
theorem maternCorrelation_principalIrregularTerm {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ)
    (hνn : ∀ n : ℕ, ν ≠ n) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ p : ℝ[X], p.natDegree ≤ ⌊ν⌋₊ ∧
      (fun t ↦ maternCorrelation ν θ t - p.eval (t ^ 2) - c * t ^ (2 * ν)) =o[𝓝[>] 0]
        fun t ↦ t ^ (2 * ν) := by
  refine ⟨_, mul_ne_zero (div_ne_zero (Real.Gamma_ne_zero fun m h ↦ hνn m (neg_inj.1 h))
    (Real.Gamma_pos_of_pos hν).ne') (Real.rpow_pos_of_pos (by positivity) _).ne',
    exists_maternCorrelation_sub_isLittleO_rpow (fun n ↦ by exact_mod_cast hνn (n + 1)) hθ⟩

/-- **Principal irregular term, `ν = n ∈ ℕ`, `n ≥ 1`.** For `θ > 0`, the Matérn correlation of order
`n` is, as `t ↓ 0`, a polynomial of degree at most `n` in `t²` plus a nonzero multiple of
`t^{2 n} log t`, up to `o(t^{2 n} log t)`. -/
theorem maternCorrelation_principalIrregularTerm_natCast {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ p : ℝ[X], p.natDegree ≤ n ∧
      (fun t ↦ maternCorrelation n θ t - p.eval (t ^ 2) - c * t ^ (2 * n) * Real.log t)
        =o[𝓝[>] 0] fun t ↦ t ^ (2 * n) * Real.log t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨p, hp, h⟩ := exists_maternCorrelation_sub_isLittleO_pow_mul_log m hθ
  refine ⟨2 * (-1) ^ m / (m ! * (m + 1)! * (2 * θ) ^ (2 * (m + 1))), ?_, p, hp.trans m.le_succ, ?_⟩
  · exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
      (by positivity)
  · simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using h

end TauCeti
