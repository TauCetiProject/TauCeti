/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Saddle.Summand
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.SpecialFunctions.Gaussian.PolynomialLatticeSum
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Probability.Distributions.Gaussian.FormalGaussian

/-!
# The radial expansion of a Nahm sum at a root of unity

Let `D = (A, B, C)` be a real analytic Nahm datum with `N` variables, positive solution `x` of the
Nahm equations of `A` and Rogers value `Λ`. Let `θ` be a real number for which `ζ = e(θ)` is a
primitive `m`-th root of unity. This file proves asymptotic expansions to all orders of the Nahm sum
`f_{A,B,C}(θ + i ε / (2π m))` as `ε → 0⁺`.

For a residue class `r` modulo a multiple `M` of `m` on which the phase `e(Q(n) θ)` is constant, the
sum of the terms with index `n ≡ r` satisfies

`exp (-Λ / (m ε)) ∑_{n ≡ r} e(Q(n) τ) / ∏ i, (q; q)_{n i} ∼ M ^ (-N) S_r(ε)`,

with the power series

`S_r(ε) = χ ^ N e(Q(r) θ) κ_r det (H / m) ^ (-1/2) I_r(ε)`, `H = A + diag (x / (1 - x))`,

where `χ` is the Dedekind phase of `ζ`, `κ_r` is the constant `TauCeti.nahmSaddleConstant`, and
`I_r` is the integral of the saddle series `TauCeti.nahmSaddleSeries` against the normalised
Gaussian with quadratic matrix `H / m`. The coefficients of the odd powers of `√ε` integrate to
zero. If `M` is a period of the phase, the Nahm sum itself is the sum over all classes. For rational
data and `θ = a / m` there is always such an `M`. For `θ = 0` there is one class and no condition on
the datum, and the expansion begins with the positive constant `K_{A,B}`.

The expansions are additive: the error of the truncation below `ε ^ K` is `O(ε ^ K)`. Nothing is
divided by the sum over the classes, whose terms may cancel. This happens for `A = 1`, `B = 0`,
`C = 0` and `θ = 1 / 3`.

## Main definitions

* `TauCeti.nahmSaddleGaussianSeries D m ζ k`: the series `I_k`.
* `TauCeti.nahmRadialClassSeries D m θ r`: the series `S_r`.

## Main results

* `TauCeti.isBigO_exp_neg_mul_tsum_nahmSummand_sub`: the expansion for a residue class.
* `TauCeti.isBigO_exp_neg_mul_analyticNahmSum_add_sub`: the expansion of the Nahm sum at a root of
  unity, for real data and a period `M` of the phase.
* `TauCeti.isBigO_exp_neg_mul_analyticNahmSum_toReal_sub`: the expansion at `a / m` for rational
  data, with the period `M = 2 m d` for a denominator `d` of the quadratic exponent.
* `TauCeti.isBigO_exp_neg_mul_analyticNahmSum_sub_sum`: the expansion on the imaginary axis, for all
  real data.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, Theorem 3.1, Remark 3.2 and §4.3.
* M. Vlasenko and S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), 617–642; arXiv:1104.4008, Theorem 2.3.
-/

public section

open Asymptotics Complex Filter Finset Matrix
open scoped PowerSeries Real Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {ζ : ℂ}

/-! ### The coefficient series -/

/-- The power series `I_k(ε) = ∑ p, ⟨P_{k,2p}⟩ ε ^ p`, where `∑ p, P_{k,p}(v) t ^ p` is the saddle
series `TauCeti.nahmSaddleSeries` and `⟨P⟩` is the mean of `P(v)` for the Gaussian weight
`exp (-vᵀHv / (2m))`, with `H` the Hessian at the positive solution. The mean is taken as a value of
the formal Gaussian functional, whose covariance matrix is `(H / m)⁻¹`. -/
noncomputable def nahmSaddleGaussianSeries (D : NahmDatum ℝ ι) (m : ℕ) (ζ : ℂ) (k : ι → ℕ) : ℂ⟦X⟧ :=
  .mk fun p ↦ (((m : ℝ)⁻¹ • nahmHessian D.A (nahmSolution D.A))⁻¹.map ofReal).formalGaussian
    (PowerSeries.coeff (2 * p) (nahmSaddleSeries D m ζ k))

@[simp]
theorem coeff_nahmSaddleGaussianSeries (D : NahmDatum ℝ ι) (m : ℕ) (ζ : ℂ) (k : ι → ℕ) (p : ℕ) :
    PowerSeries.coeff p (nahmSaddleGaussianSeries D m ζ k) =
      (((m : ℝ)⁻¹ • nahmHessian D.A (nahmSolution D.A))⁻¹.map ofReal).formalGaussian
        (PowerSeries.coeff (2 * p) (nahmSaddleSeries D m ζ k)) :=
  PowerSeries.coeff_mk ..

/-- The series `I_k` has constant term `1`. -/
@[simp]
theorem constantCoeff_nahmSaddleGaussianSeries (D : NahmDatum ℝ ι) (m : ℕ) (ζ : ℂ) (k : ι → ℕ) :
    PowerSeries.constantCoeff (nahmSaddleGaussianSeries D m ζ k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_nahmSaddleGaussianSeries, mul_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_nahmSaddleSeries,
    formalGaussian_one]

/-- The series `I_k` depends only on `k` modulo `m`. -/
theorem nahmSaddleGaussianSeries_mod (D : NahmDatum ℝ ι) (hζ : ζ ^ m = 1) (k : ι → ℕ) :
    nahmSaddleGaussianSeries D m ζ (fun i ↦ k i % m) = nahmSaddleGaussianSeries D m ζ k := by
  ext p
  simp only [coeff_nahmSaddleGaussianSeries, nahmSaddleSeries_mod D k hζ]

/-- The power series `S_r(ε) = χ ^ N e(Q(r) θ) κ_r det (H / m) ^ (-1/2) I_r(ε)`, where `χ` is the
Dedekind phase of `ζ = e(θ)`, `Q` is the quadratic exponent, `κ_r` is `TauCeti.nahmSaddleConstant`
and `I_r` is `TauCeti.nahmSaddleGaussianSeries`. If `M` is a multiple of `m` and `e(Q(n) θ)` is
constant for `n ≡ r` modulo `M`, then `M ^ (-N) S_r(ε)` is the asymptotic expansion of
`exp (-Λ / (m ε))` times the sum of the terms of the Nahm sum in this class
(`TauCeti.isBigO_exp_neg_mul_tsum_nahmSummand_sub`). -/
noncomputable def nahmRadialClassSeries (D : NahmDatum ℝ ι) (m : ℕ) (θ : ℝ) (r : ι → ℕ) : ℂ⟦X⟧ :=
  PowerSeries.C (dedekindPhase m (cexp (2 * π * I * θ)) ^ Fintype.card ι *
    cexp (2 * π * I * (quadraticExponent D.A D.B D.C (fun i ↦ (r i : ℝ)) : ℝ) * θ) *
      nahmSaddleConstant D m (cexp (2 * π * I * θ)) r *
        (((m : ℝ)⁻¹ • nahmHessian D.A (nahmSolution D.A)).det ^ (-(1 / 2) : ℝ) : ℝ)) *
    nahmSaddleGaussianSeries D m (cexp (2 * π * I * θ)) r

theorem nahmRadialClassSeries_def (D : NahmDatum ℝ ι) (m : ℕ) (θ : ℝ) (r : ι → ℕ) :
    nahmRadialClassSeries D m θ r =
      PowerSeries.C (dedekindPhase m (cexp (2 * π * I * θ)) ^ Fintype.card ι *
        cexp (2 * π * I * (quadraticExponent D.A D.B D.C (fun i ↦ (r i : ℝ)) : ℝ) * θ) *
          nahmSaddleConstant D m (cexp (2 * π * I * θ)) r *
            (((m : ℝ)⁻¹ • nahmHessian D.A (nahmSolution D.A)).det ^ (-(1 / 2) : ℝ) : ℝ)) *
        nahmSaddleGaussianSeries D m (cexp (2 * π * I * θ)) r :=
  (rfl)

/-! ### Sums over the window -/

/-- The quadratic matrix `H / m` of the Gaussian is positive definite. -/
private theorem posDef_inv_smul_nahmHessian (D : NahmDatum ℝ ι) (hm : m ≠ 0) :
    ((m : ℝ)⁻¹ • nahmHessian D.A (nahmSolution D.A)).PosDef :=
  (posDef_nahmHessian D.posDef fun i ↦
    ⟨nahmSolution_nonneg D.A i, (nahmSolution_lt_one D.A i).le⟩).smul (by positivity)

/-- The sum of a polynomial Gaussian over the points of a residue class in the window is a Gaussian
integral up to `O(ε ^ K)`. -/
private theorem isBigO_sum_eval_mul_exp_sub (D : NahmDatum ℝ ι) {G : Matrix ι ι ℝ}
    (hG : G.PosDef) (P : MvPolynomial ι ℂ) {M : ℕ} (hM : M ≠ 0) (r : ι → ℕ)
    {S : ℝ → Finset (ι → ℕ)}
    (hS : ∀ ε, 0 < ε → ∀ l, l ∈ S ε ↔ ‖nahmSaddleVariable D.A ε (r + M • l)‖ ≤ ε ^ (-(1 / 6) : ℝ))
    (K : ℕ) :
    (fun ε : ℝ ↦ ((M : ℂ) * √ε) ^ Fintype.card ι * ∑ l ∈ S ε,
        MvPolynomial.eval (fun i ↦ (nahmSaddleVariable D.A ε (r + M • l) i : ℂ)) P *
          Real.exp (-(nahmSaddleVariable D.A ε (r + M • l) ⬝ᵥ
            G *ᵥ nahmSaddleVariable D.A ε (r + M • l)) / 2) -
      ((2 * π) ^ ((Fintype.card ι : ℝ) / 2) * G.det ^ (-(1 / 2) : ℝ) : ℝ) *
        (G⁻¹.map ofReal).formalGaussian P) =O[𝓝[>] 0] fun ε ↦ ε ^ K := by
  have hM' : (0 : ℝ) < M := by positivity
  have hx := nahmEq_nahmSolution D.posDef
  have key := (hG.smul hM').isBigO_tsum_nat_indicator_eval_mul_cexp_sub_integral P hM'
    (a := 1 / 6) (by norm_num) (fun i ↦ (r i : ℝ)) (s := fun i ↦ -Real.log (nahmSolution D.A i))
    (fun i ↦ neg_pos.2 (Real.log_neg (hx.pos i) (hx.lt_one i))) (.of_forall fun _ ↦ subset_rfl) K
  have hexp (v : ι → ℝ) : -((v ⬝ᵥ (((M : ℝ) • G) *ᵥ v) : ℝ) : ℂ) / (2 * (M : ℝ)) =
      -((v ⬝ᵥ (G *ᵥ v) : ℝ) : ℂ) / 2 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    push_cast
    field_simp
  simp only [hexp, hG.integral_eval_mul_cexp_neg_half_quadratic] at key
  refine key.congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hv (l : ι → ℕ) : (fun i ↦ √ε * (r i + M * l i - -Real.log (nahmSolution D.A i) / ε)) =
      nahmSaddleVariable D.A ε (r + M • l) := by
    ext i
    simp [neg_div]
  simp only [hv]
  congr 1
  rw [tsum_eq_sum (s := S ε) fun l hl ↦ Set.indicator_of_notMem
    (fun h ↦ hl ((hS ε hε l).2 (mem_closedBall_zero_iff.1 h))) _]
  push_cast
  congr 1
  refine sum_congr rfl fun l hl ↦ ?_
  rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 ((hS ε hε l).1 hl))]

omit [DecidableEq ι] in
/-- Truncating the expansion of the remaining exponential changes its sum over the points of a
residue class in the window, with Gaussian weights, by `O(√ε ^ L)`. -/
private theorem isBigO_sum_nahmSaddleRemainder_sub (D : NahmDatum ℝ ι) (hζ : IsPrimitiveRoot ζ m)
    (hm : m ≠ 0) {G : Matrix ι ι ℝ} (hG : G.PosDef) {M : ℕ} (hM : M ≠ 0) (r : ι → ℕ)
    {S : ℝ → Finset (ι → ℕ)}
    (hS : ∀ ε, 0 < ε → ∀ l, l ∈ S ε ↔ ‖nahmSaddleVariable D.A ε (r + M • l)‖ ≤ ε ^ (-(1 / 6) : ℝ))
    (L : ℕ) :
    (fun ε : ℝ ↦ (√ε : ℂ) ^ Fintype.card ι * ∑ l ∈ S ε,
      (nahmSaddleRemainder D m ζ r (fun i ↦ nahmSaddleVariable D.A ε (r + M • l) i) √ε -
        ∑ p ∈ range L, MvPolynomial.eval (fun i ↦ (nahmSaddleVariable D.A ε (r + M • l) i : ℂ))
          (PowerSeries.coeff p (nahmSaddleSeries D m ζ r)) * (√ε : ℂ) ^ p) *
            Real.exp (-(nahmSaddleVariable D.A ε (r + M • l) ⬝ᵥ
              G *ᵥ nahmSaddleVariable D.A ε (r + M • l)) / 2)) =O[𝓝[>] 0] fun ε ↦ √ε ^ L := by
  classical
  obtain ⟨C, hC⟩ := exists_eventually_tsum_norm_nahmSaddleRemainder_sub_sum_le D hζ hm hG
    (a := 1 / 6) le_rfl L
  let e : (ι → ℕ) ↪ (ι → ℤ) := ⟨fun l i ↦ ((r + M • l) i : ℕ), fun l l' h ↦ funext fun i ↦ by
    simpa [hM] using congrFun h i⟩
  have he (l : ι → ℕ) (i : ι) : (e l i : ℝ) = ((r + M • l) i : ℕ) := Int.cast_natCast _
  refine .of_bound C ?_
  filter_upwards [hC, self_mem_nhdsWithin] with ε hC hε
  set v : (ι → ℤ) → ι → ℝ := fun z i ↦ √ε * (Real.log (nahmSolution D.A i) / ε) + √ε * z i
  have hv (l : ι → ℕ) : v (e l) = nahmSaddleVariable D.A ε (r + M • l) := by
    ext i
    simp only [v, he, nahmSaddleVariable_apply]
    ring
  set g : (ι → ℝ) → ℂ := fun v ↦ nahmSaddleRemainder D m ζ r (fun i ↦ v i) √ε -
    ∑ p ∈ range L, MvPolynomial.eval (fun i ↦ (v i : ℂ))
      (PowerSeries.coeff p (nahmSaddleSeries D m ζ r)) * (√ε : ℂ) ^ p
  have key : √ε ^ Fintype.card ι * ∑' z : ((S ε).map e : Finset (ι → ℤ)),
      ‖g (v z)‖ * Real.exp (-(v z ⬝ᵥ G *ᵥ v z) / 2) ≤ C * √ε ^ L :=
    (hC (fun _ ↦ r) _ v (fun _ _ ↦ rfl) ((S ε).map e) fun z hz ↦ by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hz)
      rw [hv]
      exact (hS ε hε l).1 hl).2
  rw [Finset.tsum_subtype ((S ε).map e) fun z ↦ ‖g (v z)‖ * Real.exp (-(v z ⬝ᵥ G *ᵥ v z) / 2),
    sum_map] at key
  simp only [hv] at key
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ε),
    Real.norm_of_nonneg (by positivity : 0 ≤ √ε ^ L)]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)) key
  refine sum_congr rfl fun l _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The sum of the remaining exponentials over the points of a residue class in the window, with
Gaussian weights. -/
private theorem isBigO_sum_nahmSaddleRemainder_mul_exp_sub (D : NahmDatum ℝ ι)
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) {G : Matrix ι ι ℝ}
    (hG : G = (m : ℝ)⁻¹ • nahmHessian D.A (nahmSolution D.A)) {M : ℕ} (hM : M ≠ 0) (r : ι → ℕ)
    {S : ℝ → Finset (ι → ℕ)}
    (hS : ∀ ε, 0 < ε → ∀ l, l ∈ S ε ↔ ‖nahmSaddleVariable D.A ε (r + M • l)‖ ≤ ε ^ (-(1 / 6) : ℝ))
    (K : ℕ) :
    (fun ε : ℝ ↦ ((M : ℂ) * √ε) ^ Fintype.card ι * ∑ l ∈ S ε,
        nahmSaddleRemainder D m ζ r (fun i ↦ nahmSaddleVariable D.A ε (r + M • l) i) √ε *
          Real.exp (-(nahmSaddleVariable D.A ε (r + M • l) ⬝ᵥ
            G *ᵥ nahmSaddleVariable D.A ε (r + M • l)) / 2) -
      ((2 * π) ^ ((Fintype.card ι : ℝ) / 2) * G.det ^ (-(1 / 2) : ℝ) : ℝ) *
        ∑ p ∈ range K, PowerSeries.coeff p (nahmSaddleGaussianSeries D m ζ r) * (ε : ℂ) ^ p)
      =O[𝓝[>] 0] fun ε ↦ ε ^ K := by
  have hG' : G.PosDef := hG ▸ posDef_inv_smul_nahmHessian D hm
  set P := fun p ↦ PowerSeries.coeff p (nahmSaddleSeries D m ζ r)
  have hsqrt (p : ℕ) : (fun ε : ℝ ↦ (√ε : ℂ) ^ p) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦ (√ε : ℂ) ^ p).tendsto 0).isBigO_one ℝ
      |>.mono nhdsWithin_le_nhds
  have h₁ := (isBigO_sum_nahmSaddleRemainder_sub D hζ hm hG' hM r hS (2 * K)).const_mul_left
    ((M : ℂ) ^ Fintype.card ι)
  have h₂ := IsBigO.fun_sum fun p (_ : p ∈ range (2 * K)) ↦
    (((hsqrt p).mul (isBigO_sum_eval_mul_exp_sub D hG' (P p) hM r hS K)).congr_right
      fun ε ↦ one_mul _)
  refine ((h₁.congr' .rfl ?_).add h₂).congr' ?_ .rfl
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [pow_mul, Real.sq_sqrt (le_of_lt hε)]
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (√ε : ℂ) ^ 2 = ε := by rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hε)]
  -- The Gaussian functional vanishes on the coefficients of odd degree in `√ε`.
  have hodd : ∑ p ∈ range (2 * K), (G⁻¹.map ofReal).formalGaussian (P p) * (√ε : ℂ) ^ p =
      ∑ p ∈ range K, (G⁻¹.map ofReal).formalGaussian (P (2 * p)) * (ε : ℂ) ^ p := by
    rw [sum_range_two_mul, add_eq_left.2 (sum_eq_zero fun p _ ↦ ?_)]
    · simp only [pow_mul, hε']
    · rw [formalGaussian_coeff_nahmSaddleSeries_of_odd D m ζ r _ (odd_two_mul_add_one p), zero_mul]
  simp only [coeff_nahmSaddleGaussianSeries, ← hG]
  rw [← hodd]
  simp only [sub_mul, mul_sub, sum_sub_distrib, sum_mul, mul_sum, mul_pow]
  rw [sum_comm (s := S ε)]
  refine (congrArg₂ (· + ·) (congrArg₂ (· - ·) (sum_congr rfl fun l _ ↦ ?_)
    (sum_congr rfl fun p _ ↦ sum_congr rfl fun l _ ↦ ?_))
      (congrArg₂ (· - ·) rfl (sum_congr rfl fun p _ ↦ ?_))).trans (sub_add_sub_cancel _ _ _) <;>
    ring

/-! ### The expansion for a residue class -/

/-- An expansion of `x F ^ N` with bounded main term is an expansion of `x` if `F` is `1` up to
`O(ε ^ (K + 1))`. -/
private theorem isBigO_sub_of_mul_pow {x F A : ℝ → ℂ} {K N : ℕ}
    (hF : (fun ε ↦ F ε - 1) =O[𝓝[>] 0] fun ε : ℝ ↦ ε ^ (K + 1))
    (hA : A =O[𝓝[>] 0] fun _ ↦ (1 : ℝ))
    (h : (fun ε ↦ x ε * F ε ^ N - A ε) =O[𝓝[>] 0] fun ε : ℝ ↦ ε ^ K) :
    (fun ε ↦ x ε - A ε) =O[𝓝[>] 0] fun ε : ℝ ↦ ε ^ K := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 1) :=
    tendsto_sub_nhds_zero_iff.1 (hF.trans_tendsto (by simpa using hid.pow (K + 1)))
  have hpow : (fun ε ↦ F ε ^ N - 1) =O[𝓝[>] 0] fun ε : ℝ ↦ ε ^ K := by
    have h₁ := (differentiableAt_pow (𝕜 := ℂ) (x := 1) N).isBigO_sub.comp_tendsto hlim
    simp only [Function.comp_def, one_pow] at h₁
    refine (h₁.trans hF).trans ?_
    simpa [pow_succ] using (isBigO_refl (fun ε : ℝ ↦ ε ^ K) _).mul (hid.isBigO_one ℝ)
  -- `x - A = ((x F ^ N - A) - A (F ^ N - 1)) (F ^ N)⁻¹`
  refine (((h.sub ((hA.mul hpow).congr_right fun _ ↦ one_mul _)).mul
    (((hlim.pow N).inv₀ (by simp)).isBigO_one ℝ)).congr_right fun _ ↦ mul_one _).congr' ?_ .rfl
  filter_upwards [hlim.eventually_ne one_ne_zero] with ε hε
  field_simp
  ring

/-- The terms of a residue class on which the phase of the numerator is constant, multiplied by a
power of the normalised Euler product, in terms of the remaining exponential. -/
private theorem exp_neg_mul_sum_nahmSummand_mul_pow (D : NahmDatum ℝ ι)
    (hm : m ≠ 0) {θ : ℝ} (hζ : cexp (2 * π * I * θ) = ζ) (hζm : ζ ^ m = 1) {G : Matrix ι ι ℝ}
    (hG : G = (m : ℝ)⁻¹ • nahmHessian D.A (nahmSolution D.A)) {M : ℕ} (hmM : m ∣ M) (r : ι → ℕ)
    (hr : ∀ l : ι → ℕ,
      cexp (2 * π * I * (quadraticExponent D.A D.B D.C fun i ↦ ((r + M • l) i : ℝ) : ℝ) * θ) =
        cexp (2 * π * I * (quadraticExponent D.A D.B D.C fun i ↦ (r i : ℝ) : ℝ) * θ))
    {ε : ℝ} (hε : 0 < ε) (S : Finset (ι → ℕ)) :
    (Real.exp (-(nahmRogersValue D.A / (m * ε))) : ℂ) *
        (∑ l ∈ S, nahmSummand D (r + M • l) (θ + I * ((ε / (2 * π * m) : ℝ) : ℂ))) *
        (dedekindPhase m ζ *
          ((√(ε / (2 * π)) * Real.exp (π ^ 2 / (6 * m * ε) - ε / (24 * m)) : ℝ) : ℂ) *
            ∏' j : ℕ, (1 - (ζ * (Real.exp (-(ε / m)) : ℂ)) ^ (j + 1))) ^ Fintype.card ι =
      dedekindPhase m ζ ^ Fintype.card ι *
        cexp (2 * π * I * (quadraticExponent D.A D.B D.C fun i ↦ (r i : ℝ) : ℝ) * θ) *
        nahmSaddleConstant D m ζ r * ((√(ε / (2 * π)) : ℂ) ^ Fintype.card ι *
          ∑ l ∈ S,
            nahmSaddleRemainder D m ζ r (fun i ↦ nahmSaddleVariable D.A ε (r + M • l) i) √ε *
              Real.exp (-(nahmSaddleVariable D.A ε (r + M • l) ⬝ᵥ
                G *ᵥ nahmSaddleVariable D.A ε (r + M • l)) / 2)) := by
  have hmod (l : ι → ℕ) : (fun i ↦ (r + M • l) i % m) = fun i ↦ r i % m := funext fun i ↦ by
    obtain ⟨d, rfl⟩ := hmM
    simp [mul_assoc]
  have hκ (l : ι → ℕ) : nahmSaddleConstant D m ζ (r + M • l) = nahmSaddleConstant D m ζ r := by
    rw [← nahmSaddleConstant_mod D hζm, hmod, nahmSaddleConstant_mod D hζm]
  have hR (l : ι → ℕ) : nahmSaddleRemainder D m ζ (r + M • l) = nahmSaddleRemainder D m ζ r := by
    rw [← nahmSaddleRemainder_mod D hζm, hmod, nahmSaddleRemainder_mod D hζm]
  have hre : ((θ : ℂ) + I * ((ε / (2 * π * m) : ℝ) : ℂ)).re = θ := by
    simp [- ofReal_div]
  have hterm (l : ι → ℕ) :=
    nahmSummand_mul_pow_eq D hm hε (τ := θ + I * ((ε / (2 * π * m) : ℝ) : ℂ))
      (by rw [add_im, ofReal_im, I_mul_im, ofReal_re, zero_add]) (by rw [hre, hζ, hζm]) (r + M • l)
  simp only [hre, hζ, hr, hκ, hR] at hterm
  have hexp (v : ι → ℝ) : cexp (-((v ⬝ᵥ nahmHessian D.A (nahmSolution D.A) *ᵥ v : ℝ) : ℂ) /
      (2 * m)) = Real.exp (-(v ⬝ᵥ G *ᵥ v) / 2) := by
    rw [hG, smul_mulVec, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 1
    field_simp
  have hE : (Real.exp (-(nahmRogersValue D.A / (m * ε))) : ℂ) *
      cexp (nahmRogersValue D.A / (m * ε)) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    simp
  rw [mul_assoc, sum_mul]
  simp only [hterm, hexp, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_pow]
  linear_combination (cexp (2 * π * I * (quadraticExponent D.A D.B D.C fun i ↦ (r i : ℝ) : ℝ) * θ) *
    dedekindPhase m ζ ^ Fintype.card ι * (√(ε / (2 * π)) : ℂ) ^ Fintype.card ι *
      nahmSaddleConstant D m ζ r * Real.exp (-(nahmSaddleVariable D.A ε (r + M • l) ⬝ᵥ
        G *ᵥ nahmSaddleVariable D.A ε (r + M • l)) / 2) *
          nahmSaddleRemainder D m ζ r (fun i ↦ nahmSaddleVariable D.A ε (r + M • l) i) √ε) * hE

/-- The expansion of the sum of the terms of a residue class in the window. -/
private theorem isBigO_sum_nahmSummand_sub (D : NahmDatum ℝ ι) {θ : ℝ}
    (hζ : IsPrimitiveRoot (cexp (2 * π * I * θ)) m) {M : ℕ} (hM : M ≠ 0) (hmM : m ∣ M) (r : ι → ℕ)
    (hr : ∀ l : ι → ℕ,
      cexp (2 * π * I * (quadraticExponent D.A D.B D.C fun i ↦ ((r + M • l) i : ℝ) : ℝ) * θ) =
        cexp (2 * π * I * (quadraticExponent D.A D.B D.C fun i ↦ (r i : ℝ) : ℝ) * θ))
    {S : ℝ → Finset (ι → ℕ)}
    (hS : ∀ ε, 0 < ε → ∀ l, l ∈ S ε ↔ ‖nahmSaddleVariable D.A ε (r + M • l)‖ ≤ ε ^ (-(1 / 6) : ℝ))
    (K : ℕ) :
    (fun ε : ℝ ↦ (Real.exp (-(nahmRogersValue D.A / (m * ε))) : ℂ) *
        ∑ l ∈ S ε, nahmSummand D (r + M • l) (θ + I * ((ε / (2 * π * m) : ℝ) : ℂ)) -
      ((M : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ p ∈ range K, PowerSeries.coeff p (nahmRadialClassSeries D m θ r) * (ε : ℂ) ^ p)
      =O[𝓝[>] 0] fun ε ↦ ε ^ K := by
  have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hM hmM
  set G := (m : ℝ)⁻¹ • nahmHessian D.A (nahmSolution D.A) with hG
  set c := dedekindPhase m (cexp (2 * π * I * θ)) ^ Fintype.card ι *
    cexp (2 * π * I * (quadraticExponent D.A D.B D.C fun i ↦ (r i : ℝ) : ℝ) * θ) *
      nahmSaddleConstant D m (cexp (2 * π * I * θ)) r with hc
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hpow : (2 * π) ^ ((Fintype.card ι : ℝ) / 2) = √(2 * π) ^ Fintype.card ι := by
    rw [Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast]
  refine isBigO_sub_of_mul_pow (hζ.isBigO_dedekindPhase_mul_tprod_sub_one hm (K + 1))
    (N := Fintype.card ι) ?_ (((isBigO_sum_nahmSaddleRemainder_mul_exp_sub D hζ hm hG hM r hS
      K).const_mul_left (c / ((M : ℂ) * √(2 * π)) ^ Fintype.card ι)).congr' ?_ .rfl)
  · exact ((by fun_prop : Continuous fun ε : ℝ ↦ ((M : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ p ∈ range K, PowerSeries.coeff p (nahmRadialClassSeries D m θ r) * (ε : ℂ) ^ p).tendsto
        0).isBigO_one ℝ |>.mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [exp_neg_mul_sum_nahmSummand_mul_pow D hm rfl hζ.pow_eq_one hG hmM r hr hε, mul_sub, ← hc,
    Real.sqrt_div (le_of_lt hε), hpow]
  simp only [nahmRadialClassSeries_def, PowerSeries.coeff_C_mul, ← hG, ← hc]
  simp only [mul_assoc, ← mul_sum]
  push_cast [mul_pow, div_pow]
  field_simp

omit [DecidableEq ι] in
/-- The terms of a residue class outside a finite set, as a sum over a set of indices. -/
private theorem norm_tsum_nahmSummand_sub_sum_le (D : NahmDatum ℝ ι) {τ : ℂ} (hτ : 0 < τ.im)
    {M : ℕ} (hM : M ≠ 0) (r : ι → ℕ) (S : Finset (ι → ℕ)) :
    ‖∑' l, nahmSummand D (r + M • l) τ - ∑ l ∈ S, nahmSummand D (r + M • l) τ‖ ≤
      ∑' n : (fun l ↦ r + M • l) '' ((S : Set (ι → ℕ))ᶜ), ‖nahmSummand D n τ‖ := by
  have hinj : Function.Injective fun l : ι → ℕ ↦ r + M • l :=
    (add_right_injective r).comp (nsmul_right_injective hM)
  have hs := (summable_norm_nahmSummand D hτ).comp_injective hinj
  rw [← hs.of_norm.sum_add_tsum_compl (s := S), add_sub_cancel_left,
    tsum_image (fun n ↦ ‖nahmSummand D n τ‖) hinj.injOn]
  exact norm_tsum_le_tsum_norm (hs.comp_injective Subtype.val_injective)

/-- **The radial expansion of the terms in a residue class.** Let `ζ = e(θ)` be a primitive `m`-th
root of unity, let `M ≠ 0` be a multiple of `m`, and suppose that the phase `e(Q(n) θ)` is constant
on the indices `n = r + M l`, `l ∈ ℕ^ι`. Then, for every `K`,

`exp (-Λ / (m ε)) ∑ l, nahmSummand D (r + M l) (θ + i ε / (2π m))
= M ^ (-N) ∑_{p < K} s_p ε ^ p + O(ε ^ K)`

as `ε → 0⁺`, where `s_p` are the coefficients of `TauCeti.nahmRadialClassSeries D m θ r`. -/
theorem isBigO_exp_neg_mul_tsum_nahmSummand_sub (D : NahmDatum ℝ ι) {θ : ℝ}
    (hζ : IsPrimitiveRoot (cexp (2 * π * I * θ)) m) {M : ℕ} (hM : M ≠ 0) (hmM : m ∣ M) (r : ι → ℕ)
    (hr : ∀ l : ι → ℕ,
      cexp (2 * π * I * (quadraticExponent D.A D.B D.C fun i ↦ ((r + M • l) i : ℝ) : ℝ) * θ) =
        cexp (2 * π * I * (quadraticExponent D.A D.B D.C fun i ↦ (r i : ℝ) : ℝ) * θ))
    (K : ℕ) :
    (fun ε : ℝ ↦ (Real.exp (-(nahmRogersValue D.A / (m * ε))) : ℂ) *
        ∑' l : ι → ℕ, nahmSummand D (r + M • l) (θ + I * ((ε / (2 * π * m) : ℝ) : ℂ)) -
      ((M : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ p ∈ range K, PowerSeries.coeff p (nahmRadialClassSeries D m θ r) * (ε : ℂ) ^ p)
      =O[𝓝[>] 0] fun ε ↦ ε ^ K := by
  have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hM hmM
  have hinj : Function.Injective fun l : ι → ℕ ↦ r + M • l :=
    (add_right_injective r).comp (nsmul_right_injective hM)
  have hfin (ε : ℝ) (hε : 0 < ε) :
      {l : ι → ℕ | ‖nahmSaddleVariable D.A ε (r + M • l)‖ ≤ ε ^ (-(1 / 6) : ℝ)}.Finite :=
    (finite_setOf_norm_nahmSaddleVariable_le D.A hε _).preimage hinj.injOn
  let S (ε : ℝ) : Finset (ι → ℕ) := if hε : 0 < ε then (hfin ε hε).toFinset else ∅
  have hS (ε : ℝ) (hε : 0 < ε) (l : ι → ℕ) :
      l ∈ S ε ↔ ‖nahmSaddleVariable D.A ε (r + M • l)‖ ≤ ε ^ (-(1 / 6) : ℝ) := by
    simp [S, hε]
  obtain ⟨C, hC⟩ := exists_tsum_norm_nahmSummand_le D hm (a := 1 / 6) (by norm_num) K
  have htail : (fun ε : ℝ ↦ (Real.exp (-(nahmRogersValue D.A / (m * ε))) : ℂ) *
      (∑' l : ι → ℕ, nahmSummand D (r + M • l) (θ + I * ((ε / (2 * π * m) : ℝ) : ℂ)) -
        ∑ l ∈ S ε, nahmSummand D (r + M • l) (θ + I * ((ε / (2 * π * m) : ℝ) : ℂ))))
          =O[𝓝[>] 0] fun ε ↦ ε ^ K := by
    refine .of_bound C ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    have hε₀ := hε.1
    set τ : ℂ := θ + I * ((ε / (2 * π * m) : ℝ) : ℂ) with hτ
    have him : τ.im = ε / (2 * π * m) := by
      rw [hτ, add_im, ofReal_im, I_mul_im, ofReal_re, zero_add]
    have hre : τ.re = θ := by rw [hτ, add_re, ofReal_re, I_mul_re, ofReal_im, neg_zero, add_zero]
    have h := (norm_tsum_nahmSummand_sub_sum_le D (him ▸ by positivity) hM r (S ε)).trans
      (hC ε hε τ him (by rwa [hre]) _ fun n hn ↦ by
        obtain ⟨l, hl, rfl⟩ := hn
        exact not_le.1 (mt (hS ε hε₀ l).2 hl))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity : 0 ≤ ε ^ K)]
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine (htail.add (isBigO_sum_nahmSummand_sub D hζ hM hmM r hr hS K)).congr_left fun ε ↦ ?_
  ring

/-! ### The expansion of the Nahm sum -/

/-- **The radial expansion of a Nahm sum at a root of unity.** Let `ζ = e(θ)` be a primitive `m`-th
root of unity, and let `M ≠ 0` be a multiple of `m` such that `e(Q(n) θ)` depends only on `n` modulo
`M`. Then, for every `K`,

`exp (-Λ / (m ε)) f(θ + i ε / (2π m)) = M ^ (-N) ∑_{p < K} (∑ r, s_{r,p}) ε ^ p + O(ε ^ K)`

as `ε → 0⁺`, where `r` runs over the tuples of residues modulo `M`, and `s_{r,p}` are the
coefficients of `TauCeti.nahmRadialClassSeries D m θ r`. The sum over `r` may vanish. -/
theorem isBigO_exp_neg_mul_analyticNahmSum_add_sub (D : NahmDatum ℝ ι) {θ : ℝ}
    (hζ : IsPrimitiveRoot (cexp (2 * π * I * θ)) m) {M : ℕ} (hM : M ≠ 0) (hmM : m ∣ M)
    (hθ : ∀ r l : ι → ℕ,
      cexp (2 * π * I * (quadraticExponent D.A D.B D.C fun i ↦ ((r + M • l) i : ℝ) : ℝ) * θ) =
        cexp (2 * π * I * (quadraticExponent D.A D.B D.C fun i ↦ (r i : ℝ) : ℝ) * θ))
    (K : ℕ) :
    (fun ε : ℝ ↦ (Real.exp (-(nahmRogersValue D.A / (m * ε))) : ℂ) *
        analyticNahmSum D (θ + I * ((ε / (2 * π * m) : ℝ) : ℂ)) -
      ((M : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p ∈ range K,
        (∑ r : ι → Fin M, PowerSeries.coeff p (nahmRadialClassSeries D m θ fun i ↦ r i)) *
          (ε : ℂ) ^ p) =O[𝓝[>] 0] fun ε ↦ ε ^ K := by
  have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hM hmM
  have : NeZero M := ⟨hM⟩
  refine (IsBigO.fun_sum fun (r : ι → Fin M) (_ : r ∈ univ) ↦
    isBigO_exp_neg_mul_tsum_nahmSummand_sub D hζ hM hmM (fun i ↦ r i) (hθ _) K).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε₀ : 0 < ε := hε
  have him : 0 < ((θ : ℂ) + I * ((ε / (2 * π * m) : ℝ) : ℂ)).im := by
    rw [add_im, ofReal_im, I_mul_im, ofReal_re, zero_add]
    positivity
  set τ := (θ : ℂ) + I * ((ε / (2 * π * m) : ℝ) : ℂ)
  let e := (Equiv.prodComm (ι → Fin M) (ι → ℕ)).trans (Nat.piDivModEquiv ι M).symm
  have he (r : ι → Fin M) (l : ι → ℕ) : e (r, l) = (fun i ↦ (r i : ℕ)) + M • l := by
    ext i
    simp [e, mul_comm, add_comm]
  have hsplit : analyticNahmSum D τ =
      ∑ r : ι → Fin M, ∑' l : ι → ℕ, nahmSummand D ((fun i ↦ (r i : ℕ)) + M • l) τ := by
    refine (analyticNahmSum_def D τ).trans ((e.tsum_eq (nahmSummand D · τ)).symm.trans
      ((e.summable_iff.2 (summable_nahmSummand D him)).tsum_prod.trans ?_))
    simp only [Function.comp_apply, he, tsum_fintype]
  rw [hsplit, sum_sub_distrib, mul_sum, ← mul_sum _ _ ((M : ℂ) ^ Fintype.card ι)⁻¹, sum_comm]
  simp only [sum_mul]

omit [DecidableEq ι] in
/-- If `d` is a denominator of `½ nᵀAn + B ⬝ n`, then `2 m d` is a period of the phase
`e(Q(n) a / m)`. -/
private theorem cexp_quadraticExponent_toReal_add_smul (D : NahmDatum ℚ ι) {d : ℕ}
    (hd : IsQuadraticDenominator D.A D.B 0 d) (hm : m ≠ 0) (a : ℤ) (r l : ι → ℕ) :
    cexp (2 * π * I * (quadraticExponent D.toReal.A D.toReal.B D.toReal.C
        fun i ↦ ((r + (2 * (m * d)) • l) i : ℝ) : ℝ) * (a / m : ℝ)) =
      cexp (2 * π * I * (quadraticExponent D.toReal.A D.toReal.B D.toReal.C
        fun i ↦ (r i : ℝ) : ℝ) * (a / m : ℝ)) := by
  have hQ (n : ι → ℕ) : ((quadraticExponent D.toReal.A D.toReal.B D.toReal.C
      fun i ↦ (n i : ℝ) : ℝ) : ℂ) =
        ((quadraticExponent D.A D.B 0 (Int.cast ∘ fun i ↦ (n i : ℤ)) : ℚ) : ℂ) + (D.C : ℂ) := by
    have h := D.quadraticExponent_toReal fun i ↦ (n i : ℚ)
    simp only [Function.comp_def, Rat.cast_natCast] at h
    rw [h, quadraticExponent_def, quadraticExponent_def]
    push_cast [Function.comp_def]
    ring
  obtain ⟨k, hk⟩ := (hd.intCast_div_smul a (Nat.pos_of_ne_zero hm)).isQuadraticStrongPeriod_two_mul
    |>.exists_intCast_eq (fun i ↦ (r i : ℤ)) fun i ↦ (l i : ℤ)
  rw [quadraticExponent_smul_smul_mul, quadraticExponent_smul_smul_mul, ← mul_sub] at hk
  have hrl : ((fun i ↦ (r i : ℤ)) + (2 * (m * d)) • fun i ↦ (l i : ℤ)) =
      fun i ↦ (((r + (2 * (m * d)) • l) i : ℕ) : ℤ) := by
    ext i
    simp
  rw [hrl] at hk
  have hk' := congrArg (fun x : ℚ ↦ (x : ℂ)) hk
  push_cast at hk'
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
  rw [hQ, hQ, hk']
  push_cast
  ring

/-- **The radial expansion of a Nahm sum of a rational datum** at `a / m`, for `a` prime to `m ≠ 0`.
If `d` is a denominator of `½ nᵀAn + B ⬝ n`, then the expansion is the sum over the residue classes
modulo `2 m d`. Nothing is assumed about the parity of `m` or common factors of `m` and `d`. -/
theorem isBigO_exp_neg_mul_analyticNahmSum_toReal_sub (D : NahmDatum ℚ ι) {d : ℕ}
    (hd : IsQuadraticDenominator D.A D.B 0 d) (hm : m ≠ 0) {a : ℤ} (ha : IsCoprime a m) (K : ℕ) :
    (fun ε : ℝ ↦ (Real.exp (-(nahmRogersValue D.toReal.A / (m * ε))) : ℂ) *
        analyticNahmSum D.toReal ((a / m : ℝ) + I * ((ε / (2 * π * m) : ℝ) : ℂ)) -
      (((2 * (m * d) : ℕ) : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p ∈ range K,
        (∑ r : ι → Fin (2 * (m * d)),
          PowerSeries.coeff p (nahmRadialClassSeries D.toReal m (a / m) fun i ↦ r i)) *
            (ε : ℂ) ^ p) =O[𝓝[>] 0] fun ε ↦ ε ^ K :=
  isBigO_exp_neg_mul_analyticNahmSum_add_sub D.toReal
    (by
      have := Complex.isPrimitiveRoot_exp_of_isCoprime a m hm ha
      push_cast
      exact this)
    (by have := hd.pos; positivity) ⟨2 * d, by ring⟩
    (cexp_quadraticExponent_toReal_add_smul D hd hm a) K

/-- For `m = 1`, `θ = 0` and `r = 0` the series of the residue class is `K_{A,B} I_0`, with the
leading constant `K_{A,B} = det H ^ (-1/2) ∏ i, x i ^ B i (1 - x i) ^ (-1/2)`. -/
theorem nahmRadialClassSeries_one_zero_zero (D : NahmDatum ℝ ι) :
    nahmRadialClassSeries D 1 0 0 =
      PowerSeries.C (nahmLeadingConstant D.A D.B : ℂ) * nahmSaddleGaussianSeries D 1 1 0 := by
  have hx := nahmEq_nahmSolution D.posDef
  have h (i : ι) : √(1 - nahmSolution D.A i) / (1 - nahmSolution D.A i) =
      (1 - nahmSolution D.A i) ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_div_self', Real.rpow_neg (sub_pos.2 (hx.lt_one i)).le, Real.sqrt_eq_rpow, one_div]
  have h' : nahmSaddleConstant D 1 1 0 = ((∏ i, nahmSolution D.A i ^ D.B i *
      (1 - nahmSolution D.A i) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    simp only [nahmSaddleConstant_def, nahmSaddleRoot_def, ← h]
    simp [mul_div_assoc]
  rw [nahmRadialClassSeries_def, nahmLeadingConstant_def, Complex.ofReal_mul, ← h',
    mul_comm (Complex.ofReal _)]
  simp

/-- **The radial expansion of a Nahm sum on the imaginary axis.** For every real analytic Nahm datum
and every `K`,

`exp (-Λ / ε) f(i ε / (2π)) = K_{A,B} ∑_{p < K} c_p ε ^ p + O(ε ^ K)`

as `ε → 0⁺`, where `K_{A,B}` is the positive constant `TauCeti.nahmLeadingConstant` and `c_p` are
the coefficients of `TauCeti.nahmSaddleGaussianSeries D 1 1 0`, with `c_0 = 1`. -/
theorem isBigO_exp_neg_mul_analyticNahmSum_sub_sum (D : NahmDatum ℝ ι) (K : ℕ) :
    (fun ε : ℝ ↦ (Real.exp (-(nahmRogersValue D.A / ε)) : ℂ) *
        analyticNahmSum D (I * ((ε / (2 * π) : ℝ) : ℂ)) -
      nahmLeadingConstant D.A D.B *
        ∑ p ∈ range K, PowerSeries.coeff p (nahmSaddleGaussianSeries D 1 1 0) * (ε : ℂ) ^ p)
      =O[𝓝[>] 0] fun ε ↦ ε ^ K := by
  have h := isBigO_exp_neg_mul_tsum_nahmSummand_sub D (m := 1) (θ := 0) (by simp) one_ne_zero
    (dvd_refl 1) 0 (by simp) K
  simpa [nahmRadialClassSeries_one_zero_zero, PowerSeries.coeff_C_mul, analyticNahmSum_def,
    mul_sum, mul_assoc, - Complex.ofReal_div, - coeff_nahmSaddleGaussianSeries] using h

end TauCeti
