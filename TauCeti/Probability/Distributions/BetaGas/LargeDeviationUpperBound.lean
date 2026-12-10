/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.Basic
public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm

/-!
# The large deviation upper bound for beta-gas empirical measures

For `N` particles, the beta-gas weight is
`exp (-(β N / 2) ∑ V(xᵢ)) ∏_{i<j} |xᵢ - xⱼ| ^ β`. Away from collisions it equals
`exp (-(β / 2) (N² D(x) + ∑ V(xᵢ)))`, where `D(x)` is the off-diagonal logarithmic energy of the
configuration, the normalized sum of the weighted logarithmic kernel over ordered pairs of distinct
indices. A lower bound `e` for `D` on a set of configurations therefore bounds the weight there
by `exp (-(β / 2) N² e)` times the product weight `∏ exp (-(β / 2) V(xᵢ))`, whose integral is
the `N`-th power of `∫ exp (-(β / 2) V)`.

Two lower bounds for `D` give the upper half of the large deviation principle at speed `N²` for
the empirical measures `L_N` of the unnormalized gas (Anderson–Guionnet–Zeitouni, Theorem 2.6.1).
Capping the kernel at height `M` gives `D(x) ≥ E_M(L_N) - M / N` for the continuous truncated
energy `E_M`; since the energy `E_V` is the supremum of the `E_M`, every real `t < E_V(μ)` admits
an open neighbourhood `U` of `μ` on which the weight integrates to at most `exp (-(β / 2) t N²)`
on the exponential scale. The kernel also dominates the confinement term
`f(x) + f(y)`, `f(x) = V(x) / 2 - log (1 + |x|)`, so a large confinement moment of `L_N` forces
a large `D`; the confinement-moment sublevel sets are weakly compact, which gives exponential
tightness. These are the two estimates from which a finite cover of the compact part of a closed
set yields the closed-set upper bound `limsup N⁻² log ∫_{L_N ∈ F} weight ≤ -(β / 2) inf_F E_V`.

Throughout, `N = n + 1` particles are indexed by `n : ℕ`, the inverse speed is `(n + 1)⁻²`, and
the potential is continuous with `exp (-(β / 2) V)` integrable; exponential tightness also uses
that `f` tends to infinity.
Both hold under the growth condition `liminf V(x) / log |x| > 2 β' / β`, `β' > 1`, `β' ≥ β`,
of `TauCeti.Probability.Distributions.BetaGas.Normalizability`. The matching lower bound, which
needs explicit configurations close to a given measure, is not proved here.

## Main results

* `TauCeti.Probability.betaGasWeight_le_exp_mul_prod`: the pointwise bound of the weight by an
  off-diagonal energy lower bound.
* `TauCeti.Probability.setLIntegral_betaGasWeight_le`: its integrated form.
* `TauCeti.Probability.exists_isOpen_limsup_betaGasWeight_le`: the local upper bound at a
  measure.
* `TauCeti.Probability.exists_isCompact_limsup_betaGasWeight_compl_le`: exponential tightness.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.1, Theorem 2.6.1 and its proof, pp. 73–79.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {V : ℝ → ℝ} {β : ℝ}

/-- Off collisions, the beta-gas weight is the exponential of `-(β / 2)` times the scaled
off-diagonal energy plus one copy of the potential sum. -/
private theorem betaGasWeight_eq_exp_offDiag (V : ℝ → ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    betaGasWeight n β V x = exp (-(β / 2) *
      ((n : ℝ) ^ 2 * (offDiagLogarithmicEnergy V x).toReal + ∑ i, V (x i))) := by
  classical
  have hpos (i j : Fin n) (hij : i ≠ j) : 0 < |x i - x j| :=
    abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hij (hx h))
  have hprod : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β) =
      exp (β * ∑ i, ∑ j ∈ Finset.Ioi i, log |x i - x j|) := by
    rw [Finset.mul_sum, exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, exp_sum]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [rpow_def_of_pos (hpos i j (Finset.mem_Ioi.mp hj).ne), mul_comm]
  have hsym := Finset.sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi
    (fun i j : Fin n ↦ log |x i - x j|) fun i j ↦ by rw [abs_sub_comm]
  have hcard := card_sq_mul_offDiagLogarithmicEnergy_add_sum V hx
  rw [Fintype.card_fin] at hcard
  rw [hcard, hsym,
    betaGasWeight_def, hprod, ← exp_add, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- A real lower bound `e` for the off-diagonal energy of a configuration bounds its beta-gas
weight by `exp (-(β / 2) n² e)` times the product weight `∏ exp (-(β / 2) V(xᵢ))`. -/
theorem betaGasWeight_le_exp_mul_prod (hβ : 0 ≤ β) (V : ℝ → ℝ) {n : ℕ} {x : Fin n → ℝ}
    {e : ℝ} (he : (e : EReal) ≤ offDiagLogarithmicEnergy V x) :
    betaGasWeight n β V x ≤
      exp (-(β / 2) * ((n : ℝ) ^ 2 * e)) * ∏ i, exp (-(β / 2) * V (x i)) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · simp [betaGasWeight_def]
  by_cases hx : Function.Injective x
  · have hD : e ≤ (offDiagLogarithmicEnergy V x).toReal := by
      classical
      rw [offDiagLogarithmicEnergy_of_injective V hx] at he ⊢
      exact EReal.coe_le_coe_iff.mp he
    rw [betaGasWeight_eq_exp_offDiag V hx, ← exp_sum, ← exp_add, exp_le_exp, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hD (sq_nonneg (n : ℝ))
    nlinarith
  · rw [(betaGasWeight_eq_zero_iff n hβ.ne' V).mpr hx]
    positivity

/-- **Integrated weight bound.** On a measurable set of configurations whose off-diagonal energy
is at least `e`, the beta-gas weight integrates to at most
`exp (-(β / 2) n² e) (∫ exp (-(β / 2) V)) ^ n`. -/
theorem setLIntegral_betaGasWeight_le (hβ : 0 ≤ β)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) {e : ℝ} (he : ∀ x ∈ S, (e : EReal) ≤ offDiagLogarithmicEnergy V x) :
    ∫⁻ x in S, ENNReal.ofReal (betaGasWeight n β V x) ≤
      ENNReal.ofReal (exp (-(β / 2) * ((n : ℝ) ^ 2 * e)) * (∫ y, exp (-(β / 2) * V y)) ^ n) := by
  let g (x : Fin n → ℝ) : ℝ := exp (-(β / 2) * ((n : ℝ) ^ 2 * e)) * ∏ i, exp (-(β / 2) * V (x i))
  have hg : Integrable g := by
    refine Integrable.const_mul ?_ _
    rw [volume_pi]
    exact Integrable.fintype_prod fun _ ↦ hint
  calc ∫⁻ x in S, ENNReal.ofReal (betaGasWeight n β V x)
      ≤ ∫⁻ x in S, ENNReal.ofReal (g x) :=
        setLIntegral_mono' hS fun x hx ↦ ENNReal.ofReal_le_ofReal
          (betaGasWeight_le_exp_mul_prod hβ V (he x hx))
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x, g x) :=
        (ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun _ ↦ by positivity)).symm
    _ = _ := by
        rw [integral_const_mul,
          integral_fintype_prod_volume_eq_pow (fun y ↦ exp (-(β / 2) * V y)), Fintype.card_fin]

/-- The inverse speed `(n + 1)⁻²` of the beta-gas empirical measures. -/
private theorem tendsto_inv_sq_nhds_zero :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0)) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds (C := (1 : ℝ)))))

/-- An exponential bound `exp ((n + 1)² rₙ) Cⁿ⁺¹` with `rₙ → t` and a constant `C ≥ 0` gives
the limsup rate `t` at inverse speed `(n + 1)⁻²`. -/
private theorem limsup_log_le_of_le_exp {a : ℕ → ℝ≥0∞} {r : ℕ → ℝ} {t C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, a n ≤ ENNReal.ofReal (exp (-(β / 2) * (((n + 1 : ℕ) : ℝ) ^ 2 * r n)) *
      C ^ (n + 1)))
    (hr : Tendsto r atTop (𝓝 t)) :
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (a n))
      atTop ≤ ((-(β / 2) * t : ℝ) : EReal) := by
  let s (n : ℕ) : ℝ := -(β / 2) * r n + log (C + 1) / ((n + 1 : ℕ) : ℝ)
  have hs : Tendsto s atTop (𝓝 (-(β / 2) * t)) := by
    have h0 : Tendsto (fun n : ℕ ↦ log (C + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h := (hr.const_mul (-(β / 2))).add h0
    rw [add_zero] at h
    exact h
  have hle (n : ℕ) : (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (a n) ≤
      (s n : EReal) := by
    set ε : ℝ≥0 := ((n + 1 : ℝ≥0) ^ 2)⁻¹
    have hε : 0 < ε := by positivity
    have hεr : (ε : ℝ) = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by simp [ε]
    have hbound : a n ≤ ENNReal.ofReal (exp (s n / ε)) := by
      refine (ha n).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsε : s n / ε = -(β / 2) * (((n + 1 : ℕ) : ℝ) ^ 2 * r n) +
          ((n + 1 : ℕ) : ℝ) * log (C + 1) := by
        rw [hεr, div_inv_eq_mul]
        simp only [s]
        field_simp
      rw [hsε, exp_add, exp_natCast_mul, exp_log (by linarith)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC (by linarith) _) (exp_pos _).le
    calc _ ≤ ((ε : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (exp (s n / ε)) * 1) := by
          rw [mul_one]
          exact TauCeti.ENNReal.coe_mul_log_monotone ε hbound
      _ = (s n : EReal) := by
          rw [TauCeti.ENNReal.coe_mul_log_ofReal_exp_div_mul hε, ENNReal.log_one, mul_zero,
            add_zero]
  exact (limsup_le_limsup (.of_forall hle)).trans
    ((continuous_coe_real_ereal.tendsto _).comp hs).limsup_eq.le

/-- The off-diagonal energy dominates the confinement average: for `N` particles,
`2 (N - 1) / N² ∑ f(xᵢ) ≤ D(x)`, where `f` is the confinement term. -/
private theorem coe_two_mul_sum_le_offDiag (V : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) :
    ((2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 * ∑ i, logarithmicConfinement V (x i) : ℝ) : EReal) ≤
      offDiagLogarithmicEnergy V x := by
  classical
  by_cases hx : Function.Injective x
  swap
  · rw [(offDiagLogarithmicEnergy_eq_top_iff V x).mpr hx]
    exact le_top
  rw [offDiagLogarithmicEnergy_of_injective V hx, EReal.coe_le_coe_iff, Fintype.card_fin]
  have hterm (i j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      logarithmicConfinement V (x i) + logarithmicConfinement V (x j) ≤
        (logarithmicEnergyKernel V (x i, x j)).toReal := by
    have hne : x i ≠ x j := fun h ↦ (Finset.ne_of_mem_erase hj) (hx h).symm
    have := coe_logarithmicConfinement_add_le_kernel V (x i, x j)
    rw [logarithmicEnergyKernel_of_ne V hne] at this ⊢
    exact EReal.coe_le_coe_iff.mp this
  have hsum : (∑ i, ∑ j ∈ Finset.univ.erase i,
      (logarithmicConfinement V (x i) + logarithmicConfinement V (x j))) =
      2 * ((n : ℝ) - 1) * ∑ i, logarithmicConfinement V (x i) := by
    simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [div_mul_eq_mul_div, ← hsum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
    fun j hj ↦ hterm i j hj) (sq_nonneg _)

/-- **Local upper bound.** For a continuous potential, a kernel bounded below by a real `a`
and an integrable `exp (-(β / 2) V)`, every real `t` below the energy of `μ` admits an open
neighbourhood `U` of `μ` such that the configurations with empirical measure in `U` carry
beta-gas weight at most `exp (-(β / 2) t N²)` on the exponential scale `N²`. -/
theorem exists_isOpen_limsup_betaGasWeight_le (hβ : 0 ≤ β) (hV : Continuous V) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {μ : ProbabilityMeasure ℝ} {t : ℝ}
    (ht : (t : EReal) < logarithmicEnergy V μ) :
    ∃ U : Set (ProbabilityMeasure ℝ), IsOpen U ∧ μ ∈ U ∧
      limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        (∫⁻ x in empiricalMeasureOfFintype ⁻¹' U, ENNReal.ofReal (betaGasWeight (n + 1) β V x)))
        atTop ≤ ((-(β / 2) * t : ℝ) : EReal) := by
  rw [logarithmicEnergy_eq_iSup_truncated hV.measurable ha, lt_iSup_iff] at ht
  obtain ⟨k, hk⟩ := ht
  set M := a + (k : ℝ)
  have hcont := continuous_truncatedLogarithmicEnergy hV ha M
  refine ⟨{ν | t < truncatedLogarithmicEnergy V M ν}, isOpen_lt continuous_const hcont,
    EReal.coe_lt_coe_iff.mp hk, ?_⟩
  refine limsup_log_le_of_le_exp (C := ∫ y, exp (-(β / 2) * V y))
    (integral_nonneg fun _ ↦ (exp_pos _).le) (fun n ↦ ?_)
    (r := fun n : ℕ ↦ t - M / ((n + 1 : ℕ) : ℝ)) ?_
  · refine setLIntegral_betaGasWeight_le hβ hint ((isOpen_lt continuous_const hcont).preimage
      continuous_empiricalMeasureOfFintype).measurableSet
      fun x hx ↦ le_trans ?_ (coe_truncatedLogarithmicEnergy_sub_le_offDiag V M x)
    rw [EReal.coe_le_coe_iff, Fintype.card_fin]
    exact sub_le_sub_right (le_of_lt hx) _
  · simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := M)).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

/-- **Exponential tightness.** For a continuous confining potential with `exp (-(β / 2) V)`
integrable and `β > 0`, for every level `L` there is a weakly compact set `K` of probability
measures off which the beta-gas weight is at most `exp (-L N²)` on the exponential scale `N²`. -/
theorem exists_isCompact_limsup_betaGasWeight_compl_le (hβ : 0 < β) (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) (L : ℝ) :
    ∃ K : Set (ProbabilityMeasure ℝ), IsCompact K ∧
      limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        (∫⁻ x in empiricalMeasureOfFintype ⁻¹' Kᶜ, ENNReal.ofReal (betaGasWeight (n + 1) β V x)))
        atTop ≤ ((-L : ℝ) : EReal) := by
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV.lowerSemicontinuous hconf
  have hb' (x : ℝ) : b ≤ logarithmicConfinement V x := hb (mem_range_self x)
  set R := max 0 (L / β - b)
  set K := {μ : ProbabilityMeasure ℝ |
      ∫⁻ x, ENNReal.ofReal (logarithmicConfinement V x - b) ∂(μ : Measure ℝ) ≤ ENNReal.ofReal R}
  have hK : IsCompact K := isCompact_setOf_lintegral_logarithmicConfinement_le
    hV.lowerSemicontinuous hconf b ENNReal.ofReal_ne_top
  refine ⟨K, hK, ?_⟩
  have hm : Measurable fun x ↦ ENNReal.ofReal (logarithmicConfinement V x - b) :=
    ((measurable_logarithmicConfinement hV.measurable).sub measurable_const).ennreal_ofReal
  refine (limsup_log_le_of_le_exp (β := β) (t := 2 * (R + b)) (C := ∫ y, exp (-(β / 2) * V y))
    (integral_nonneg fun _ ↦ (exp_pos _).le) (fun n ↦ ?_)
    (r := fun n : ℕ ↦ 2 * ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) * (R + b)) ?_).trans ?_
  · refine setLIntegral_betaGasWeight_le hβ.le hint
      (hK.isClosed.preimage continuous_empiricalMeasureOfFintype).isOpen_compl.measurableSet
      fun x hx ↦ le_trans ?_ (coe_two_mul_sum_le_offDiag V x)
    have hx' : ENNReal.ofReal R <
        ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (logarithmicConfinement V (x i) - b) := by
      simpa [K, lintegral_empiricalMeasureOfFintype hm, Finset.mul_sum] using hx
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hb' _),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hN.le),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_left _ _)] at hx'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hx'
    rw [EReal.coe_le_coe_iff]
    have hR : ((n + 1 : ℕ) : ℝ) * (R + b) ≤ ∑ i, logarithmicConfinement V (x i) := by
      rw [lt_inv_mul_iff₀ hN] at hx'
      nlinarith
    have hcoef : 0 ≤ 2 * (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      positivity
    calc 2 * ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) * (R + b)
        = 2 * (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ^ 2 *
            (((n + 1 : ℕ) : ℝ) * (R + b)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hR hcoef
  · have h1 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      rw [sub_zero] at h
      refine h.congr' (Eventually.of_forall fun n ↦ ?_)
      have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    simpa using (h1.const_mul 2).mul_const (R + b)
  · rw [EReal.coe_le_coe_iff]
    have hRb : L / β ≤ R + b := by linarith [le_max_right 0 (L / β - b)]
    have := mul_le_mul_of_nonneg_left hRb hβ.le
    rw [mul_div_cancel₀ L hβ.ne'] at this
    linarith

end TauCeti.Probability
