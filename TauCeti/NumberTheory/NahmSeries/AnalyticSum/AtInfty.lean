/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import TauCeti.NumberTheory.ModularForms.Order.LeadingCoefficient
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.ResidueMajorant
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Bounds
import TauCeti.NumberTheory.ModularForms.QExpansion.Convergence
import TauCeti.NumberTheory.ModularForms.QExpansion.Growth

/-!
# Nahm sums at infinity

Write `Q(n) = ½ nᵀ A n + B · n + C` and `v = min Q(n)` over the nonnegative lattice.
For real Nahm data, the order of the analytic sum at infinity is `v`. Its leading
coefficient counts all the minimizers. In particular ties cannot cause cancellation,
even for a negative minimum. The limit holds as the height tends to infinity with
unrestricted real part.

For rational data, a denominator `d` of `Q` gives a period and a convergent Laurent
expansion in `exp(2πiτ/d)`. The order in this parameter is `d v`. The expansion uses
`TauCeti.UpperHalfPlane.laurentQExpansion` so that it can also be read in the cusp
coordinate of a modular Nahm sum.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*,
  arXiv:1812.07690v1, §§3 and 7.
* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units,
  and Nahm's conjecture*, arXiv:1712.04887v3, §7.
-/

public section

open Complex Filter UpperHalfPlane Topology
open scoped Real Manifold

namespace TauCeti

variable {ι : Type*} [Fintype ι]

namespace NahmDatum

variable (D : NahmDatum ℝ ι)

/-- Every sublevel set of the quadratic exponent on the nonnegative lattice is finite. -/
theorem northcott_quadraticExponent :
    Northcott fun n : ι → ℕ ↦ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ) := by
  constructor
  intro b
  have h := (summable_exp_neg_quadraticExponent D.posDef D.B D.C).tendsto_cofinite_zero
  simpa only [eventually_cofinite, Real.exp_lt_exp, neg_lt_neg_iff, not_lt] using
    h.eventually (gt_mem_nhds (Real.exp_pos (-b)))

/-- The least exponent in the numerators of the analytic Nahm sum. -/
noncomputable def minExponent : ℝ :=
  ⨅ n : ι → ℕ, quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)

theorem minExponent_def :
    D.minExponent = ⨅ n : ι → ℕ, quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ) :=
  (rfl)

/-- The minimum is attained, including for empty coordinate sets. -/
theorem isLeast_minExponent :
    IsLeast (Set.range fun n : ι → ℕ ↦ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ))
      D.minExponent := by
  let Q := fun n : ι → ℕ ↦ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)
  have : Northcott Q := D.northcott_quadraticExponent
  obtain ⟨n, -, hn⟩ := Northcott.exists_min_image Q Set.univ Set.univ_nonempty
  have h : IsLeast (Set.range Q) (Q n) := by
    refine ⟨Set.mem_range_self n, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hn m (Set.mem_univ m)
  rw [minExponent_def, iInf, h.csInf_eq]
  exact h

/-- Every term of the sum has exponent at least the minimum. -/
theorem minExponent_le (n : ι → ℕ) :
    D.minExponent ≤ quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) :=
  D.isLeast_minExponent.2 (Set.mem_range_self n)

/-- A lower bound on the quadratic exponent is a lower bound on the minimum,
and conversely. -/
theorem le_minExponent_iff {v : ℝ} :
    v ≤ D.minExponent ↔ ∀ n : ι → ℕ, v ≤ quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) := by
  obtain ⟨n, hn⟩ := D.isLeast_minExponent.1
  exact ⟨fun h m ↦ h.trans (D.minExponent_le m), fun h ↦ (h n).trans_eq hn⟩

/-- The zero tuple bounds the order at infinity from above by the constant shift. -/
theorem minExponent_le_const : D.minExponent ≤ D.C := by
  simpa [← Pi.zero_def] using D.minExponent_le 0

/-- The constant shift is the least exponent precisely when the zero tuple minimizes `Q`. -/
theorem minExponent_eq_const_iff :
    D.minExponent = D.C ↔
      ∀ n : ι → ℕ, D.C ≤ quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) := by
  rw [← D.le_minExponent_iff, le_antisymm_iff, and_iff_right D.minExponent_le_const]

/-- In rank zero the only exponent is the constant shift. -/
@[simp]
theorem minExponent_of_isEmpty [IsEmpty ι] : D.minExponent = D.C := by
  simp [D.minExponent_eq_const_iff]

/-- The minimizers form a finite set. -/
theorem finite_minimizers :
    {n : ι → ℕ | quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) = D.minExponent}.Finite :=
  (D.northcott_quadraticExponent.finite_le D.minExponent).subset fun _ h ↦ le_of_eq h

/-- The multiplicity of the least exponent is positive. -/
theorem ncard_minimizers_pos :
    0 < {n : ι → ℕ | quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) = D.minExponent}.ncard :=
  (Set.ncard_pos D.finite_minimizers).mpr D.isLeast_minExponent.1

end NahmDatum

/-! ### The leading term for real data -/

variable (D : NahmDatum ℝ ι)

/-- After extracting the lowest exponential, a term tends to one at a minimizer
and to zero at every other index. -/
private theorem tendsto_normalized_nahmSummand (n : ι → ℕ) :
    Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * D.minExponent * τ)) * nahmSummand D n τ)
      atImInfty (𝓝 (if quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) = D.minExponent
        then 1 else 0)) := by
  set x := quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)
  have hq : Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * τ)) atImInfty (𝓝 0) := by
    simpa [Function.Periodic.qParam] using qParam_tendsto_atImInfty one_pos
  have hden : Tendsto (fun τ : ℍ ↦
      ∏ i, qPochhammer (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) (n i))
      atImInfty (𝓝 1) := by
    have hc : Continuous fun z : ℂ ↦ ∏ i, qPochhammer z z (n i) := by
      exact Differentiable.continuous (𝕜 := ℂ) (by fun_prop)
    simpa [Function.comp_def] using (hc.tendsto 0).comp hq
  have hnum : Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * ((x - D.minExponent : ℝ) : ℂ) * τ))
      atImInfty (𝓝 (if x = D.minExponent then 1 else 0)) := by
    have hx : D.minExponent ≤ x := D.minExponent_le n
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    rw [ite_eq_right (ne_of_gt h)]
    refine (qParam_tendsto_atImInfty (inv_pos.mpr (sub_pos.mpr h))).congr fun τ ↦ ?_
    rw [Function.Periodic.qParam, ofReal_inv, div_inv_eq_mul, mul_right_comm]
  simp only [nahmSummand_def, ← mul_div_assoc, ← Complex.exp_add]
  have hlim := hnum.div hden one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr fun τ ↦ ?_
  simp only [Pi.div_apply, x, ofReal_sub]
  ring_nf

/-- A summable bound independent of the horizontal coordinate and of the height above
`2π Im τ = 1`. The denominator is compared with the positive Euler product at `exp(-1)`. -/
private theorem norm_normalized_nahmSummand_le (n : ι → ℕ) (τ : ℍ) (hτ : 1 ≤ 2 * π * τ.im) :
    ‖cexp (-(2 * π * I * D.minExponent * τ)) * nahmSummand D n τ‖ ≤
      Real.exp D.minExponent * residueMajorantSummand D 1 n 1 := by
  have hq : ‖cexp (2 * π * I * τ)‖ ≤ Real.exp (-1) := by
    rw [Complex.norm_exp_two_pi_mul_I_mul, Real.exp_le_exp]
    exact neg_le_neg hτ
  have h₁ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hre : (-(2 * π * I * D.minExponent * (τ : ℂ))).re = 2 * π * τ.im * D.minExponent := by
    simp [mul_right_comm]
  rw [norm_mul, norm_exp, hre, norm_nahmSummand, residueMajorantSummand_def]
  simp only [coe_im, Nat.cast_one, one_pow, mul_one, Nat.div_one, ← mul_div_assoc, ← Real.exp_add]
  refine div_le_div₀ (by positivity) (Real.exp_le_exp.mpr ?_)
    (Finset.prod_pos fun i _ ↦ qPochhammer_exp_neg_pos one_pos _) ?_
  · linear_combination (D.minExponent_le n) * (2 * π * τ.im - 1)
  · exact Finset.prod_le_prod₀ (fun i _ ↦ (qPochhammer_exp_neg_pos one_pos _).le)
      fun i _ ↦ qPochhammer_le_norm_of_norm_le hq h₁ hq h₁ _

/-- The first coefficient of a Nahm sum counts the minimizers of its quadratic exponent.
The normalized sum converges uniformly in the real part of `τ`. -/
theorem tendsto_cexp_mul_analyticNahmSum :
    Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * D.minExponent * τ)) * analyticNahmSum D τ)
      atImInfty (𝓝 ({n : ι → ℕ |
        quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) = D.minExponent}.ncard : ℂ)) := by
  classical
  let s := {n : ι → ℕ | quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) = D.minExponent}
  have hcard : (s.ncard : ℂ) = ∑' n, if n ∈ s then (1 : ℂ) else 0 := by
    simpa only [Set.indicator, tsum_const, Nat.card_coe_set_eq, nsmul_eq_mul, mul_one] using
      tsum_subtype s (fun _ ↦ (1 : ℂ))
  rw [hcard]
  simp_rw [analyticNahmSum_def, ← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_residueMajorantSummand D 1 one_pos).mul_left (Real.exp D.minExponent))
    (tendsto_normalized_nahmSummand D) ?_
  have ht : Tendsto (fun τ : ℍ ↦ 2 * π * τ.im) atImInfty atTop :=
    tendsto_comap.const_mul_atTop (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with τ hτ n
  exact norm_normalized_nahmSummand_le D n τ hτ

/-- The order at infinity is the minimum of the quadratic exponent, without any
rationality or modularity assumption. -/
theorem orderAtInfty_analyticNahmSum :
    orderAtInfty (fun τ : ℍ ↦ analyticNahmSum D τ) = D.minExponent :=
  UpperHalfPlane.orderAtInfty_eq_of_tendsto_cexp_mul
    (Nat.cast_ne_zero.mpr D.ncard_minimizers_pos.ne') (tendsto_cexp_mul_analyticNahmSum D)

/-- Multiple minimizers contribute with the same sign to the leading coefficient. -/
theorem leadingCoeffAtInfty_analyticNahmSum :
    UpperHalfPlane.leadingCoeffAtInfty (fun τ : ℍ ↦ analyticNahmSum D τ) =
      ({n : ι → ℕ | quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) = D.minExponent}.ncard :
        ℂ) :=
  UpperHalfPlane.leadingCoeffAtInfty_eq_of_tendsto_cexp_mul
    (Nat.cast_ne_zero.mpr D.ncard_minimizers_pos.ne') (tendsto_cexp_mul_analyticNahmSum D)

/-! ### The cusp of a periodic Nahm sum -/

/-- Holomorphy of the Nahm sum in the upper half-plane manifold. -/
theorem mdifferentiable_analyticNahmSum : MDiff (fun τ : ℍ ↦ analyticNahmSum D τ) :=
  fun τ ↦ ((differentiableOn_analyticNahmSum D).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)).mdifferentiableAt.comp τ τ.mdifferentiable_coe

/-- Whenever a real Nahm sum has a positive period, it is meromorphic in that
cusp coordinate at zero. -/
theorem meromorphicAt_cuspFunction_analyticNahmSum {h : ℝ} (hh : 0 < h)
    (hper : Function.Periodic ((fun τ : ℍ ↦ analyticNahmSum D τ) ∘ ofComplex) h) :
    MeromorphicAt (cuspFunction h fun τ : ℍ ↦ analyticNahmSum D τ) 0 := by
  have hθ := UpperHalfPlane.isTheta_exp_of_tendsto_cexp_mul
    (Nat.cast_ne_zero.mpr D.ncard_minimizers_pos.ne') (tendsto_cexp_mul_analyticNahmSum D)
  refine UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp hh hper
    (.of_forall (mdifferentiable_analyticNahmSum D)) (C := -(2 * π * D.minExponent)) ?_
  exact hθ.isBigO.congr_right (fun τ ↦ by rw [neg_mul, mul_right_comm])

/-- The Laurent order scales with the period. In particular `h * min Q` is an
integer whenever the sum has period `h > 0`. -/
theorem order_laurentQExpansion_analyticNahmSum {h : ℝ} (hh : 0 < h)
    (hper : Function.Periodic ((fun τ : ℍ ↦ analyticNahmSum D τ) ∘ ofComplex) h) :
    ((UpperHalfPlane.laurentQExpansion h fun τ : ℍ ↦ analyticNahmSum D τ).order : ℝ) =
      h * D.minExponent := by
  have hmer := meromorphicAt_cuspFunction_analyticNahmSum D hh hper
  have hne : (UpperHalfPlane.laurentQExpansion h fun τ : ℍ ↦ analyticNahmSum D τ) ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_ne_zero,
      ← UpperHalfPlane.leadingCoeffAtInfty_eq_leadingCoeff_laurentQExpansion hh hper hmer,
      leadingCoeffAtInfty_analyticNahmSum]
    exact Nat.cast_ne_zero.mpr D.ncard_minimizers_pos.ne'
  have hord := (UpperHalfPlane.orderAtInfty_eq_coe_div_iff hh hper hmer).mpr
    ((UpperHalfPlane.orderTop_laurentQExpansion hmer).symm.trans
      (HahnSeries.order_eq_orderTop_of_ne_zero hne).symm)
  rw [orderAtInfty_analyticNahmSum, EReal.coe_eq_coe_iff, eq_div_iff hh.ne'] at hord
  exact hord.symm.trans (mul_comm _ _)

/-! ### The finite cover for rational data -/

variable (R : NahmDatum ℚ ι) {d : ℕ}

/-- Any denominator of the full quadratic exponent is a period of each summand.
The translation acts on the constant term as well as on the other terms of the exponent. -/
theorem periodic_nahmSummand (hd : IsQuadraticDenominator R.A R.B R.C d) (n : ι → ℕ) :
    Function.Periodic (nahmSummand R.toReal n) d := by
  obtain ⟨k, hk⟩ := hd.exists_intCast_eq fun i ↦ (n i : ℤ)
  have hQ := R.quadraticExponent_toReal fun i ↦ (n i : ℚ)
  simp only [Function.comp_def, Int.cast_natCast, Rat.cast_natCast] at hQ hk
  have hk' : ((quadraticExponent R.toReal.A R.toReal.B R.toReal.C
      (fun i ↦ (n i : ℝ)) : ℝ) : ℂ) * d = k := by
    rw [hQ, mul_comm]
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) hk.symm
  intro τ
  have hq : cexp (2 * π * I * (τ + d)) = cexp (2 * π * I * τ) := by
    simpa only [Int.cast_natCast] using exp_two_pi_mul_I_mul_add_intCast τ (d : ℤ)
  simp only [nahmSummand_def, hq, mul_assoc (2 * π * I)]
  rw [mul_add _ τ, hk', exp_two_pi_mul_I_mul_add_intCast]

/-- Periodicity in the upper half-plane coordinate of width `d`. -/
theorem periodic_analyticNahmSum_comp_ofComplex
    (hd : IsQuadraticDenominator R.A R.B R.C d) :
    Function.Periodic ((fun τ : ℍ ↦ analyticNahmSum R.toReal τ) ∘ ofComplex) d := by
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  rw [coe_vadd, add_comm, ofReal_natCast, analyticNahmSum_def, analyticNahmSum_def]
  exact tsum_congr fun n ↦ periodic_nahmSummand R hd n τ

/-- **Laurent–Puiseux expansion of a rational Nahm sum.** For every denominator
`d` of `Q`, the Laurent expansion in `q_d = exp(2πiτ/d)` converges to the analytic sum
on the entire upper half-plane. The exponent of `q` indexed by `j` is `j / d`, with
the branch fixed by `τ`. -/
theorem hasSum_laurentQExpansion_analyticNahmSum
    (hd : IsQuadraticDenominator R.A R.B R.C d) (τ : ℍ) :
    HasSum (fun j : ℤ ↦
      (UpperHalfPlane.laurentQExpansion d fun z : ℍ ↦ analyticNahmSum R.toReal z).coeff j *
        cexp (2 * π * I * j * τ / d)) (analyticNahmSum R.toReal τ) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  have hper := periodic_analyticNahmSum_comp_ofComplex R hd
  simpa only [Periodic.qParam_zpow, ofReal_natCast] using
    UpperHalfPlane.hasSum_laurentQExpansion_of_mdifferentiable hd' hper
      (mdifferentiable_analyticNahmSum R.toReal)
      (meromorphicAt_cuspFunction_analyticNahmSum R.toReal hd' hper) τ

end TauCeti
