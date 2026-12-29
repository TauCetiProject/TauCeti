/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Cusp.Infinity
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.LeadingAsymptotic
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import TauCeti.NumberTheory.ModularForms.Order.Radial
import TauCeti.Topology.Algebra.Order.Field

/-!
# The cusps of a modular Nahm sum

Let `D = (A, B, C)` be a real analytic Nahm datum whose Nahm sum `f = f_{A,B,C}` is invariant under
a subgroup `Γ` of finite index in `SL(2, ℤ)`, or more generally of positive strict level: `Γ`
contains all conjugates of some `T ^ N` with `N > 0`. The growth of `f` near the real line, which is
known for every datum, then determines much of its behaviour at the cusps. Let `Λ` be the Rogers
value of `A`, and put `λ = Λ / (4π²)`. This file proves the following.

* `f` is meromorphic at the cusps, so it is a weakly holomorphic modular function. This is not an
  assumption, but follows from the bound `f(τ) = O(exp (Λ / (2π Im τ)))`.
* The order of `f` at every cusp is at least `-λ`, and the order at the cusp `0` is `-λ`.
* Every exponent `Q(n)`, in particular `C`, is at least `-λ`, because the order at `∞` is
  `min Q(n)`.
* The number `λ` is rational.
* On the imaginary axis `f(i t / (2π)) = exp (Λ / t) (K_{A,B} + O(exp (-c / t)))` as `t → 0⁺`, with
  `c > 0`. For general data the remainder is only `O(t)`.
* The weight must be zero: `f` does not transform with a nonzero real weight, whatever the
  multiplier is.

Orders are taken with respect to `q = e(τ)` at `σ ∞`, that is, they are the values of
`UpperHalfPlane.orderAtInfty` on `f ∘ σ` for `σ ∈ SL(2, ℤ)`. They do not depend on `Γ`.

## Main results

* `TauCeti.isWeakForm_analyticNahmSum_iff`: an invariant Nahm sum is meromorphic at the cusps.
* `TauCeti.neg_nahmRogersValue_div_le_orderAtInfty_analyticNahmSum_smul`: the bound for the
  order at every cusp.
* `TauCeti.neg_nahmRogersValue_div_le_minExponent`: the bound for the exponents.
* `TauCeti.orderAtInfty_analyticNahmSum_S_smul`,
  `TauCeti.leadingCoeffAtInfty_analyticNahmSum_S_smul`: the order and the leading coefficient at
  `0`.
* `TauCeti.exists_nahmRogersValue_div_eq_div_strictLevel`: the rationality of `λ`.
* `TauCeti.isBigO_exp_neg_mul_analyticNahmSum_sub_exp`: the expansion on the imaginary axis.
* `TauCeti.weight_eq_zero_of_analyticNahmSum_smul_eq`: the weight is zero.

## References

* S. Garoufalidis, D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55 (2021),
  §7, Proposition 7.1; arXiv:1812.07690.
* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.3, Theorem 7.5 and Remark 7.7;
  arXiv:1712.04887.
* M. Vlasenko, S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), Theorem 2.3.
-/

public section

open Asymptotics Complex Filter Function UpperHalfPlane
open scoped Real Topology MatrixGroups ModularForm Manifold

namespace TauCeti

variable {ι : Type*} [Fintype ι] {Γ : Subgroup SL(2, ℤ)}

/-! ### Modular Nahm sums are weak forms -/

/-- A Nahm sum is holomorphic on the upper half-plane. -/
private theorem mdifferentiable_analyticNahmSum (D : NahmDatum ℝ ι) :
    MDiff fun τ : ℍ ↦ analyticNahmSum D τ :=
  UpperHalfPlane.mdifferentiable_iff.mpr <|
    (differentiableOn_analyticNahmSum D).congr fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]

/-- **A modular Nahm sum is meromorphic at the cusps.** A Nahm sum is a weakly holomorphic modular
function on a subgroup `Γ` of `SL(2, ℤ)` of positive strict level, for instance of finite index,
exactly when it is invariant under `Γ`. -/
theorem isWeakForm_analyticNahmSum_iff [NeZero Γ.strictLevel] (D : NahmDatum ℝ ι) :
    IsWeakForm Γ 0 (fun τ : ℍ ↦ analyticNahmSum D τ) ↔
      ∀ γ ∈ Γ, ∀ τ : ℍ, analyticNahmSum D (γ • τ : ℍ) = analyticNahmSum D τ := by
  have hiff (γ : SL(2, ℤ)) : (fun τ : ℍ ↦ analyticNahmSum D τ) ∣[(0 : ℤ)] γ =
      (fun τ : ℍ ↦ analyticNahmSum D τ) ↔
        ∀ τ : ℍ, analyticNahmSum D (γ • τ : ℍ) = analyticNahmSum D τ := by
    rw [ModularForm.SL_slash_zero, funext_iff]
  refine ⟨fun h γ hγ ↦ (hiff γ).1 (h.slash_eq γ hγ), fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_eventually_forall_norm_analyticNahmSum_le D
  obtain ⟨δ, hδ, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hC
  refine isWeakForm_of_norm_le_exp_div_im (C := C) (M := nahmRogersValue D.A / (2 * π))
    (mdifferentiable_analyticNahmSum D) (fun γ hγ ↦ (hiff γ).2 (h γ hγ)) hδ fun τ hτ ↦ ?_
  rw [div_div]
  exact hball ⟨τ.im_pos, hτ⟩ τ (coe_im τ)

/-! ### The bound at all cusps -/

/-- **Radial growth of a Nahm sum at a finite cusp.** For a matrix `σ = [a, b; c, d]` in `SL(2, ℤ)`
with `c ≠ 0`, `f(a / c + i y) = O(exp (Λ / (2π c² y)))` as `y → 0⁺`. -/
theorem isBigO_analyticNahmSum_radial (D : NahmDatum ℝ ι) {σ : SL(2, ℤ)} (hc : σ 1 0 ≠ 0) :
    (fun y : ℝ ↦ analyticNahmSum D (ofComplex ((σ 0 0 / σ 1 0 : ℝ) + y * I))) =O[𝓝[>] 0]
      fun y ↦ Real.exp (nahmRogersValue D.A / (2 * π * σ 1 0 ^ 2) / y) := by
  -- the matrices `σ` and `-σ` define the same path, so the lower-left entry may be taken positive
  have key {σ : SL(2, ℤ)} (hc : 0 < σ 1 0) :
      (fun y : ℝ ↦ analyticNahmSum D (ofComplex ((σ 0 0 / σ 1 0 : ℝ) + y * I))) =O[𝓝[>] 0]
        fun y ↦ Real.exp (nahmRogersValue D.A / (2 * π * σ 1 0 ^ 2) / y) := by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hc.le
    obtain ⟨C, hC⟩ := exists_eventually_forall_norm_analyticNahmSum_div_add_le D (m := m) (by omega)
    refine .of_bound C ?_
    filter_upwards [(tendsto_const_mul_nhdsGT_zero Real.two_pi_pos).eventually hC,
      self_mem_nhdsWithin] with y hy (hy₀ : 0 < y)
    have h := hy (σ 0 0) (hm ▸ Matrix.SpecialLinearGroup.isCoprime_col σ 0)
    rw [mul_div_cancel_left₀ y Real.two_pi_pos.ne'] at h
    rw [coe_ofComplex_add_mul_I hy₀, hm, Int.cast_natCast, Real.norm_eq_abs, Real.abs_exp,
      mul_comm (y : ℂ), div_div, mul_right_comm, mul_comm _ ((m : ℝ) ^ 2)]
    exact h
  rcases hc.lt_or_gt with hc | hc
  · simpa [neg_div_neg_eq] using key (σ := -σ) (by simpa using hc)
  · exact key hc

/-- **The orders of a modular Nahm sum at the cusps.** If the Nahm sum is invariant under a
subgroup of `SL(2, ℤ)` of positive strict level, then its order at every cusp `σ ∞`, measured in
`q = e(τ)` for `f ∘ σ`, is at least `-Λ / (4π²)`, where `Λ` is the Rogers value of `A`. The bound is
attained at the cusp `0`, by `TauCeti.orderAtInfty_analyticNahmSum_S_smul`. -/
theorem neg_nahmRogersValue_div_le_orderAtInfty_analyticNahmSum_smul [NeZero Γ.strictLevel]
    (D : NahmDatum ℝ ι)
    (h : ∀ γ ∈ Γ, ∀ τ : ℍ, analyticNahmSum D (γ • τ : ℍ) = analyticNahmSum D τ) (σ : SL(2, ℤ)) :
    ((-(nahmRogersValue D.A / (4 * π ^ 2)) : ℝ) : EReal) ≤
      orderAtInfty fun τ : ℍ ↦ analyticNahmSum D (σ • τ : ℍ) := by
  obtain ⟨γ, hγ, hc⟩ := Γ.exists_mem_mul_lowerLeft_ne_zero σ
  have hle := (((isWeakForm_analyticNahmSum_iff D).2 h).isBigO_radial_iff_le_orderAtInfty hc _).1
    (isBigO_analyticNahmSum_radial D hc)
  have hcR : ((γ * σ) 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  simp only [mul_smul, h γ hγ] at hle
  convert hle using 3
  field_simp
  ring

/-- The exponents `Q(n)`, `n ∈ ℕ^ι`, of a modular Nahm sum are all at least `-Λ / (4π²)`. By
`TauCeti.NahmDatum.minExponent_le_C` this holds in particular for the constant `C`. -/
theorem neg_nahmRogersValue_div_le_minExponent [NeZero Γ.strictLevel] (D : NahmDatum ℝ ι)
    (h : ∀ γ ∈ Γ, ∀ τ : ℍ, analyticNahmSum D (γ • τ : ℍ) = analyticNahmSum D τ) :
    -(nahmRogersValue D.A / (4 * π ^ 2)) ≤ D.minExponent := by
  have := neg_nahmRogersValue_div_le_orderAtInfty_analyticNahmSum_smul D h 1
  simpa only [one_smul, orderAtInfty_analyticNahmSum, EReal.coe_le_coe_iff] using this

/-! ### The cusp `0` -/

/-- The normalised Nahm sum at `i / t` in terms of its transform under `S` at `i t`. -/
private theorem exp_mul_analyticNahmSum_eq_S_smul (D : NahmDatum ℝ ι) {t : ℝ} (ht : 0 < t) :
    (Real.exp (-(nahmRogersValue D.A / (2 * π / t))) : ℂ) *
        analyticNahmSum D (I * ((2 * π / t / (2 * π) : ℝ) : ℂ)) =
      cexp (-(2 * π * I * (-(nahmRogersValue D.A / (4 * π ^ 2)) : ℝ) * ((0 : ℝ) + t * I))) *
        analyticNahmSum D (ModularGroup.S • ofComplex ((0 : ℝ) + t * I) : ℍ) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [ModularGroup.coe_S_smul, coe_ofComplex_add_mul_I ht, ofReal_exp]
  congr 2
  · push_cast
    field_simp
    linear_combination (-4 * nahmRogersValue D.A * t : ℂ) * I_sq
  · push_cast
    field_simp
    linear_combination (t : ℂ) * I_sq

/-- The leading asymptotics on the imaginary axis, as a limit for the transform under `S`. -/
private theorem tendsto_cexp_mul_analyticNahmSum_S_smul [DecidableEq ι] (D : NahmDatum ℝ ι) :
    Tendsto (fun t : ℝ ↦
      cexp (-(2 * π * I * (-(nahmRogersValue D.A / (4 * π ^ 2)) : ℝ) * ((0 : ℝ) + t * I))) *
        analyticNahmSum D (ModularGroup.S • ofComplex ((0 : ℝ) + t * I) : ℍ)) atTop
      (𝓝 (nahmLeadingConstant D.A D.B : ℂ)) := by
  have hlim : Tendsto (fun t : ℝ ↦ 2 * π / t) atTop (𝓝[>] 0) :=
    ((tendsto_const_mul_nhdsGT_zero Real.two_pi_pos).comp tendsto_inv_atTop_nhdsGT_zero).congr
      fun t ↦ (div_eq_mul_inv _ t).symm
  exact ((tendsto_exp_neg_mul_analyticNahmSum D).comp hlim).congr'
    ((eventually_gt_atTop 0).mono fun t ht ↦ exp_mul_analyticNahmSum_eq_S_smul D ht)

section Zero

variable [NeZero Γ.strictLevel] (D : NahmDatum ℝ ι)
    (h : ∀ γ ∈ Γ, ∀ τ : ℍ, analyticNahmSum D (γ • τ : ℍ) = analyticNahmSum D τ)

include h

/-- The transform of a modular Nahm sum under `S` is periodic and meromorphic at `i∞`. -/
private theorem periodic_and_meromorphicAt_S_smul :
    (0 : ℝ) < Γ.strictLevel ∧
      Periodic ((fun τ : ℍ ↦ analyticNahmSum D (ModularGroup.S • τ : ℍ)) ∘ ofComplex)
        Γ.strictLevel ∧
      MeromorphicAt (cuspFunction Γ.strictLevel
        fun τ : ℍ ↦ analyticNahmSum D (ModularGroup.S • τ : ℍ)) 0 := by
  have hf := (isWeakForm_analyticNahmSum_iff D).2 h
  have hper := periodic_slash_comp_ofComplex hf.slash_eq ModularGroup.S
  have hmer := hf.meromorphicAt_cuspFunction_slash ModularGroup.S
  rw [ModularForm.SL_slash_zero] at hper hmer
  exact ⟨Nat.cast_pos.2 (NeZero.pos _), hper, hmer⟩

/-- **The order of a modular Nahm sum at the cusp `0`** is `-Λ / (4π²)`. -/
theorem orderAtInfty_analyticNahmSum_S_smul :
    orderAtInfty (fun τ : ℍ ↦ analyticNahmSum D (ModularGroup.S • τ : ℍ)) =
      (-(nahmRogersValue D.A / (4 * π ^ 2)) : ℝ) := by
  classical
  obtain ⟨hN, hper, hmer⟩ := periodic_and_meromorphicAt_S_smul D h
  exact UpperHalfPlane.orderAtInfty_eq_of_tendsto_vertical
    hN hper hmer 0 (ofReal_ne_zero.2 (nahmLeadingConstant_pos D.posDef.posSemidef
      (existsUnique_nahmEq D.posDef) D.B).ne') (tendsto_cexp_mul_analyticNahmSum_S_smul D)

/-- The leading coefficient of a modular Nahm sum at the cusp `0`, for the matrix `S`, is the
constant `K_{A,B}` of its asymptotics on the imaginary axis. -/
theorem leadingCoeffAtInfty_analyticNahmSum_S_smul [DecidableEq ι] :
    UpperHalfPlane.leadingCoeffAtInfty
      (fun τ : ℍ ↦ analyticNahmSum D (ModularGroup.S • τ : ℍ)) = nahmLeadingConstant D.A D.B := by
  obtain ⟨hN, hper, hmer⟩ := periodic_and_meromorphicAt_S_smul D h
  exact UpperHalfPlane.leadingCoeffAtInfty_eq_of_tendsto_vertical
    hN hper hmer 0 (ofReal_ne_zero.2 (nahmLeadingConstant_pos D.posDef.posSemidef
      (existsUnique_nahmEq D.posDef) D.B).ne') (tendsto_cexp_mul_analyticNahmSum_S_smul D)

/-- **Rationality of the Rogers value.** If a Nahm sum is invariant under a subgroup `Γ` of
positive strict level, then `Λ / (4π²)` is a rational number, whose denominator divides the
strict level of `Γ`. -/
theorem exists_nahmRogersValue_div_eq_div_strictLevel :
    ∃ n : ℕ, nahmRogersValue D.A / (4 * π ^ 2) = n / Γ.strictLevel := by
  obtain ⟨hN, hper, hmer⟩ := periodic_and_meromorphicAt_S_smul D h
  have hord := orderAtInfty_analyticNahmSum_S_smul D h
  obtain ⟨n, hn⟩ := UpperHalfPlane.exists_orderAtInfty_eq_coe_div hN hper hmer
    (hord ▸ EReal.coe_ne_top _)
  rw [hord, EReal.coe_eq_coe_iff, neg_eq_iff_eq_neg, ← neg_div] at hn
  have h0 : 0 ≤ nahmRogersValue D.A / (4 * π ^ 2) := by
    have := nahmRogersValue_nonneg D.A
    positivity
  rw [hn, le_div_iff₀ hN, zero_mul] at h0
  lift -n to ℕ using (by exact_mod_cast h0) with m hm
  refine ⟨m, hn.trans ?_⟩
  rw [← Int.cast_neg, ← hm, Int.cast_natCast]

omit [NeZero Γ.strictLevel] in
/-- **The expansion of a modular Nahm sum on the imaginary axis** has an exponentially small
remainder: `exp (-Λ / t) f(i t / (2π)) = K_{A,B} + O(exp (-4π² / (N t)))` as `t → 0⁺`, for `N` the
strict level of `Γ`. If `N = 0`, this says that the left-hand side is bounded. -/
theorem isBigO_exp_neg_mul_analyticNahmSum_sub_exp [DecidableEq ι] :
    (fun t : ℝ ↦ (Real.exp (-(nahmRogersValue D.A / t)) : ℂ) *
      analyticNahmSum D (I * ((t / (2 * π) : ℝ) : ℂ)) -
        (nahmLeadingConstant D.A D.B : ℂ)) =O[𝓝[>] 0]
      fun t ↦ Real.exp (-(4 * π ^ 2 / (Γ.strictLevel * t))) := by
  rcases eq_zero_or_neZero Γ.strictLevel with h0 | _
  · simpa [h0] using ((tendsto_exp_neg_mul_analyticNahmSum D).sub_const _).isBigO_one ℝ
  obtain ⟨hN, hper, hmer⟩ := periodic_and_meromorphicAt_S_smul D h
  have hlim : Tendsto (fun t : ℝ ↦ 2 * π / t) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop Real.two_pi_pos).congr
      fun t ↦ (div_eq_mul_inv _ t).symm
  have hO := (UpperHalfPlane.isBigO_cexp_mul_sub_leadingCoeffAtInfty hN hper hmer).comp_tendsto
    ((tendsto_ofComplex_add_mul_I_atTop_atImInfty 0).comp hlim)
  rw [orderAtInfty_analyticNahmSum_S_smul D h, leadingCoeffAtInfty_analyticNahmSum_S_smul D h,
    EReal.toReal_coe] at hO
  refine hO.congr' ?_ ?_ <;> filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) <;>
    have ht' : 0 < 2 * π / t := by positivity
  · have := exp_mul_analyticNahmSum_eq_S_smul D ht'
    rw [div_div_cancel₀ Real.two_pi_pos.ne'] at this
    simp only [Function.comp_apply]
    rw [this, coe_ofComplex_add_mul_I ht']
  · simp only [Function.comp_apply]
    rw [im_ofComplex_add_mul_I ht']
    congr 2
    field_simp
    norm_num

/-- For a modular Nahm sum, all the coefficients of positive powers of `t` in the expansion of
`exp (-Λ / t) f(i t / (2π))` vanish. -/
theorem isBigO_exp_neg_mul_analyticNahmSum_sub_pow [DecidableEq ι] (K : ℕ) :
    (fun t : ℝ ↦ (Real.exp (-(nahmRogersValue D.A / t)) : ℂ) *
      analyticNahmSum D (I * ((t / (2 * π) : ℝ) : ℂ)) -
        (nahmLeadingConstant D.A D.B : ℂ)) =O[𝓝[>] 0] fun t ↦ t ^ K := by
  have hN := (periodic_and_meromorphicAt_S_smul D h).1
  refine (isBigO_exp_neg_mul_analyticNahmSum_sub_exp D h).trans
    (((isLittleO_exp_neg_mul_inv_pow_atTop (c := 4 * π ^ 2 / Γ.strictLevel) (by positivity)
      K).comp_tendsto tendsto_inv_nhdsGT_zero).isBigO.congr (fun t ↦ ?_) fun t ↦ ?_)
  · rw [Function.comp_apply, neg_mul, ← div_eq_mul_inv, div_div]
  · rw [Function.comp_apply, inv_pow, inv_inv]

end Zero

/-! ### The weight -/

/-- The matrix `γ = S T^N S⁻¹` carries `S τ` to `S (τ + N)`. -/
private theorem conj_T_pow_smul_S_smul (N : ℕ) (τ : ℍ) :
    (ModularGroup.S * ModularGroup.T ^ N * ModularGroup.S⁻¹) • (ModularGroup.S • τ : ℍ) =
      ModularGroup.S • ((N : ℝ) +ᵥ τ : ℍ) := by
  rw [smul_smul, inv_mul_cancel_right, mul_smul, ← zpow_natCast, modular_T_zpow_smul,
    Int.cast_natCast]

/-- For the principal branch, the factor `(c z + d) ^ w` of `S T^N S⁻¹` at `z = S τ` is the quotient
of `(τ + N) ^ w` by `τ ^ w`. -/
private theorem denom_conj_T_pow_cpow_mul (N : ℕ) (w : ℂ) (τ : ℍ) :
    denom (ModularGroup.S * ModularGroup.T ^ N * ModularGroup.S⁻¹ : SL(2, ℤ))
      (ModularGroup.S • τ : ℍ) ^ w * (τ : ℂ) ^ w = (((N : ℝ) +ᵥ τ : ℍ) : ℂ) ^ w := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hT : ((ModularGroup.T ^ N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, (N : ℤ); 0, 1] := by
    exact_mod_cast ModularGroup.coe_T_zpow N
  have hd : denom (ModularGroup.S * ModularGroup.T ^ N * ModularGroup.S⁻¹ : SL(2, ℤ))
      (ModularGroup.S • τ : ℍ) = 1 + N * (τ : ℂ)⁻¹ := by
    rw [ModularGroup.denom_apply, ModularGroup.coe_S_smul]
    simp [hT, ModularGroup.coe_S, Matrix.SpecialLinearGroup.coe_inv, add_comm,
      div_eq_mul_inv]
  have hmul : (1 + N * (τ : ℂ)⁻¹) * τ = ((N : ℝ) +ᵥ τ : ℍ) := by
    rw [add_mul, inv_mul_cancel_right₀ τ.ne_zero, coe_vadd, one_mul, add_comm, ofReal_natCast]
  -- the arguments lie in `(-π, 0)` and in `(0, π)`
  have h₁ : (1 + N * (τ : ℂ)⁻¹).arg < 0 := by
    have h := div_pos (mul_pos (Nat.cast_pos.2 hN) τ.im_pos) (normSq_pos.2 τ.ne_zero)
    rw [arg_neg_iff]
    simpa [inv_im, neg_div, mul_div_assoc] using h
  have h₂ : 0 ≤ (τ : ℂ).arg := arg_nonneg_iff.2 τ.im_pos.le
  rw [hd, ← mul_cpow ⟨?_, ?_⟩, hmul]
  · linarith [neg_pi_lt_arg (1 + N * (τ : ℂ)⁻¹)]
  · linarith [arg_le_pi (τ : ℂ)]

/-- On a half-strip the function `τ ^ (-w) f(S τ)` grows at most exponentially in `Im τ`. -/
private theorem exists_norm_cpow_mul_analyticNahmSum_S_smul_le (D : NahmDatum ℝ ι) (w N : ℝ) :
    ∃ A B C : ℝ, ∀ τ : ℍ, 0 ≤ τ.re → τ.re ≤ N → C ≤ τ.im →
      ‖(τ : ℂ) ^ (-w : ℂ) * analyticNahmSum D (ModularGroup.S • τ : ℍ)‖ ≤
        A * Real.exp (B * τ.im) := by
  obtain ⟨C, hC⟩ := exists_eventually_forall_norm_analyticNahmSum_le D
  obtain ⟨δ, hδ, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hC
  have hc : ModularGroup.S 1 0 ≠ 0 := by simp
  set P : ℝ := |(ModularGroup.S 1 0 : ℝ)| * (N + 1) + |(ModularGroup.S 1 1 : ℝ)|
  refine ⟨|C|, |w| * P + |nahmRogersValue D.A / (2 * π)| * P ^ 2, max 1 (δ⁻¹ + 1),
    fun τ h₀ h₁ hτ ↦ ?_⟩
  have hτ₁ : 1 ≤ τ.im := (le_max_left _ _).trans hτ
  obtain ⟨hlow, hup⟩ := UpperHalfPlane.norm_denom_mem_Icc hc h₀ h₁ hτ₁
  rw [ModularGroup.denom_S] at hlow hup
  have hpow : ‖(τ : ℂ) ^ (-w : ℂ)‖ ≤ Real.exp (|w| * P * τ.im) := by
    rw [← ofReal_neg, norm_cpow_real, Real.rpow_def_of_pos (norm_pos_iff.2 τ.ne_zero),
      Real.exp_le_exp, mul_comm, mul_assoc]
    have := Real.log_nonneg (hτ₁.trans hlow)
    gcongr
    · exact neg_le_abs w
    · exact (Real.log_le_self (norm_nonneg _)).trans hup
  rw [norm_mul, add_mul, Real.exp_add, mul_left_comm]
  refine mul_le_mul hpow (UpperHalfPlane.norm_smul_le_exp_of_norm_le_exp_div_im
    (f := fun τ : ℍ ↦ analyticNahmSum D τ) hδ (fun τ hτ ↦ ?_) hc h₀ h₁ hτ) (norm_nonneg _)
    (Real.exp_pos _).le
  rw [div_div]
  exact hball ⟨τ.im_pos, hτ⟩ τ (coe_im τ)

/-- The asymptotics on the imaginary axis, in terms of the absolute value of `τ ^ (-w) f(S τ)`. -/
private theorem tendsto_rpow_mul_exp_mul_norm_S_smul [DecidableEq ι] (D : NahmDatum ℝ ι) (w : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ w * Real.exp (-(nahmRogersValue D.A / (2 * π)) * t) *
      ‖((ofComplex ((0 : ℝ) + t * I) : ℍ) : ℂ) ^ (-w : ℂ) *
        analyticNahmSum D (ModularGroup.S • ofComplex ((0 : ℝ) + t * I) : ℍ)‖) atTop
      (𝓝 ‖(nahmLeadingConstant D.A D.B : ℂ)‖) := by
  refine (tendsto_cexp_mul_analyticNahmSum_S_smul D).norm.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hexp : cexp (-(2 * π * I * (-(nahmRogersValue D.A / (4 * π ^ 2)) : ℝ) *
      ((0 : ℝ) + t * I))) = (Real.exp (-(nahmRogersValue D.A / (2 * π)) * t) : ℂ) := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [ofReal_exp]
    congr 1
    push_cast
    field_simp
    linear_combination (4 * nahmRogersValue D.A * t : ℂ) * I_sq
  have hnorm : ‖((ofComplex ((0 : ℝ) + t * I) : ℍ) : ℂ)‖ = t := by
    rw [coe_ofComplex_add_mul_I ht]
    simp [abs_of_pos ht]
  rw [hexp, norm_mul, norm_mul, ← ofReal_neg, norm_cpow_real, hnorm, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_mul_mul_comm, Real.rpow_neg ht.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos ht w).ne', one_mul]

/-- **A modular Nahm sum has weight zero.** Suppose that for every `γ = [a, b; c, d]` in a
subgroup of `SL(2, ℤ)` of positive strict level the Nahm sum satisfies
`f(γ τ) = μ (c τ + d) ^ w f(τ)`, with real `w` and with a constant `μ` that depends on `γ`. Then
`w = 0`. The power is the principal branch. Nothing is assumed about the multiplier `μ`. -/
theorem weight_eq_zero_of_analyticNahmSum_smul_eq [NeZero Γ.strictLevel] (D : NahmDatum ℝ ι) {w : ℝ}
    (h : ∀ γ ∈ Γ, ∃ μ : ℂ, ∀ τ : ℍ,
      analyticNahmSum D (γ • τ : ℍ) = μ * denom γ τ ^ (w : ℂ) * analyticNahmSum D τ) : w = 0 := by
  classical
  obtain ⟨μ, hμ⟩ := h _ (Γ.conj_T_pow_strictLevel_mem ModularGroup.S)
  obtain ⟨A, B, C, hbound⟩ :=
    exists_norm_cpow_mul_analyticNahmSum_S_smul_le D w Γ.strictLevel
  have hK := (nahmLeadingConstant_pos D.posDef.posSemidef (existsUnique_nahmEq D.posDef) D.B).ne'
  -- `τ ^ (-w) f(S τ)` is periodic up to the constant `μ`
  refine UpperHalfPlane.eq_zero_of_tendsto_rpow_mul_exp_mul_norm ?_
    (Nat.cast_pos.2 (NeZero.pos _)) (fun τ ↦ ?_) hbound
    (norm_ne_zero_iff.2 (ofReal_ne_zero.2 hK)) (tendsto_rpow_mul_exp_mul_norm_S_smul D w)
    (μ := μ)
  · have hS := (mdifferentiable_analyticNahmSum D).slash 0 ModularGroup.S
    rw [← ModularForm.SL_slash, ModularForm.SL_slash_zero] at hS
    refine MDifferentiable.mul (UpperHalfPlane.mdifferentiable_iff.mpr ?_) hS
    refine (differentiableOn_id.cpow_const (c := -w) fun z (hz : 0 < z.im) ↦ .inr hz.ne').congr
      fun z hz ↦ ?_
    simp [ofComplex_apply_of_im_pos hz]
  · have hτ : (τ : ℂ) ^ (w : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, τ.ne_zero]
    have hτN : (((Γ.strictLevel : ℝ) +ᵥ τ : ℍ) : ℂ) ^ (w : ℂ) ≠ 0 := by
      simp [-coe_vadd, cpow_eq_zero_iff, UpperHalfPlane.ne_zero]
    rw [← conj_T_pow_smul_S_smul, hμ, cpow_neg, cpow_neg]
    field_simp
    rw [← denom_conj_T_pow_cpow_mul]
    ring

end TauCeti
