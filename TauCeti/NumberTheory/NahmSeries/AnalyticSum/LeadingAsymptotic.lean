/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.ResidueMajorant
public import TauCeti.NumberTheory.NahmSeries.RogersValue
import TauCeti.NumberTheory.NahmSeries.AnalyticSum.RadialExpansion.Basic
import TauCeti.Topology.Algebra.Order.Field

/-!
# The leading asymptotics of a Nahm sum on the imaginary axis

Let `D = (A, B, C)` be a real analytic Nahm datum in `N` variables, let `x` be the positive solution
of the Nahm equations of `A`, and let `Λ` be its Rogers value. This file proves

`f_{A,B,C}(i t / (2π)) = exp (Λ / t) (K_{A,B} + O(t))` as `t → 0⁺`,

with the positive constant `K_{A,B} = (det H) ^ (-1/2) ∏ i, x i ^ B i (1 - x i) ^ (-1/2)`
(`TauCeti.nahmLeadingConstant`), where `H = A + diag (x / (1 - x))`. By the split along residue
classes modulo `m`, the residue majorant satisfies

`M_{A,B,C;m}(t) = exp (Λ / (m² t)) (∑_s K_{A,(As+B)/m} + O(t))`,

where `s` runs over the residues modulo `m`. As the residue majorant bounds the Nahm sum near every
primitive `m`-th root of unity, this gives the growth bound
`f_{A,B,C}(a / m + i t / (2π)) = O(exp (Λ / (m² t)))` for every fraction `a / m` in lowest terms.
No condition relates `m` to the denominators of `A` and `B`, which may be irrational.

The first formula is the case `K = 1` of the expansion to all orders
`TauCeti.isBigO_exp_neg_mul_analyticNahmSum_sub_sum`, and the other results follow from it.

## Main results

* `TauCeti.isBigO_exp_neg_mul_residueMajorant_sub`: the asymptotics of the residue majorant.
* `TauCeti.isBigO_exp_neg_mul_analyticNahmSum_sub`, `TauCeti.tendsto_exp_neg_mul_analyticNahmSum`:
  the asymptotics of the Nahm sum on the imaginary axis.
* `TauCeti.isBigO_residueMajorant`: the residue majorant is `O(exp (Λ / (m² t)))`.
* `TauCeti.exists_eventually_forall_norm_analyticNahmSum_le`: the bound
  `‖f(τ)‖ ≤ C exp (Λ / (2π Im τ))` for small `Im τ`, uniformly in `Re τ`;
  `TauCeti.exists_forall_norm_analyticNahmSum_le_exp_div_im`: the same bound for `Im τ < δ`, on `ℍ`.
* `TauCeti.exists_eventually_forall_norm_analyticNahmSum_div_add_le`: the bound
  `‖f(a / m + i t / (2π))‖ ≤ C exp (Λ / (m² t))` for small `t`, uniformly in `a` prime to `m`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), Proposition 2.2 and §4.2–§4.3; arXiv:1812.07690.
* M. Vlasenko, S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), Theorem 2.3.
* D. Zagier, *The dilogarithm function*, in: Frontiers in Number Theory, Physics, and Geometry II,
  Springer (2007), Chapter II, §3.
-/

public section

open Asymptotics Filter Matrix
open scoped Real Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The asymptotics on the imaginary axis -/

/-- **The leading asymptotics of a Nahm sum on the imaginary axis.** As `t → 0⁺`,

`f_{A,B,C}(i t / (2π)) = exp (Λ / t) (K_{A,B} + O(t))`.

This is the first case of the expansion `TauCeti.isBigO_exp_neg_mul_analyticNahmSum_sub_sum`. -/
theorem isBigO_exp_neg_mul_analyticNahmSum_sub [DecidableEq ι] (D : NahmDatum ℝ ι) :
    (fun t : ℝ ↦ (Real.exp (-(nahmRogersValue D.A / t)) : ℂ) *
      analyticNahmSum D (Complex.I * ((t / (2 * π) : ℝ) : ℂ)) -
        (nahmLeadingConstant D.A D.B : ℂ)) =O[𝓝[>] 0] fun t ↦ t := by
  simpa [- Complex.ofReal_div] using
    isBigO_exp_neg_mul_analyticNahmSum_sub_sum D 1

/-- The leading asymptotics of `f_{A,B,C}(i ε / (2π))`, as a real sum. -/
private theorem isBigO_exp_neg_mul_residueMajorant_one_sub [DecidableEq ι] (D : NahmDatum ℝ ι) :
    (fun ε ↦ Real.exp (-(nahmRogersValue D.A / ε)) * residueMajorant D 1 ε -
      nahmLeadingConstant D.A D.B) =O[𝓝[>] 0] fun ε ↦ ε := by
  refine .of_norm_left ((isBigO_exp_neg_mul_analyticNahmSum_sub D).norm_left.congr_left fun t ↦ ?_)
  rw [← ofReal_residueMajorant_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real]

/-- **The leading asymptotics of the residue majorant.** As `t → 0⁺`,

`M_{A,B,C;m}(t) = exp (Λ / (m² t)) (∑_s K_{A,(As+B)/m} + O(t))`,

where `s` runs over the tuples of residues modulo `m`. -/
theorem isBigO_exp_neg_mul_residueMajorant_sub [DecidableEq ι] (D : NahmDatum ℝ ι) (m : ℕ)
    [NeZero m] :
    (fun t ↦ Real.exp (-(nahmRogersValue D.A / (m ^ 2 * t))) * residueMajorant D m t -
      ∑ s : ι → Fin m, nahmLeadingConstant D.A (D.residue m fun i ↦ s i).B) =O[𝓝[>] 0]
        fun t ↦ t := by
  have hm : (0 : ℝ) < m ^ 2 := by have := NeZero.pos m; positivity
  have hmt : Tendsto (fun t : ℝ ↦ m ^ 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_const_mul_nhdsGT_zero hm
  have hsum : (fun t ↦ ∑ s : ι → Fin m,
      (Real.exp (-t * quadraticExponent D.A D.B D.C fun i ↦ (s i : ℝ)) *
        (Real.exp (-(nahmRogersValue D.A / (m ^ 2 * t))) *
          residueMajorant (D.residue m fun i ↦ s i) 1 (m ^ 2 * t)) -
        nahmLeadingConstant D.A (D.residue m fun i ↦ s i).B)) =O[𝓝[>] 0] fun t ↦ t := by
    refine .fun_sum fun s _ ↦ ?_
    set Q := quadraticExponent D.A D.B D.C fun i ↦ (s i : ℝ)
    set K := nahmLeadingConstant D.A (D.residue m fun i ↦ s i).B
    have h₁ : (fun t ↦ Real.exp (-(nahmRogersValue D.A / (m ^ 2 * t))) *
        residueMajorant (D.residue m fun i ↦ s i) 1 (m ^ 2 * t) - K) =O[𝓝[>] 0] fun t ↦ t := by
      have h := isBigO_exp_neg_mul_residueMajorant_one_sub (D.residue m fun i ↦ s i)
      rw [NahmDatum.residue_A] at h
      exact (h.comp_tendsto hmt).trans (isBigO_const_mul_self _ _ _)
    have h₂ : (fun t : ℝ ↦ Real.exp (-t * Q) - 1) =O[𝓝[>] 0] fun t ↦ t := by
      have : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp (-t * Q)) 0 := by fun_prop
      simpa using this.isBigO_sub.mono nhdsWithin_le_nhds
    have h₃ : (fun t : ℝ ↦ Real.exp (-t * Q)) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t * Q)).tendsto 0).isBigO_one ℝ
        |>.mono nhdsWithin_le_nhds
    refine (((h₃.mul h₁).congr_right fun _ ↦ one_mul _).add
      (h₂.const_mul_left K)).congr_left fun t ↦ ?_
    ring
  refine hsum.congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hsplit : residueMajorant D m t = ∑ s : ι → Fin m,
      Real.exp (-t * quadraticExponent D.A D.B D.C fun i ↦ (s i : ℝ)) *
        residueMajorant (D.residue m fun i ↦ s i) 1 (m ^ 2 * t) := by
    rw [← Complex.ofReal_inj, ofReal_residueMajorant D m ht, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, ofReal_residueMajorant_one]
  rw [Finset.sum_sub_distrib, hsplit, Finset.mul_sum]
  exact congrArg (· - _) (Finset.sum_congr rfl fun s _ ↦ mul_left_comm _ _ _)

/-- As `t → 0⁺`, the product `exp (-Λ / t) f_{A,B,C}(i t / (2π))` tends to the positive constant
`K_{A,B}`. -/
theorem tendsto_exp_neg_mul_analyticNahmSum [DecidableEq ι] (D : NahmDatum ℝ ι) :
    Tendsto (fun t : ℝ ↦ (Real.exp (-(nahmRogersValue D.A / t)) : ℂ) *
      analyticNahmSum D (Complex.I * ((t / (2 * π) : ℝ) : ℂ))) (𝓝[>] 0)
        (𝓝 (nahmLeadingConstant D.A D.B : ℂ)) :=
  tendsto_sub_nhds_zero_iff.1 ((isBigO_exp_neg_mul_analyticNahmSum_sub D).trans_tendsto
    (tendsto_id.mono_left nhdsWithin_le_nhds))

/-! ### Growth at the rational points -/

/-- The residue majorant is `O(exp (Λ / (m² t)))` as `t → 0⁺`. -/
theorem isBigO_residueMajorant (D : NahmDatum ℝ ι) (m : ℕ) [NeZero m] :
    residueMajorant D m =O[𝓝[>] 0] fun t ↦ Real.exp (nahmRogersValue D.A / (m ^ 2 * t)) := by
  classical
  have h₁ : (fun t ↦ Real.exp (-(nahmRogersValue D.A / (m ^ 2 * t))) * residueMajorant D m t)
      =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
    (tendsto_sub_nhds_zero_iff.1 ((isBigO_exp_neg_mul_residueMajorant_sub D m).trans_tendsto
      (tendsto_id.mono_left nhdsWithin_le_nhds))).isBigO_one ℝ
  refine ((isBigO_refl (fun t ↦ Real.exp (nahmRogersValue D.A / (m ^ 2 * t))) _).mul h₁).congr
    (fun t ↦ ?_) fun t ↦ mul_one _
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **Growth near the real line.** For small `Im τ`, uniformly in `Re τ`,
`‖f(τ)‖ ≤ C exp (Λ / (2π Im τ))`. -/
theorem exists_eventually_forall_norm_analyticNahmSum_le (D : NahmDatum ℝ ι) :
    ∃ C, ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ τ : ℂ, τ.im = y →
      ‖analyticNahmSum D τ‖ ≤ C * Real.exp (nahmRogersValue D.A / (2 * π * y)) := by
  obtain ⟨C, hC⟩ := (isBigO_residueMajorant D 1).bound
  have h2π : Tendsto (fun y : ℝ ↦ 2 * π * y) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_const_mul_nhdsGT_zero Real.two_pi_pos
  refine ⟨C, ?_⟩
  filter_upwards [h2π.eventually hC, self_mem_nhdsWithin] with y hy hy₀ τ hτ
  subst hτ
  simp only [Nat.cast_one, one_pow, one_mul, Real.norm_eq_abs, Real.abs_exp] at hy
  exact (norm_analyticNahmSum_le_residueMajorant_one D hy₀).trans ((le_abs_self _).trans hy)

/-- **Growth near the real line**, with an explicit range: there are `C` and `δ > 0` such that
`‖f(τ)‖ ≤ C exp (Λ / (2π Im τ))` for all `τ` in the upper half-plane with `Im τ < δ`. -/
theorem exists_forall_norm_analyticNahmSum_le_exp_div_im (D : NahmDatum ℝ ι) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ τ : UpperHalfPlane, τ.im < δ →
      ‖analyticNahmSum D τ‖ ≤ C * Real.exp (nahmRogersValue D.A / (2 * π) / τ.im) := by
  obtain ⟨C, hC⟩ := exists_eventually_forall_norm_analyticNahmSum_le D
  obtain ⟨δ, hδ, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hC
  refine ⟨C, δ, hδ, fun τ hτ ↦ ?_⟩
  rw [div_div]
  exact hball ⟨τ.im_pos, hτ⟩ τ (UpperHalfPlane.coe_im τ)

/-- **Growth at the rational points.** For small `t > 0`, uniformly in the integers `a` prime to
`m`, `‖f(a / m + i t / (2π))‖ ≤ C exp (Λ / (m² t))`. -/
theorem exists_eventually_forall_norm_analyticNahmSum_div_add_le (D : NahmDatum ℝ ι) {m : ℕ}
    (hm : m ≠ 0) :
    ∃ C, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a : ℤ, IsCoprime a m →
      ‖analyticNahmSum D ((a / m : ℝ) + Complex.I * ((t / (2 * π) : ℝ) : ℂ))‖ ≤
        C * Real.exp (nahmRogersValue D.A / (m ^ 2 * t)) := by
  have : NeZero m := ⟨hm⟩
  obtain ⟨C, hC⟩ := (isBigO_residueMajorant D m).bound
  refine ⟨(Real.exp (m ^ 2) * m ^ m) ^ Fintype.card ι * C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with t ht ht₀ a ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp] at ht
  rw [mul_assoc]
  exact (norm_analyticNahmSum_div_add_le_mul_residueMajorant D hm ha ht₀).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) (by positivity))

end TauCeti
