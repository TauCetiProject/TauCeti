/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.NumberTheory.Nahm.Datum
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import TauCeti.Algebra.Ring.QPochhammer.Order
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Bounds
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

/-!
# The analytic Nahm sum

Let `D = (A, B, C)` be a real analytic Nahm datum (`TauCeti.NahmDatum ℝ ι`): `A` is positive
definite, and `Q(n) = ½ nᵀ A n + B ⬝ᵥ n + C` is its quadratic exponent. The *Nahm sum* of `D` is

  `f_{A,B,C}(τ) = ∑_{n ∈ ℕ^ι} e(Q(n) τ) / ∏ i, (q; q)_{n i}`,  `q = e(τ)`,  `e(s) = exp(2πis)`,

for `τ` in the upper half-plane. Its numerators are `e(Q(n) τ)` rather than powers of `q`, since
`Q(n)` is a real number: `f_{A,B,C}` is a function of `τ` that in general does not factor through
`q`.

The sum converges absolutely, and normally on every compact subset of the upper half-plane, so it
is holomorphic there. On a horizontal strip `y₀ ≤ im τ ≤ y₁` with `0 < y₀` the norm `e^{-2π y Q(n)}`
of the numerator is at most `e^{-2π y₀ Q(n)} + e^{-2π y₁ Q(n)}`, whatever the sign of `Q(n)`, and
the denominators are bounded below by `(1 - ρ) ^ (∑ i, n i)` with `ρ = e^{-2π y₀} < 1`. Positive
definiteness of `A` makes `Q(n)` grow quadratically in `n`, so `e^{-c Q(n)}` beats every such
geometric factor (`TauCeti.summable_exp_neg_quadraticExponent`).

The constant `C` only contributes the factor `e(C τ)`, so `f_{A,B,C}(τ) = e(Cτ) f_{A,B,0}(τ)`. In
rank zero the sum is `e(C τ)`. Simultaneous permutation of the coordinates of `D` does not change
the sum, and the sum of a block diagonal datum is the product of the sums of the blocks.

## Main definitions

* `TauCeti.nahmSummand D n τ`: the term `e(Q(n) τ) / ∏ i, (q; q)_{n i}` of the Nahm sum.
* `TauCeti.analyticNahmSum D τ`: the Nahm sum `f_{A,B,C}(τ)`.

## Main results

* `TauCeti.summable_exp_neg_quadraticExponent`: for positive definite `A`, the Gaussian series
  `∑_{n ∈ ℕ^ι} e^{-Q(n)}` converges, whatever `B` and `C`.
* `TauCeti.tendsto_quadraticExponent_cofinite_atTop`: `Q(n)` tends to infinity on `ℕ^ι`.
* `TauCeti.periodic_nahmSummand` and `TauCeti.periodic_analyticNahmSum` show that for rational
  data any denominator of the quadratic exponent is a period of each summand and of the sum
  on `ℂ`. `TauCeti.periodic_analyticNahmSum_comp_ofComplex` gives the corresponding periodicity
  for the restriction to the upper half-plane.
* `TauCeti.summable_norm_nahmSummand`, `TauCeti.summable_nahmSummand`,
  `TauCeti.hasSum_nahmSummand`: the Nahm sum converges absolutely on the upper half-plane.
* `TauCeti.exists_summable_forall_norm_nahmSummand_le_of_isCompact`: it converges normally on
  every compact subset of the upper half-plane.
* `TauCeti.hasSumLocallyUniformlyOn_nahmSummand`, `TauCeti.differentiableOn_analyticNahmSum`,
  `TauCeti.mdifferentiable_analyticNahmSum`: it converges locally uniformly, and its sum is
  holomorphic on the upper half-plane.
* `TauCeti.analyticNahmSum_mk_eq_cexp_mul`: `f_{A,B,C}(τ) = e(Cτ) f_{A,B,0}(τ)`.
* `TauCeti.analyticNahmSum_reindex`, `TauCeti.analyticNahmSum_blockSum`: invariance under
  permutations, and multiplicativity for block diagonal data.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), equations (1) and (11).
* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and
  Nahm's conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.1, equation (42).
-/

public section

open Complex Filter Matrix
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet ofComplex_apply_of_im_pos)
open scoped Real Topology Manifold UpperHalfPlane

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Gaussian sums of a positive definite quadratic exponent -/

/-- **Gaussian sums of a positive definite quadratic exponent converge.** If `A` is a positive
definite real matrix, then `∑_{n ∈ ℕ^ι} exp (-Q(n))` converges for the quadratic exponent
`Q(n) = ½ nᵀ A n + B ⬝ᵥ n + C`, whatever `B` and `C`. -/
theorem summable_exp_neg_quadraticExponent {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : ι → ℝ)
    (C : ℝ) :
    Summable fun n : ι → ℕ ↦ Real.exp (-quadraticExponent A B C fun i ↦ (n i : ℝ)) := by
  classical
  -- `λ (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x` with `λ = (1 + trace A⁻¹)⁻¹`, so `exp (-Q)` is dominated by a
  -- product of one-dimensional Gaussians.
  set T := A⁻¹.trace
  have hT : 0 ≤ T := hA.posSemidef.inv.trace_nonneg
  set l := (1 + T)⁻¹
  have hl : 0 < l := by positivity
  -- The one-dimensional Gaussians `m ↦ exp (-a m ^ 2 + b m)` are summable over `ℕ`.
  have hgauss {a : ℝ} (ha : 0 < a) (b : ℝ) :
      Summable fun m : ℕ ↦ Real.exp (-a * (m : ℝ) ^ 2 + b * m) := by
    refine ((summable_pow_mul_jacobiTheta₂_term_bound (b / (2 * π)) (div_pos ha Real.pi_pos)
      0).comp_injective Nat.cast_injective).congr fun m ↦ ?_
    simp only [Function.comp_apply, pow_zero, one_mul, Int.cast_natCast, Nat.abs_cast]
    congr 1
    field_simp
    ring
  have hprod := summable_norm_prod_of_summable_norm (β := ℕ) (R := ℝ)
    (f := fun i m ↦ Real.exp (-(l / 2) * (m : ℝ) ^ 2 + -B i * m)) fun i ↦ by
      simpa using hgauss (half_pos hl) (-B i)
  refine ((hprod.of_norm).mul_left (Real.exp (-C))).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    fun n ↦ ?_
  set x : ι → ℝ := fun i ↦ (n i : ℝ)
  have hx' : l * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
    have h := hA.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv x
    have hnn : 0 ≤ x ⬝ᵥ A *ᵥ x := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg x
    rw [inv_mul_le_iff₀ (by positivity), mul_comm, mul_add, mul_one]
    linarith
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, quadraticExponent_def]
  simp only [dotProduct, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum,
    sq] at hx' ⊢
  simp only [x] at hx' ⊢
  nlinarith

/-- For a positive definite matrix `A`, the quadratic exponent `Q(n)` tends to infinity as `n`
leaves the finite subsets of `ℕ^ι`. -/
theorem tendsto_quadraticExponent_cofinite_atTop {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : ι → ℝ)
    (C : ℝ) :
    Tendsto (fun n : ι → ℕ ↦ quadraticExponent A B C fun i ↦ (n i : ℝ)) cofinite atTop := by
  have h := (summable_exp_neg_quadraticExponent hA B C).tendsto_cofinite_zero
  rw [← tendsto_neg_atBot_iff]
  exact Real.tendsto_exp_comp_nhds_zero.mp h

/-! ### The Nahm summand -/

/-- The term of index `n` of the analytic Nahm sum of `D`: `e(Q(n) τ) / ∏ i, (q; q)_{n i}` with
`q = e(τ)`, where `e(s) = exp (2πis)` and `Q` is the quadratic exponent of `D`. -/
noncomputable def nahmSummand (D : NahmDatum ℝ ι) (n : ι → ℕ) (τ : ℂ) : ℂ :=
  cexp (2 * π * I * ((quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) : ℝ) : ℂ) * τ) /
    ∏ i, qPochhammer (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) (n i)

theorem nahmSummand_def (D : NahmDatum ℝ ι) (n : ι → ℕ) (τ : ℂ) :
    nahmSummand D n τ =
      cexp (2 * π * I * ((quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) : ℝ) : ℂ) * τ) /
        ∏ i, qPochhammer (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) (n i) :=
  (rfl)

/-- Any denominator of the full quadratic exponent is a period of each summand.
The translation acts on the constant term as well as on the other terms of the exponent. -/
theorem periodic_nahmSummand (R : NahmDatum ℚ ι) {d : ℕ}
    (hd : IsQuadraticDenominator R.A R.B R.C d) (n : ι → ℕ) :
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

/-- The analytic Nahm sum `f_{A,B,C}(τ) = ∑_{n ∈ ℕ^ι} e(Q(n) τ) / ∏ i, (q; q)_{n i}` of a real
analytic Nahm datum, with `q = e(τ)`. It converges for `0 < im τ`
(`TauCeti.hasSum_nahmSummand`), and is holomorphic there
(`TauCeti.differentiableOn_analyticNahmSum`). -/
noncomputable def analyticNahmSum (D : NahmDatum ℝ ι) (τ : ℂ) : ℂ :=
  ∑' n : ι → ℕ, nahmSummand D n τ

theorem analyticNahmSum_def (D : NahmDatum ℝ ι) (τ : ℂ) :
    analyticNahmSum D τ = ∑' n : ι → ℕ, nahmSummand D n τ :=
  (rfl)

/-- For a rational Nahm datum, every denominator of its quadratic exponent is a period
of the analytic Nahm sum on `ℂ`. -/
theorem periodic_analyticNahmSum (R : NahmDatum ℚ ι) {d : ℕ}
    (hd : IsQuadraticDenominator R.A R.B R.C d) :
    Function.Periodic (analyticNahmSum R.toReal) d := by
  intro τ
  rw [analyticNahmSum_def, analyticNahmSum_def]
  exact tsum_congr fun n ↦ periodic_nahmSummand R hd n τ

/-- On the upper half-plane, the Nahm sum of a rational datum has period `d` for every
denominator `d` of its quadratic exponent. This gives the periodicity required for its
expansion in `exp(2πiτ/d)`. -/
theorem periodic_analyticNahmSum_comp_ofComplex (R : NahmDatum ℚ ι) {d : ℕ}
    (hd : IsQuadraticDenominator R.A R.B R.C d) :
    Function.Periodic ((fun τ : ℍ ↦ analyticNahmSum R.toReal τ) ∘ UpperHalfPlane.ofComplex) d := by
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  rw [UpperHalfPlane.coe_vadd, add_comm, ofReal_natCast]
  exact periodic_analyticNahmSum R hd τ

/-- The norm of the Nahm summand is `exp (-2π (im τ) Q(n)) / ∏ i, ‖(q; q)_{n i}‖`. -/
theorem norm_nahmSummand (D : NahmDatum ℝ ι) (n : ι → ℕ) (τ : ℂ) :
    ‖nahmSummand D n τ‖ =
      Real.exp (-(2 * π * τ.im) * quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ))) /
        ∏ i, ‖qPochhammer (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) (n i)‖ := by
  rw [nahmSummand_def, norm_div, Complex.norm_exp, norm_prod]
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]
  congr 2
  ring

/-- **A summable majorant on horizontal strips.** For `0 < y₀`, the Nahm summands are dominated,
uniformly for `y₀ ≤ im τ ≤ y₁`, by a summable family. -/
theorem exists_summable_forall_norm_nahmSummand_le (D : NahmDatum ℝ ι) {y₀ : ℝ} (hy₀ : 0 < y₀)
    (y₁ : ℝ) :
    ∃ u : (ι → ℕ) → ℝ, Summable u ∧
      ∀ n τ, y₀ ≤ τ.im → τ.im ≤ y₁ → ‖nahmSummand D n τ‖ ≤ u n := by
  set ρ := Real.exp (-(2 * π * y₀))
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hρ : 0 < 1 - ρ := sub_pos.2 hρ₁
  set Q : (ι → ℕ) → ℝ := fun n ↦ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)
  -- Dividing by `∏ i, (1 - ρ) ^ n i = exp (-b ∑ i, n i)` only changes the linear part of `c Q`.
  have hsum {c : ℝ} (hc : 0 < c) :
      Summable fun n ↦ Real.exp (-c * Q n) / ∏ i, (1 - ρ) ^ n i := by
    set b := -Real.log (1 - ρ)
    refine (summable_exp_neg_quadraticExponent (D.posDef.smul hc) (c • D.B - fun _ ↦ b)
      (c * D.C)).congr fun n ↦ ?_
    have hden : ∏ i, (1 - ρ) ^ n i = Real.exp (-(b * ∑ i, (n i : ℝ))) := by
      rw [show -(b * ∑ i, (n i : ℝ)) = ∑ i, (n i : ℝ) * Real.log (1 - ρ) by
        simp only [b, Finset.mul_sum, mul_comm, mul_neg, Finset.sum_neg_distrib, neg_neg],
        Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.exp_natCast_mul, Real.exp_log hρ]
    rw [hden, ← Real.exp_sub, ← mul_quadraticExponent_sub_mul_sum]
    simp only [Q]
    congr 1
    ring
  set y₂ := max y₀ y₁
  refine ⟨fun n ↦ (Real.exp (-(2 * π * y₀) * Q n) + Real.exp (-(2 * π * y₂) * Q n)) /
    ∏ i, (1 - ρ) ^ n i, ?_, fun n τ h₀ h₁ ↦ ?_⟩
  · simp only [add_div]
    exact (hsum (by positivity)).add (hsum (by positivity))
  rw [norm_nahmSummand]
  -- The numerator: `exp (-2π t Q)` is monotone in `t` for either sign of `Q`.
  have hnum : Real.exp (-(2 * π * τ.im) * Q n) ≤
      Real.exp (-(2 * π * y₀) * Q n) + Real.exp (-(2 * π * y₂) * Q n) := by
    have h₂ : τ.im ≤ y₂ := h₁.trans (le_max_right _ _)
    rcases le_total 0 (Q n) with hQ | hQ
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 h₀)) hQ]
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 h₂)) (neg_nonneg.2 hQ)]
  -- The denominators: `(1 - ρ) ^ m ≤ (ρ; ρ)_m ≤ ‖(q; q)_m‖`, as `‖q‖ ≤ ρ ≤ 1`.
  have hq : ‖cexp (2 * π * I * τ)‖ ≤ ρ := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]
    nlinarith [Real.pi_pos]
  refine div_le_div₀ (by positivity) hnum (Finset.prod_pos fun i _ ↦ pow_pos hρ _)
    (Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg hρ.le _) fun i _ ↦ ?_)
  exact (one_sub_pow_le_qPochhammer (Real.exp_pos _).le hρ₁.le (Real.exp_pos _).le hρ₁.le
    (n i)).trans (qPochhammer_le_norm_of_norm_le hq hρ₁.le hq hρ₁.le (n i))

/-- **Normal convergence on compact sets.** On every compact subset of the upper half-plane, the
Nahm summands are dominated by a summable family. -/
theorem exists_summable_forall_norm_nahmSummand_le_of_isCompact (D : NahmDatum ℝ ι) {K : Set ℂ}
    (hK : IsCompact K) (hKH : K ⊆ upperHalfPlaneSet) :
    ∃ u : (ι → ℕ) → ℝ, Summable u ∧ ∀ n, ∀ τ ∈ K, ‖nahmSummand D n τ‖ ≤ u n := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, summable_zero, by simp⟩
  obtain ⟨τ₀, h₀, hmin⟩ := hK.exists_isMinOn hne continuous_im.continuousOn
  obtain ⟨τ₁, -, hmax⟩ := hK.exists_isMaxOn hne continuous_im.continuousOn
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_nahmSummand_le D (hKH h₀) τ₁.im
  exact ⟨u, hu, fun n τ hτ ↦ hle n τ (isMinOn_iff.1 hmin τ hτ) (isMaxOn_iff.1 hmax τ hτ)⟩

/-- **The Nahm sum converges absolutely** on the upper half-plane. -/
theorem summable_norm_nahmSummand (D : NahmDatum ℝ ι) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖nahmSummand D n τ‖ := by
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_nahmSummand_le D hτ τ.im
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hle n τ le_rfl le_rfl

/-- On the upper half-plane the Nahm summands are summable. -/
theorem summable_nahmSummand (D : NahmDatum ℝ ι) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n ↦ nahmSummand D n τ :=
  (summable_norm_nahmSummand D hτ).of_norm

/-- On the upper half-plane the Nahm summands sum to the Nahm sum. -/
theorem hasSum_nahmSummand (D : NahmDatum ℝ ι) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n ↦ nahmSummand D n τ) (analyticNahmSum D τ) :=
  (summable_nahmSummand D hτ).hasSum

/-- **The Nahm sum converges locally uniformly** on the upper half-plane. -/
theorem hasSumLocallyUniformlyOn_nahmSummand (D : NahmDatum ℝ ι) :
    HasSumLocallyUniformlyOn (nahmSummand D) (analyticNahmSum D) upperHalfPlaneSet := by
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn,
    tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet]
  intro K hKH hK
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_nahmSummand_le_of_isCompact D hK hKH
  rw [funext (analyticNahmSum_def D)]
  exact tendstoUniformlyOn_tsum hu fun n τ hτ ↦ hle n τ hτ

/-- Each Nahm summand is holomorphic on the upper half-plane, where `‖q‖ < 1`. -/
theorem differentiableOn_nahmSummand (D : NahmDatum ℝ ι) (n : ι → ℕ) :
    DifferentiableOn ℂ (nahmSummand D n) upperHalfPlaneSet := by
  rw [funext (nahmSummand_def D n)]
  refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun τ hτ ↦ ?_
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ qPochhammer_ne_zero_of_norm_lt_one hq hq.le (n i)

/-- **The Nahm sum is holomorphic** on the upper half-plane. -/
theorem differentiableOn_analyticNahmSum (D : NahmDatum ℝ ι) :
    DifferentiableOn ℂ (analyticNahmSum D) upperHalfPlaneSet :=
  (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    (hasSumLocallyUniformlyOn_nahmSummand D)).differentiableOn
      (.of_forall fun _ ↦ DifferentiableOn.fun_sum fun n _ ↦ differentiableOn_nahmSummand D n)
      isOpen_upperHalfPlaneSet

/-- The Nahm sum is holomorphic as a function on the manifold `ℍ`. -/
theorem mdifferentiable_analyticNahmSum (D : NahmDatum ℝ ι) :
    MDiff fun τ : ℍ ↦ analyticNahmSum D τ :=
  UpperHalfPlane.mdifferentiable_iff.mpr <|
    (differentiableOn_analyticNahmSum D).congr fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]

/-! ### The constant term, rank zero, permutations and block sums -/

/-- The constant `C` of the quadratic exponent contributes the factor `e(C τ)` to each summand. -/
theorem nahmSummand_mk_eq_cexp_mul (A : Matrix ι ι ℝ) (B : ι → ℝ) (C : ℝ) (hA : A.PosDef)
    (n : ι → ℕ) (τ : ℂ) :
    nahmSummand ⟨A, B, C, hA⟩ n τ = cexp (2 * π * I * C * τ) * nahmSummand ⟨A, B, 0, hA⟩ n τ := by
  rw [nahmSummand_def, nahmSummand_def, mul_div_assoc', ← Complex.exp_add,
    quadraticExponent_def, quadraticExponent_def]
  push_cast
  congr 2
  ring

/-- **The constant-shift formula** `f_{A,B,C}(τ) = e(C τ) f_{A,B,0}(τ)`. -/
theorem analyticNahmSum_mk_eq_cexp_mul (A : Matrix ι ι ℝ) (B : ι → ℝ) (C : ℝ) (hA : A.PosDef)
    (τ : ℂ) :
    analyticNahmSum ⟨A, B, C, hA⟩ τ =
      cexp (2 * π * I * C * τ) * analyticNahmSum ⟨A, B, 0, hA⟩ τ := by
  simp only [analyticNahmSum_def, nahmSummand_mk_eq_cexp_mul A B C, tsum_mul_left]

/-- In rank zero the Nahm sum is `e(C τ)`. -/
@[simp]
theorem analyticNahmSum_of_isEmpty [IsEmpty ι] (D : NahmDatum ℝ ι) (τ : ℂ) :
    analyticNahmSum D τ = cexp (2 * π * I * D.C * τ) := by
  rw [analyticNahmSum_def, tsum_eq_single default fun n hn ↦ (hn (Subsingleton.elim _ _)).elim]
  simp [nahmSummand_def]

/-- Permuting the coordinates of `D` amounts to permuting the coordinates of the index `n`. -/
@[simp]
theorem nahmSummand_reindex (e : ι ≃ κ) (D : NahmDatum ℝ ι) (n : κ → ℕ) (τ : ℂ) :
    nahmSummand (D.reindex e) n τ = nahmSummand D (n ∘ e) τ := by
  have hQ := D.quadraticExponent_reindex e fun i ↦ (n (e i) : ℝ)
  simp only [Function.comp_def, Equiv.apply_symm_apply] at hQ
  simp only [nahmSummand_def, Function.comp_apply, hQ,
    e.prod_comp fun k ↦ qPochhammer (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) (n k)]

/-- Simultaneous permutation of the coordinates does not change the Nahm sum. -/
@[simp]
theorem analyticNahmSum_reindex (e : ι ≃ κ) (D : NahmDatum ℝ ι) (τ : ℂ) :
    analyticNahmSum (D.reindex e) τ = analyticNahmSum D τ := by
  simp only [analyticNahmSum_def, nahmSummand_reindex]
  exact (e.symm.arrowCongr (.refl ℕ)).tsum_eq (nahmSummand D · τ)

/-- The summand of a block diagonal datum is the product of the summands of the blocks. -/
theorem nahmSummand_blockSum (D : NahmDatum ℝ ι) (D' : NahmDatum ℝ κ) (n : ι → ℕ) (n' : κ → ℕ)
    (τ : ℂ) :
    nahmSummand (D.blockSum D') (Sum.elim n n') τ = nahmSummand D n τ * nahmSummand D' n' τ := by
  have hx : (fun i ↦ ((Sum.elim n n' i : ℕ) : ℝ)) =
      Sum.elim (fun i ↦ (n i : ℝ)) fun i ↦ (n' i : ℝ) := by
    funext i
    cases i <;> simp
  rw [nahmSummand_def, nahmSummand_def, nahmSummand_def, hx, D.quadraticExponent_blockSum,
    Fintype.prod_sum_type, div_mul_div_comm, ← Complex.exp_add]
  simp only [Sum.elim_inl, Sum.elim_inr]
  push_cast
  congr 2
  ring

/-- **The Nahm sum of a block diagonal datum** is the product of the Nahm sums of the blocks. -/
theorem analyticNahmSum_blockSum (D : NahmDatum ℝ ι) (D' : NahmDatum ℝ κ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    analyticNahmSum (D.blockSum D') τ = analyticNahmSum D τ * analyticNahmSum D' τ := by
  rw [analyticNahmSum_def, analyticNahmSum_def, analyticNahmSum_def,
    tsum_mul_tsum_of_summable_norm (summable_norm_nahmSummand D hτ)
      (summable_norm_nahmSummand D' hτ),
    ← (Equiv.sumArrowEquivProdArrow ι κ ℕ).symm.tsum_eq]
  refine tsum_congr fun ⟨n, n'⟩ ↦ ?_
  have h : (Equiv.sumArrowEquivProdArrow ι κ ℕ).symm (n, n') = Sum.elim n n' := by
    ext (i | i) <;> simp
  rw [h, nahmSummand_blockSum]

end TauCeti
