/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.RootOfUnity
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Saddle.Remainder
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Tail
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.RootsOfUnity.LogOneSub
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Conj
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# The terms of a Nahm sum about the saddle point

Let `D = (A, B, C)` be a real analytic Nahm datum with `N` variables, positive solution `x` of the
Nahm equations of `A` and Rogers value `Λ`. Let `τ = θ + i ε / (2π m)` with `ε > 0`, where
`ζ = e(θ)` satisfies `ζ ^ m = 1`, so that `q = e(τ) = ζ exp (-ε / m)`. This file proves an exact
formula for the terms of the Nahm sum of `D` at `τ`. In the coordinates
`v i = √ε (n i + log x i / ε)` of the index `n`, the term of index `n` is

`e(Q(n) θ) exp (Λ / (m ε)) (χ √(ε / 2π)) ^ N κ_n exp (-vᵀHv / (2m)) R_n(v, √ε)`

up to the factor `(χ √(ε / 2π) exp (π² / (6 m ε) - ε / (24 m)) (q; q)_∞) ^ N`. Here `Q` is the
quadratic exponent, `H = A + diag (x / (1 - x))`, `χ` is the Dedekind phase of `ζ`, and `R_n` is the
remaining exponential `TauCeti.nahmSaddleRemainder`. The constant `κ_n` and the function `R_n`
depend only on the residue class of `n` modulo `m`.

Every term of the sum is covered, and nothing is neglected. The formula needs only `ζ ^ m = 1`. If
`ζ` is a primitive `m`-th root of unity, then `R_n` has an asymptotic expansion in `√ε`, and the
last factor is `1 + O(ε ^ K)` for every `K`
(`IsPrimitiveRoot.isBigO_dedekindPhase_mul_tprod_sub_one`). In that case the formula reduces the
asymptotics of the Nahm sum at `θ` to sums of polynomial Gaussians over lattice points.

## Main definitions

* `TauCeti.nahmSaddleConstant D m ζ k`: the constant `κ_k`.

## Main results

* `TauCeti.nahmSummand_mul_pow_eq`: the formula for the terms.
* `TauCeti.nahmSaddleConstant_ne_zero`: `κ_k ≠ 0`.
* `TauCeti.nahmSaddleConstant_mod`: `κ_k` depends only on `k` modulo `m`.
* `TauCeti.nahmSaddleConstant_eq_prod_div_qPochhammer`: if `ζ` is a primitive `m`-th root of unity,
  then `κ_k` is a constant times `∏ i, x i ^ ((A k) i / m) / (ζ x i ^ (1 / m); ζ)_{k i}`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, Proposition 2.2 and §4.2.
* M. Vlasenko and S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), 617–642; arXiv:1104.4008, Theorem 2.3.
-/

public section

open Complex Finset Matrix
open scoped Real

namespace TauCeti

open Polylog

variable {ι : Type*} [Fintype ι] {m : ℕ} {ζ : ℂ}

/-- The constant

`κ_k = ∏ i, x i ^ (B i / m) (1 - x i) ^ (1/2) (1 - w i)⁻¹
  exp (-(1/m) ∑_{r < m} r log (1 - ζ ^ r w i))`

in the terms of a Nahm sum about the saddle point, for indices in the residue class of `k` modulo
`m`. Here `x` is the positive solution of the Nahm equations and `w i = ζ ^ k i x i ^ (1 / m)` is
`TauCeti.nahmSaddleRoot`. The logarithms are principal. -/
noncomputable def nahmSaddleConstant (D : NahmDatum ℝ ι) (m : ℕ) (ζ : ℂ) (k : ι → ℕ) : ℂ :=
  ∏ i, ((nahmSolution D.A i ^ (D.B i / m) * √(1 - nahmSolution D.A i) : ℝ) : ℂ) *
    cexp (-(∑ r ∈ range m, r * log (1 - ζ ^ r * nahmSaddleRoot D.A m ζ k i)) / m) /
      (1 - nahmSaddleRoot D.A m ζ k i)

theorem nahmSaddleConstant_def (D : NahmDatum ℝ ι) (m : ℕ) (ζ : ℂ) (k : ι → ℕ) :
    nahmSaddleConstant D m ζ k =
      ∏ i, ((nahmSolution D.A i ^ (D.B i / m) * √(1 - nahmSolution D.A i) : ℝ) : ℂ) *
        cexp (-(∑ r ∈ range m, r * log (1 - ζ ^ r * nahmSaddleRoot D.A m ζ k i)) / m) /
          (1 - nahmSaddleRoot D.A m ζ k i) :=
  (rfl)

/-- The constant `κ_k` depends only on `k` modulo `m`. -/
theorem nahmSaddleConstant_mod (D : NahmDatum ℝ ι) (hζ : ζ ^ m = 1) (k : ι → ℕ) :
    nahmSaddleConstant D m ζ (fun i ↦ k i % m) = nahmSaddleConstant D m ζ k := by
  simp only [nahmSaddleConstant_def, nahmSaddleRoot_mod hζ]

/-- The constant `κ_k` as an exponential. -/
private theorem nahmSaddleConstant_eq_cexp (D : NahmDatum ℝ ι) (hζ : ζ ^ m = 1) (hm : m ≠ 0)
    (k : ι → ℕ) :
    nahmSaddleConstant D m ζ k =
      cexp (∑ i, (((D.B i / m * Real.log (nahmSolution D.A i) +
        Real.log (1 - nahmSolution D.A i) / 2 : ℝ) : ℂ) -
          (∑ r ∈ range m, r * log (1 - ζ ^ r * nahmSaddleRoot D.A m ζ k i)) / m -
            log (1 - nahmSaddleRoot D.A m ζ k i))) := by
  rw [nahmSaddleConstant_def, Complex.exp_sum]
  refine prod_congr rfl fun i _ ↦ ?_
  have hw : 1 - nahmSaddleRoot D.A m ζ k i ≠ 0 := sub_ne_zero.2 fun h ↦ by
    simpa [← h] using norm_nahmSaddleRoot_lt_one (A := D.A) hζ hm k i
  rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log hw, ← Complex.ofReal_exp, Real.exp_add,
    Real.exp_half, Real.exp_log (sub_pos.2 (nahmSolution_lt_one D.A i)),
    Real.rpow_def_of_pos ((nahmEq_nahmSolution D.posDef).pos i), mul_comm (Real.log _), neg_div,
    Complex.exp_neg, div_eq_mul_inv (Complex.ofReal _)]

/-- The constant `κ_k` is not zero. -/
theorem nahmSaddleConstant_ne_zero (D : NahmDatum ℝ ι) (hζ : ζ ^ m = 1) (hm : m ≠ 0)
    (k : ι → ℕ) : nahmSaddleConstant D m ζ k ≠ 0 := by
  rw [nahmSaddleConstant_eq_cexp D hζ hm]
  exact Complex.exp_ne_zero _

omit [Fintype ι] in
/-- One coordinate of the constant `κ_k`, before the Nahm equations are used. -/
private theorem sqrt_mul_cexp_div_eq (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) {x : ℝ} (hx : x < 1)
    (k : ℕ) {θ : ℂ} (hθ : θ ^ m = x) :
    ((√(1 - x) : ℝ) : ℂ) * cexp (-(∑ r ∈ range m, r * log (1 - ζ ^ r * (ζ ^ k * θ))) / m) /
        (1 - ζ ^ k * θ) =
      (((1 - x) ^ (1 / 2 - 1 / m : ℝ) : ℝ) : ℂ) *
        cexp (-(∑ r ∈ range m, r * log (1 - ζ ^ r * (ζ * θ))) / m) *
        (((1 - x) ^ ((k : ℝ) / m) : ℝ) / qPochhammer (ζ * θ) ζ k) := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hlt : 0 < 1 - x := sub_pos.2 hx
  have hθ₁ : θ ^ m ≠ 1 := by
    rw [hθ]
    exact_mod_cast hx.ne
  have hne (j : ℕ) : 1 - ζ ^ j * θ ≠ 0 := sub_ne_zero.2 fun h ↦ hθ₁ <| by
    simpa [mul_pow, pow_right_comm ζ j, hζ.pow_eq_one] using congrArg (· ^ m) h.symm
  have hP : qPochhammer (ζ * θ) ζ k =
      cexp (∑ j ∈ range k, log (1 - ζ ^ j * θ) - log (1 - θ)) * (1 - ζ ^ k * θ) := by
    have h₀ : 1 - θ ≠ 0 := by simpa using hne 0
    have hexp : cexp (∑ j ∈ range k, log (1 - ζ ^ j * θ)) = qPochhammer θ ζ k := by
      simp only [Complex.exp_sum, Complex.exp_log (hne _), qPochhammer_def, mul_comm θ]
    have hshift : (1 - θ) * qPochhammer (ζ * θ) ζ k = qPochhammer θ ζ k * (1 - θ * ζ ^ k) := by
      rw [mul_comm ζ, ← qPochhammer_succ', qPochhammer_succ]
    rw [Complex.exp_sub, Complex.exp_log h₀, hexp]
    field_simp
    linear_combination hshift
  have hL : log (1 - θ ^ m) = (Real.log (1 - x) : ℝ) := by
    rw [hθ, Complex.ofReal_log hlt.le, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hζ.sum_mul_log_one_sub_pow_mul_pow_mul hθ₁, hζ.sum_mul_log_one_sub_pow_mul_mul hθ₁, hL, hP]
  simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlt, Complex.ofReal_exp]
  have hk := hne k
  generalize ∑ r ∈ range m, (r : ℂ) * log (1 - ζ ^ r * θ) = S,
    ∑ j ∈ range k, log (1 - ζ ^ j * θ) = T
  field_simp
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- **The constant `κ_k` in terms of finite products.** Let `ζ` be a primitive `m`-th root of unity,
and put `θ i = x i ^ (1 / m)`. Then

`κ_k = ∏ i, x i ^ (B i / m) (1 - x i) ^ (1/2 - 1/m) D_ζ(ζ θ i) ^ (-1/m)
  θ i ^ (A k) i / (ζ θ i; ζ)_{k i}`,

where the power of the cyclic dilogarithm `D_ζ` is taken with the principal logarithms of its
factors. Only the last quotient depends on `k`. -/
theorem nahmSaddleConstant_eq_prod_div_qPochhammer (D : NahmDatum ℝ ι) (hζ : IsPrimitiveRoot ζ m)
    (hm : m ≠ 0) (k : ι → ℕ) :
    nahmSaddleConstant D m ζ k =
      ∏ i, ((nahmSolution D.A i ^ (D.B i / m) *
          (1 - nahmSolution D.A i) ^ (1 / 2 - 1 / m : ℝ) : ℝ) : ℂ) *
        cexp (-(∑ r ∈ range m,
          r * log (1 - ζ ^ r * (ζ * (nahmSolution D.A i ^ (m : ℝ)⁻¹ : ℝ)))) / m) *
        (((nahmSolution D.A i ^ (m : ℝ)⁻¹) ^ (D.A *ᵥ fun j ↦ (k j : ℝ)) i : ℝ) /
          qPochhammer (ζ * (nahmSolution D.A i ^ (m : ℝ)⁻¹ : ℝ)) ζ (k i)) := by
  have hx := nahmEq_nahmSolution D.posDef
  -- The Nahm equations turn the powers of `1 - x i` into powers of `θ i`.
  have hN : ∏ i, (((1 - nahmSolution D.A i) ^ ((k i : ℝ) / m) : ℝ) : ℂ) =
      ∏ i, (((nahmSolution D.A i ^ (m : ℝ)⁻¹) ^ (D.A *ᵥ fun j ↦ (k j : ℝ)) i : ℝ) : ℂ) := by
    have hs : (fun i ↦ (k i : ℝ) / m) = (m : ℝ)⁻¹ • fun i ↦ (k i : ℝ) := by
      ext i; simp [div_eq_inv_mul]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, hx.prod_one_sub_rpow, hs,
      ← mulVec_transpose, D.isSymm.eq, mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Real.rpow_mul (hx.pos _).le]
  have hterm (i : ι) := sqrt_mul_cexp_div_eq hζ hm (hx.lt_one i) (k i)
    (θ := (nahmSolution D.A i ^ (m : ℝ)⁻¹ : ℝ))
    (by rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (hx.pos i).le hm])
  simp only [nahmSaddleConstant_def, nahmSaddleRoot_def, Complex.ofReal_mul, mul_assoc,
    mul_div_assoc] at hterm ⊢
  simp only [hterm, prod_mul_distrib, prod_div_distrib, hN]

/-- The real terms in the exponent of a term of a Nahm sum: the terms of order `1 / √ε` cancel, by
the Nahm equations, and the quadratic terms combine to the form of `H`. -/
private theorem exponent_eq [DecidableEq ι] (D : NahmDatum ℝ ι) (hm : m ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (n : ι → ℕ) :
    -(ε / m) * quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) +
      ∑ i, (-((polylog 2 (nahmSolution D.A i)).re / (m * ε)) -
        (nahmSaddleVariable D.A ε n i / √ε / m - 1 / 2) * Real.log (1 - nahmSolution D.A i) -
          nahmSaddleVariable D.A ε n i ^ 2 * nahmSolution D.A i /
            (2 * m * (1 - nahmSolution D.A i))) =
      (nahmRogersValue D.A - Fintype.card ι * (π ^ 2 / 6)) / (m * ε) +
        ∑ i, (D.B i / m * Real.log (nahmSolution D.A i) + Real.log (1 - nahmSolution D.A i) / 2) -
          nahmSaddleVariable D.A ε n ⬝ᵥ
            nahmHessian D.A (nahmSolution D.A) *ᵥ nahmSaddleVariable D.A ε n / (2 * m) -
          (D.B ⬝ᵥ nahmSaddleVariable D.A ε n) / m * √ε - D.C / m * ε := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hs : √ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have hss : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  set x := nahmSolution D.A
  set v := nahmSaddleVariable D.A ε n
  set l : ι → ℝ := fun i ↦ Real.log (x i)
  have hAl : D.A *ᵥ l = fun i ↦ Real.log (1 - x i) :=
    funext fun i ↦ ((nahmEq_iff_log_one_sub_eq.1 (nahmEq_nahmSolution D.posDef)).2 i).symm
  have hn : (fun i ↦ (n i : ℝ)) = ε⁻¹ • (√ε • v - l) := by
    rw [sqrt_smul_nahmSaddleVariable D.A hε, add_sub_cancel_right]
    ext i
    simp [hε.ne']
  have hQ : quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) =
      ε⁻¹ ^ 2 * (ε * (v ⬝ᵥ D.A *ᵥ v) + ∑ i, l i * Real.log (1 - x i) -
        2 * (√ε * ∑ i, v i * Real.log (1 - x i))) / 2 + ε⁻¹ * (√ε * D.B ⬝ᵥ v - D.B ⬝ᵥ l) +
          D.C := by
    rw [quadraticExponent_def, hn, mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      dotProduct_sub, dotProduct_smul, D.isSymm.sub_dotProduct_mulVec_sub, mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, hAl]
    simp only [smul_eq_mul, dotProduct]
    linear_combination ε⁻¹ ^ 2 * (∑ i, v i * (D.A *ᵥ v) i) / 2 * hss
  have hH : v ⬝ᵥ nahmHessian D.A x *ᵥ v = v ⬝ᵥ D.A *ᵥ v + ∑ i, v i ^ 2 * x i / (1 - x i) := by
    rw [nahmHessian_def, add_mulVec, dotProduct_add, add_right_inj, dotProduct]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_diagonal]
    ring
  have hR : nahmRogersValue D.A - Fintype.card ι * (π ^ 2 / 6) =
      -∑ i, (polylog 2 (x i)).re - (∑ i, l i * Real.log (1 - x i)) / 2 := by
    rw [← nahmRogersValue_add_sum_rogers D.A]
    simp only [rogers_def, sum_add_distrib, sum_div]
    ring
  have h₁ : ∑ i, (-((polylog 2 (x i)).re / (m * ε)) -
      (v i / √ε / m - 1 / 2) * Real.log (1 - x i) - v i ^ 2 * x i / (2 * m * (1 - x i))) =
        -(∑ i, (polylog 2 (x i)).re) / (m * ε) - (∑ i, v i * Real.log (1 - x i)) / √ε / m +
          ∑ i, Real.log (1 - x i) / 2 - (∑ i, v i ^ 2 * x i / (1 - x i)) / (2 * m) := by
    rw [neg_div, sum_div, sum_div, sum_div, sum_div, ← sum_neg_distrib, ← sum_sub_distrib,
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have hx : 1 - x i ≠ 0 := (sub_pos.2 (nahmSolution_lt_one D.A i)).ne'
    field_simp
    ring
  have h₂ : ∑ i, D.B i / m * Real.log (x i) = (D.B ⬝ᵥ l) / m := by
    rw [dotProduct, sum_div]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hQ, hH, hR, h₁, sum_add_distrib, h₂]
  generalize D.B ⬝ᵥ v = a, D.B ⬝ᵥ l = b, v ⬝ᵥ D.A *ᵥ v = c, ∑ i, v i * Real.log (1 - x i) = d
  obtain ⟨s, hs₀, rfl⟩ : ∃ s : ℝ, s = √ε ∧ ε = s ^ 2 := ⟨_, rfl, hss.symm⟩
  rw [← hs₀] at hs ⊢
  field_simp
  ring

/-- The argument of the logarithm of the infinite product is `q ^ (n i + 1)`. -/
private theorem mul_nahmSaddleRoot_mul_cexp (D : NahmDatum ℝ ι) (hm : m ≠ 0) (ζ : ℂ) {ε : ℝ}
    (hε : 0 < ε) (n : ι → ℕ) (i : ι) :
    ζ * Real.exp (-(ε / m)) * nahmSaddleRoot D.A m ζ n i *
        cexp (-((nahmSaddleVariable D.A ε n i : ℂ) / √ε * ε / m)) =
      (ζ * Real.exp (-(ε / m))) ^ (n i + 1) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hs : √ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have h : (nahmSolution D.A i) ^ (m : ℝ)⁻¹ *
      Real.exp (-(nahmSaddleVariable D.A ε n i / √ε * ε / m)) = Real.exp (-(ε / m)) ^ n i := by
    rw [Real.rpow_def_of_pos ((nahmEq_nahmSolution D.posDef).pos i), ← Real.exp_add,
      ← Real.exp_natCast_mul, nahmSaddleVariable_apply]
    congr 1
    field_simp
    ring
  have h' := congrArg (fun y : ℝ ↦ (y : ℂ)) h
  rw [nahmSaddleRoot_def]
  push_cast at h' ⊢
  linear_combination ζ * cexp (-(ε / m)) * ζ ^ n i * h'

/-- A term of a Nahm sum multiplied by `(q; q)_∞ ^ N`, as the exponential of a sum of logarithms of
infinite products. -/
private theorem nahmSummand_mul_tprod_pow (D : NahmDatum ℝ ι) {τ : ℂ}
    (hq : ‖cexp (2 * π * I * τ)‖ < 1) (n : ι → ℕ) :
    nahmSummand D n τ * (∏' j : ℕ, (1 - cexp (2 * π * I * τ) ^ (j + 1))) ^ Fintype.card ι =
      cexp (2 * π * I * (quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) : ℝ) * τ +
        ∑ i, logQPochhammerInf (cexp (2 * π * I * τ) ^ (n i + 1)) (cexp (2 * π * I * τ))) := by
  set q := cexp (2 * π * I * τ)
  have h (i : ι) : ∏' j : ℕ, (1 - q ^ (j + 1)) =
      qPochhammer q q (n i) * cexp (logQPochhammerInf (q ^ (n i + 1)) q) := by
    rw [exp_logQPochhammerInf hq fun j h ↦ ?_, pow_succ' q (n i),
      ← tprod_one_sub_mul_pow_eq_qPochhammer_mul hq]
    · exact tprod_congr fun j ↦ by rw [pow_succ']
    · have := pow_lt_one₀ (norm_nonneg q) hq (n := n i + 1 + j) (by omega)
      rw [← norm_pow, pow_add, h, norm_one] at this
      exact this.false
  have hP : ∏ i, qPochhammer q q (n i) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ qPochhammer_ne_zero_of_norm_lt_one hq hq.le (n i)
  have hprod : (∏' j : ℕ, (1 - q ^ (j + 1))) ^ Fintype.card ι =
      ∏ i, (qPochhammer q q (n i) * cexp (logQPochhammerInf (q ^ (n i + 1)) q)) := by
    rw [← card_univ, ← prod_const]
    exact prod_congr rfl fun i _ ↦ h i
  rw [hprod, nahmSummand_def, prod_mul_distrib, Complex.exp_add, Complex.exp_sum,
    div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hP]

/-- The logarithm of `(q ^ (n i + 1); q)_∞` about the saddle point. -/
private theorem logQPochhammerInf_nahmSaddleRoot (D : NahmDatum ℝ ι) (hζ : ζ ^ m = 1)
    (hm : m ≠ 0) {ε : ℝ} (hε : 0 < ε) (n : ι → ℕ) (i : ι) :
    logQPochhammerInf ((ζ * Real.exp (-(ε / m))) ^ (n i + 1)) (ζ * Real.exp (-(ε / m))) =
      ((-((polylog 2 (nahmSolution D.A i)).re / (m * ε)) -
        (nahmSaddleVariable D.A ε n i / √ε / m - 1 / 2) * Real.log (1 - nahmSolution D.A i) -
          nahmSaddleVariable D.A ε n i ^ 2 * nahmSolution D.A i /
            (2 * m * (1 - nahmSolution D.A i)) : ℝ) : ℂ) -
        (∑ r ∈ range m, r * log (1 - ζ ^ r * nahmSaddleRoot D.A m ζ n i)) / m -
        log (1 - nahmSaddleRoot D.A m ζ n i) +
        pochhammerRadialPsi m ζ (nahmSaddleRoot D.A m ζ n i)
          (nahmSaddleVariable D.A ε n i / √ε) (√ε ^ 2) := by
  have hx := nahmSolution_lt_one D.A i
  have hss : (√ε : ℂ) ^ 2 = ε := by rw [← Complex.ofReal_pow, Real.sq_sqrt hε.le]
  rw [← mul_nahmSaddleRoot_mul_cexp D hm ζ hε, logQPochhammerInf_eq_add_pochhammerRadialPsi,
    nahmSaddleRoot_pow hζ hm, Real.sq_sqrt hε.le]
  push_cast
  rw [ofReal_polylog_ofReal_re 2 (Or.inr hx.le), Complex.ofReal_log (sub_pos.2 hx).le]
  push_cast
  rw [div_pow, hss, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hε.ne')]

/-- **The terms of a Nahm sum about the saddle point.** Let `ε > 0` and `Im τ = ε / (2π m)`, and
suppose that `ζ = e(Re τ)` satisfies `ζ ^ m = 1`. Put `q = e(τ) = ζ exp (-ε / m)`, and let `v` be
the saddle variable of the index `n`. Then the term of index `n` of the Nahm sum at `τ`, multiplied
by the power `N` of the normalised Euler product

`χ √(ε / 2π) exp (π² / (6 m ε) - ε / (24 m)) (q; q)_∞`,

is equal to `e(Q(n) Re τ) exp (Λ / (m ε)) (χ √(ε / 2π)) ^ N κ_n exp (-vᵀHv / (2m)) R_n(v, √ε)`. -/
theorem nahmSummand_mul_pow_eq [DecidableEq ι] (D : NahmDatum ℝ ι) (hm : m ≠ 0) {ε : ℝ}
    (hε : 0 < ε) {τ : ℂ} (hτ : τ.im = ε / (2 * π * m))
    (hζ : cexp (2 * π * I * τ.re) ^ m = 1) (n : ι → ℕ) :
    nahmSummand D n τ * (dedekindPhase m (cexp (2 * π * I * τ.re)) *
        ((√(ε / (2 * π)) * Real.exp (π ^ 2 / (6 * m * ε) - ε / (24 * m)) : ℝ) : ℂ) *
        ∏' j : ℕ, (1 - (cexp (2 * π * I * τ.re) * (Real.exp (-(ε / m)) : ℂ)) ^ (j + 1))) ^
          Fintype.card ι =
      cexp (2 * π * I * (quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) : ℝ) * τ.re) *
        cexp (nahmRogersValue D.A / (m * ε)) *
        (dedekindPhase m (cexp (2 * π * I * τ.re)) * √(ε / (2 * π))) ^ Fintype.card ι *
        nahmSaddleConstant D m (cexp (2 * π * I * τ.re)) n *
        cexp (-((nahmSaddleVariable D.A ε n ⬝ᵥ nahmHessian D.A (nahmSolution D.A) *ᵥ
          nahmSaddleVariable D.A ε n : ℝ) : ℂ) / (2 * m)) *
        nahmSaddleRemainder D m (cexp (2 * π * I * τ.re)) n
          (fun i ↦ (nahmSaddleVariable D.A ε n i : ℂ)) √ε := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have him : 2 * π * τ.im = ε / m := by
    rw [hτ]
    field_simp
  have hq := Complex.exp_two_pi_mul_I_mul_eq_exp_re_mul_exp_im τ
  rw [him] at hq
  have hq₁ : ‖cexp (2 * π * I * τ)‖ < 1 :=
    Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 (by rw [hτ]; positivity)
  have hterm := nahmSummand_mul_tprod_pow D hq₁ n
  rw [hq] at hterm
  set Q := quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ))
  have hQ : 2 * π * I * (Q : ℂ) * τ = 2 * π * I * Q * τ.re + ((-(ε / m) * Q : ℝ) : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im τ, hτ]
    push_cast
    field_simp
    linear_combination (Q : ℂ) * ε * I_sq
  have hss : (√ε : ℂ) ^ 2 = ε := by rw [← Complex.ofReal_pow, Real.sq_sqrt hε.le]
  have hexp := congrArg (fun y : ℝ ↦ (y : ℂ)) (exponent_eq D hm hε n)
  simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sub _ (D.C / m * ε),
    Complex.ofReal_sub _ (_ / m * √ε), Complex.ofReal_sub _ (_ / (2 * m))] at hexp
  have key : cexp (2 * π * I * (Q : ℂ) * τ + ∑ i, logQPochhammerInf
        ((cexp (2 * π * I * τ.re) * Real.exp (-(ε / m))) ^ (n i + 1))
          (cexp (2 * π * I * τ.re) * Real.exp (-(ε / m)))) *
        cexp (Fintype.card ι * ((π ^ 2 / (6 * m * ε) - ε / (24 * m) : ℝ) : ℂ)) =
      cexp (2 * π * I * Q * τ.re) * cexp (nahmRogersValue D.A / (m * ε)) *
        nahmSaddleConstant D m (cexp (2 * π * I * τ.re)) n *
        cexp (-((nahmSaddleVariable D.A ε n ⬝ᵥ nahmHessian D.A (nahmSolution D.A) *ᵥ
          nahmSaddleVariable D.A ε n : ℝ) : ℂ) / (2 * m)) *
        nahmSaddleRemainder D m (cexp (2 * π * I * τ.re)) n
          (fun i ↦ (nahmSaddleVariable D.A ε n i : ℂ)) √ε := by
    rw [nahmSaddleConstant_eq_cexp D hζ hm, nahmSaddleRemainder_def]
    simp only [logQPochhammerInf_nahmSaddleRoot D hζ hm hε n, ← Complex.exp_add]
    congr 1
    rw [hQ, hss]
    push_cast [dotProduct] at hexp ⊢
    simp only [sum_add_distrib, sum_sub_distrib] at hexp ⊢
    linear_combination hexp
  rw [mul_pow, mul_pow, mul_left_comm, hterm, Complex.ofReal_mul, mul_pow, mul_pow,
    Complex.ofReal_exp, ← Complex.exp_natCast_mul]
  linear_combination dedekindPhase m (cexp (2 * π * I * τ.re)) ^ Fintype.card ι *
    (√(ε / (2 * π)) : ℂ) ^ Fintype.card ι * key

end TauCeti
