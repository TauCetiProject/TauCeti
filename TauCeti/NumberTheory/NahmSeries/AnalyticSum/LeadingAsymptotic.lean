/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.ResidueMajorant
public import TauCeti.NumberTheory.NahmSeries.RogersValue
import TauCeti.Analysis.SpecialFunctions.Gaussian.PolynomialLatticeSum
import TauCeti.Analysis.SpecialFunctions.Gaussian.QuadraticForm
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Bounds
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Modulus
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Tail
import TauCeti.Topology.Algebra.Order.Field

/-!
# The leading asymptotics of a Nahm sum on the imaginary axis

Let `D = (A, B, C)` be a real analytic Nahm datum in `N` variables, let `x` be the positive solution
of the Nahm equations of `A`, and let `Λ` be its Rogers value. This file proves

`f_{A,B,C}(i t / (2π)) = exp (Λ / t) (K_{A,B} + O(t))` as `t → 0⁺`,

with the positive constant `K_{A,B} = (det H) ^ (-1/2) ∏ i, x i ^ B i (1 - x i) ^ (-1/2)`, where
`H = A + diag (x / (1 - x))`. By the split along residue classes modulo `m`, the residue majorant
satisfies

`M_{A,B,C;m}(t) = exp (Λ / (m² t)) (∑_s K_{A,(As+B)/m} + O(t))`,

where `s` runs over the residues modulo `m`. As the residue majorant bounds the Nahm sum near every
primitive `m`-th root of unity, this gives the growth bound
`f_{A,B,C}(a / m + i t / (2π)) = O(exp (Λ / (m² t)))` for every fraction `a / m` in lowest terms.
No condition relates `m` to the denominators of `A` and `B`, which may be irrational.

The proof is Laplace's method for the sum over `n ∈ ℕ^ι`. In the coordinates
`v = √ε (n + log x / ε)` about the largest term, the term of index `n` is

`exp (Λ / ε) (ε / 2π) ^ (N/2) c exp (-vᵀHv / 2) (1 + √ε p(v) + O(ε (1 + |v|²)⁴))`

in a window `|v i| ≤ ε ^ (-1/16)`, with an odd cubic polynomial `p` and
`c = ∏ i, x i ^ B i (1 - x i) ^ (-1/2)`. The terms outside of the window are negligible, the sum of
a polynomial Gaussian over the window is an integral up to `O(ε)`, and the integral of
`p(v) exp (-vᵀHv / 2)` is zero.

## Main definitions

* `TauCeti.nahmLeadingConstant A B`: the constant `K_{A,B}`.

## Main results

* `TauCeti.isBigO_exp_neg_mul_residueMajorant_sub`: the asymptotics of the residue majorant.
* `TauCeti.isBigO_exp_neg_mul_analyticNahmSum_sub`, `TauCeti.tendsto_exp_neg_mul_analyticNahmSum`:
  the asymptotics of the Nahm sum on the imaginary axis.
* `TauCeti.isBigO_residueMajorant`: the residue majorant is `O(exp (Λ / (m² t)))`.
* `TauCeti.exists_eventually_forall_norm_analyticNahmSum_le`: the bound
  `‖f(τ)‖ ≤ C exp (Λ / (2π Im τ))` for small `Im τ`, uniformly in `Re τ`.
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

open Asymptotics Filter Matrix MeasureTheory Metric Set
open scoped Real Topology

namespace TauCeti

open Polylog

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The leading constant -/

section LeadingConstant

variable [DecidableEq ι] [DecidableEq κ]

/-- The constant `K_{A,B} = (det H) ^ (-1/2) ∏ i, x i ^ B i (1 - x i) ^ (-1/2)`, where `x` is the
positive solution of the Nahm equations of `A` and `H = A + diag (x / (1 - x))`. For positive
definite `A` it is the limit of `exp (-Λ / t) f_{A,B,C}(i t / (2π))` as `t → 0⁺`
(`TauCeti.tendsto_exp_neg_mul_analyticNahmSum`). -/
noncomputable def nahmLeadingConstant (A : Matrix ι ι ℝ) (B : ι → ℝ) : ℝ :=
  (nahmHessian A (nahmSolution A)).det ^ (-(1 / 2) : ℝ) *
    ∏ i, nahmSolution A i ^ B i * (1 - nahmSolution A i) ^ (-(1 / 2) : ℝ)

theorem nahmLeadingConstant_def (A : Matrix ι ι ℝ) (B : ι → ℝ) :
    nahmLeadingConstant A B = (nahmHessian A (nahmSolution A)).det ^ (-(1 / 2) : ℝ) *
      ∏ i, nahmSolution A i ^ B i * (1 - nahmSolution A i) ^ (-(1 / 2) : ℝ) :=
  (rfl)

/-- The leading constant of a positive definite matrix is positive. -/
theorem nahmLeadingConstant_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : ι → ℝ) :
    0 < nahmLeadingConstant A B := by
  have hx := nahmEq_nahmSolution hA
  rw [nahmLeadingConstant_def]
  exact mul_pos (Real.rpow_pos_of_pos (det_nahmHessian_pos hA fun i ↦
    ⟨(hx.pos i).le, (hx.lt_one i).le⟩) _) <| Finset.prod_pos fun i _ ↦
      mul_pos (Real.rpow_pos_of_pos (hx.pos i) _)
        (Real.rpow_pos_of_pos (sub_pos.2 (hx.lt_one i)) _)

/-- The leading constant is invariant under a simultaneous permutation of the coordinates. -/
@[simp]
theorem nahmLeadingConstant_reindex (e : ι ≃ κ) (A : Matrix ι ι ℝ) (B : ι → ℝ) :
    nahmLeadingConstant (A.submatrix e.symm e.symm) (B ∘ e.symm) = nahmLeadingConstant A B := by
  have hH : nahmHessian (A.submatrix e.symm e.symm) (nahmSolution A ∘ e.symm) =
      (nahmHessian A (nahmSolution A)).submatrix e.symm e.symm := by
    rw [nahmHessian_def, nahmHessian_def, submatrix_add, Pi.add_apply, Pi.add_apply,
      submatrix_diagonal_equiv]
    rfl
  rw [nahmLeadingConstant_def, nahmLeadingConstant_def, nahmSolution_reindex, hH,
    det_submatrix_equiv_self]
  exact congrArg _ (e.symm.prod_comp fun i ↦
    nahmSolution A i ^ B i * (1 - nahmSolution A i) ^ (-(1 / 2) : ℝ))

/-- In rank zero the leading constant is `1`. -/
@[simp]
theorem nahmLeadingConstant_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) (B : ι → ℝ) :
    nahmLeadingConstant A B = 1 := by
  simp [nahmLeadingConstant_def]

end LeadingConstant

/-! ### The terms near the saddle point -/

omit [Fintype ι] in
/-- The expansions of `F(t) = Li₂(exp (-t))` and of `F'` at finitely many points `s i > 0`, with
common constants. -/
private theorem exists_abs_dilogExpNeg_add_sub_le [Finite ι] {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ i, ρ < s i ∧ ∀ y, |y| ≤ ρ →
      |Real.log (1 - Real.exp (-(s i + y))) - Real.log (1 - Real.exp (-s i)) -
          Real.exp (-s i) / (1 - Real.exp (-s i)) * y| ≤ C * y ^ 2 ∧
        |dilogExpNeg (s i + y) - dilogExpNeg (s i) - (Real.log (1 - Real.exp (-s i)) * y +
          Real.exp (-s i) / (1 - Real.exp (-s i)) * y ^ 2 / 2 +
            -Real.exp (-s i) / (1 - Real.exp (-s i)) ^ 2 * y ^ 3 / 6)| ≤ C * y ^ 4 := by
  have := Fintype.ofFinite ι
  choose C₁ hC₁ using fun i ↦ (isBigO_log_one_sub_exp_neg_add_sub (hs i).ne').bound
  choose C₂ hC₂ using fun i ↦ (isBigO_dilogExpNeg_add_sub (hs i).ne').bound
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i ↦
    ((continuous_abs.tendsto' 0 0 abs_zero).eventually_lt_const (hs i)).and ((hC₁ i).and (hC₂ i)))
  have hle (i : ι) : |C₁ i| + |C₂ i| ≤ ∑ i, (|C₁ i| + |C₂ i|) :=
    Finset.single_le_sum (f := fun i ↦ |C₁ i| + |C₂ i|) (fun _ _ ↦ by positivity)
      (Finset.mem_univ i)
  have hmem {y : ℝ} (hy : |y| ≤ r / 2) : dist y 0 < r := by
    rw [Real.dist_0_eq_abs]
    linarith
  refine ⟨∑ i, (|C₁ i| + |C₂ i|), r / 2, by positivity, half_pos hr, fun i ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · have h : |r / 2| = r / 2 := abs_of_pos (half_pos hr)
    simpa only [h] using (hball (hmem h.le) i).1
  · obtain ⟨-, h₁, h₂⟩ := hball (hmem hy) i
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h₁ h₂
    exact ⟨h₁.trans (by gcongr; linarith [le_abs_self (C₁ i), abs_nonneg (C₂ i), hle i]),
      h₂.trans (by gcongr; linarith [le_abs_self (C₂ i), abs_nonneg (C₁ i), hle i])⟩

/-- The Rogers value as a sum over the coordinates of the terms of the Nahm potential at its
critical point `s = -log x`. -/
private theorem nahmRogersValue_eq_sum {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    nahmRogersValue A = ∑ i, (π ^ 2 / 6 - dilogExpNeg (-Real.log (nahmSolution A i)) -
      Real.log (nahmSolution A i) * Real.log (1 - nahmSolution A i) / 2) := by
  have hx := nahmEq_nahmSolution hA
  have h₁ := hx.nahmPotential_neg_log
  have h₂ := nahmRogersValue_add_sum_rogers A
  have h₃ : (fun i ↦ Real.log (nahmSolution A i)) ⬝ᵥ A *ᵥ
      (fun i ↦ Real.log (nahmSolution A i)) =
        ∑ i, Real.log (nahmSolution A i) * Real.log (1 - nahmSolution A i) := by
    simp only [dotProduct, (nahmEq_iff_log_one_sub_eq.1 hx).2]
  rw [nahmPotential_def, mulVec_neg, neg_dotProduct_neg, h₃] at h₁
  simp only [Pi.neg_apply] at h₁
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.sum_div]
  linarith

/-- The quadratic exponent of a Nahm datum in the coordinates `v` with
`ε n = √ε v - log x`. -/
private theorem mul_quadraticExponent_eq (D : NahmDatum ℝ ι) {ε : ℝ} (hε : 0 < ε) {n : ι → ℕ}
    {v : ι → ℝ} (hv : ∀ i, ε * n i = √ε * v i - Real.log (nahmSolution D.A i)) :
    ε * quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) =
      v ⬝ᵥ D.A *ᵥ v / 2 + ε * D.C +
        ∑ i, (Real.log (nahmSolution D.A i) * Real.log (1 - nahmSolution D.A i) / 2 / ε -
          √ε * v i * Real.log (1 - nahmSolution D.A i) / ε -
            D.B i * Real.log (nahmSolution D.A i) + √ε * D.B i * v i) := by
  set l : ι → ℝ := fun i ↦ Real.log (nahmSolution D.A i)
  have hAl := (nahmEq_iff_log_one_sub_eq.1 (nahmEq_nahmSolution D.posDef)).2
  have h₁ : (fun i ↦ (n i : ℝ)) = ε⁻¹ • (√ε • v - l) := funext fun i ↦ by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, l]
    rw [← hv, inv_mul_cancel_left₀ hε.ne']
  have h₃ (y : ι → ℝ) : y ⬝ᵥ D.A *ᵥ l = ∑ i, y i * Real.log (1 - nahmSolution D.A i) := by
    simp only [dotProduct, hAl, l]
  have h₂ : l ⬝ᵥ D.A *ᵥ v = v ⬝ᵥ D.A *ᵥ l := D.isSymm.dotProduct_mulVec_comm
  rw [quadraticExponent_def, h₁]
  simp only [mulVec_smul, mulVec_sub, dotProduct_smul, smul_dotProduct, dotProduct_sub,
    sub_dotProduct, smul_eq_mul, h₂]
  simp only [h₃, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, mul_assoc,
    ← Finset.mul_sum]
  have h₄ : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have h₅ (y : ι → ℝ) : D.B ⬝ᵥ y = ∑ i, D.B i * y i := rfl
  rw [h₅, h₅]
  field_simp
  linear_combination (v ⬝ᵥ D.A *ᵥ v) * h₄

/-- The constant factors of the terms as the exponential of a sum over the coordinates. -/
private theorem sqrt_pow_mul_prod_eq_exp {x : ι → ℝ} (hx : ∀ i, 0 < x i ∧ x i < 1) (B : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    √(ε / (2 * π)) ^ Fintype.card ι * ∏ i, x i ^ B i * (1 - x i) ^ (-(1 / 2) : ℝ) =
      Real.exp (∑ i, (B i * Real.log (x i) - Real.log (1 - x i) / 2 -
        Real.log (2 * π / ε) / 2)) := by
  rw [Real.exp_sum, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (hx i).1,
    Real.rpow_def_of_pos (sub_pos.2 (hx i).2), ← Real.exp_add, ← Real.exp_add,
    ← inv_div (2 * π) ε, Real.log_inv]
  ring_nf

/-- The sum of the error terms in the exponent of a term of the Nahm sum. -/
private theorem abs_sum_add_mul_le {r₁ r₂ r₃ c v : ι → ℝ} {C E ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (h₁ : ∀ i, |r₁ i| ≤ |c i| * ε) (h₂ : ∀ i, |r₂ i| ≤ C * (ε * v i ^ 2))
    (h₃ : ∀ i, |r₃ i| ≤ C * (ε ^ 2 * v i ^ 4)) :
    |∑ i, (r₁ i + r₂ i / 2 + r₃ i / ε) + ε * E| ≤
      (∑ i, |c i| + |E| + 2 * C) * ε * (1 + ∑ i, v i ^ 2) ^ 2 := by
  have hV : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  set w := 1 + ∑ i, v i ^ 2
  have hw : 1 ≤ w := le_add_of_nonneg_right hV
  have hsum₂ : ∑ i, v i ^ 2 ≤ w ^ 2 := by nlinarith
  have hsum₄ : ∑ i, v i ^ 4 ≤ w ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ v i ^ 2)
      fun i _ ↦ sq_nonneg (v i)
    simp only [← pow_mul] at h
    exact h.trans (by gcongr; linarith)
  calc |∑ i, (r₁ i + r₂ i / 2 + r₃ i / ε) + ε * E|
      ≤ ∑ i, (|c i| * ε + C * (ε * v i ^ 2) + C * (ε * v i ^ 4)) + ε * |E| := by
        refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)) (by rw [abs_mul, abs_of_pos hε]))
        refine (abs_add_three _ _ _).trans (add_le_add_three (h₁ i) ?_ ?_)
        · rw [abs_div, abs_two]
          linarith [h₂ i, abs_nonneg (r₂ i)]
        · rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
          exact (h₃ i).trans_eq (by ring)
    _ = (∑ i, |c i| + |E|) * ε + C * ε * ∑ i, v i ^ 2 + C * ε * ∑ i, v i ^ 4 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, add_mul, mul_assoc]
        ring
    _ ≤ (∑ i, |c i| + |E|) * ε * w ^ 2 + C * ε * w ^ 2 + C * ε * w ^ 2 := by
        refine add_le_add_three (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw))
          ?_ ?_ <;> gcongr
    _ = _ := by ring

/-- The comparison of exponents in `exists_residueMajorantSummand_one_eq`, one coordinate at a
time. -/
private theorem sum_exponents_eq {a b c d e f r : ι → ℝ} {q E h ε : ℝ}
    (H : ∀ i, -a i - b i = c i / ε + d i - e i / 2 + h * f i - r i) :
    -(q / 2 + E + ∑ i, a i) - ∑ i, b i =
      (∑ i, c i) / ε + ∑ i, d i + (-(q + ∑ i, e i) / 2 + (h * ∑ i, f i - (∑ i, r i + E))) := by
  have key := Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ ↦ H i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_div, ← Finset.mul_sum] at key
  linarith

/-- **The terms near the saddle point.** Let `x` be the positive solution of the Nahm equations of
`A`, let `H = A + diag (x / (1 - x))`, and write `ε n = √ε v - log x`. If `√ε |v i| ≤ ρ` for all
`i`, then the term of index `n` of the Nahm sum at `i ε / (2π)` is

`exp (Λ / ε) √(ε / 2π) ^ N ∏ i, x i ^ B i (1 - x i) ^ (-1/2) exp (-vᵀHv / 2) exp X`

where `X` is `√ε` times an odd cubic polynomial in `v`, up to `O(ε (1 + ∑ i, v i ^ 2) ^ 2)`. -/
private theorem exists_residueMajorantSummand_one_eq [DecidableEq ι] (D : NahmDatum ℝ ι) :
    ∃ (α β : ι → ℝ) (C ρ : ℝ), 0 ≤ C ∧ 0 < ρ ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (n : ι → ℕ) (v : ι → ℝ),
      (∀ i, ε * n i = √ε * v i - Real.log (nahmSolution D.A i)) → (∀ i, |√ε * v i| ≤ ρ) →
        ∃ X : ℝ, residueMajorantSummand D 1 n ε = Real.exp (nahmRogersValue D.A / ε) *
          (√(ε / (2 * π)) ^ Fintype.card ι *
            ∏ i, nahmSolution D.A i ^ D.B i * (1 - nahmSolution D.A i) ^ (-(1 / 2) : ℝ)) *
          (Real.exp (-(v ⬝ᵥ nahmHessian D.A (nahmSolution D.A) *ᵥ v) / 2) * Real.exp X) ∧
        |X - √ε * ∑ i, (α i * v i + β i * v i ^ 3)| ≤ C * ε * (1 + ∑ i, v i ^ 2) ^ 2 := by
  set x := nahmSolution D.A
  have hx : NahmEq D.A x := nahmEq_nahmSolution D.posDef
  have hs (i : ι) : 0 < -Real.log (x i) := neg_pos.2 (Real.log_neg (hx.pos i) (hx.lt_one i))
  obtain ⟨C, ρ, hC, hρ, hT⟩ := exists_abs_dilogExpNeg_add_sub_le hs
  simp only [neg_neg, Real.exp_log (hx.pos _)] at hT
  choose c hc using fun i ↦ exists_abs_log_qPochhammer_exp_neg_sub_le (sub_pos.2 (hT i).1)
  refine ⟨fun i ↦ -D.B i - x i / (1 - x i) / 2, fun i ↦ x i / (1 - x i) ^ 2 / 6,
    ∑ i, |c i| + |D.C| + 2 * C, ρ, by positivity, hρ, fun ε hε n v hv hvρ ↦ ?_⟩
  have hε₀ := hε.1
  have h₂ : √ε ^ 2 = ε := Real.sq_sqrt hε₀.le
  have h₃ : √ε ^ 3 = ε * √ε := by rw [pow_succ, h₂]
  have h₄ : √ε ^ 4 = ε ^ 2 := by rw [← h₂, ← pow_mul, h₂]
  have hu (i : ι) : ε * n i = -Real.log (x i) + √ε * v i := by rw [hv, sub_eq_neg_add]
  set P : ι → ℝ := fun i ↦ qPochhammer (Real.exp (-ε)) (Real.exp (-ε)) (n i) with hP
  have hPpos (i : ι) : 0 < P i := qPochhammer_exp_neg_pos hε₀ (n i)
  -- The error terms of `log (P i)`, and of `F'` and `F`, where `F(t) = Li₂(exp (-t))`.
  have hb₁ (i : ι) := (hc i ε hε.1 (n i) (by rw [hu]; linarith [(abs_le.1 (hvρ i)).1])).trans
    (mul_le_mul_of_nonneg_right (le_abs_self (c i)) hε₀.le)
  have hb₂ (i : ι) := ((hT i).2 _ (hvρ i)).1
  have hb₃ (i : ι) := ((hT i).2 _ (hvρ i)).2
  simp only [hu] at hb₁
  simp only [mul_pow, h₂, h₃, h₄] at hb₂ hb₃
  refine ⟨_, ?_, (congrArg abs (sub_sub_cancel_left _ _)).trans_le
    ((abs_neg _).trans_le (abs_sum_add_mul_le hC hε₀ hb₁ hb₂ hb₃))⟩
  have hT : residueMajorantSummand D 1 n ε =
      Real.exp (-(ε * quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) - ∑ i, Real.log (P i)) := by
    rw [residueMajorantSummand_def, Real.exp_sub, Real.exp_sum]
    simp only [Real.exp_log (hPpos _)]
    simp only [Nat.cast_one, one_pow, one_mul, Nat.div_one, neg_mul, hP]
  have hvH : v ⬝ᵥ nahmHessian D.A x *ᵥ v =
      v ⬝ᵥ D.A *ᵥ v + ∑ i, x i / (1 - x i) * v i ^ 2 := by
    rw [nahmHessian_def, add_mulVec, dotProduct_add]
    simp only [dotProduct, mulVec_diagonal]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [hT, sqrt_pow_mul_prod_eq_exp (fun i ↦ ⟨hx.pos i, hx.lt_one i⟩) D.B hε₀, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, nahmRogersValue_eq_sum D.posDef,
    mul_quadraticExponent_eq D hε₀ hv, hvH]
  congr 1
  refine sum_exponents_eq fun i ↦ ?_
  simp only [P]
  field_simp
  ring

/-- The exponential of an exponent `X = h p + O(h² w²)` with `p = O(w²)`, while `h w²` is small. -/
private theorem abs_exp_sub_one_add_mul_le {X p h w c C : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hX : |X - h * p| ≤ C * h ^ 2 * w ^ 2) (hp : |p| ≤ c * w ^ 2) (hw : 1 ≤ w)
    (hsmall : (c + C) * (h * w ^ 2) ≤ 1) :
    |Real.exp X - (1 + h * p)| ≤ (C + (c + C) ^ 2) * h ^ 2 * w ^ 4 := by
  have hX' : |X| ≤ (c + C) * (h * w ^ 2) := by
    calc |X| = |(X - h * p) + h * p| := by ring_nf
      _ ≤ C * h ^ 2 * w ^ 2 + h * (c * w ^ 2) := by
        refine (abs_add_le _ _).trans (add_le_add hX ?_)
        rw [abs_mul, abs_of_nonneg hh]
        gcongr
      _ ≤ C * h * w ^ 2 + h * (c * w ^ 2) := by
        gcongr
        exact pow_le_of_le_one hh hh₁ two_ne_zero
      _ = _ := by ring
  calc |Real.exp X - (1 + h * p)| = |(Real.exp X - 1 - X) + (X - h * p)| := by ring_nf
    _ ≤ X ^ 2 + C * h ^ 2 * w ^ 2 := (abs_add_le _ _).trans
        (add_le_add (Real.abs_exp_sub_one_sub_id_le (hX'.trans hsmall)) hX)
    _ ≤ ((c + C) * (h * w ^ 2)) ^ 2 + C * h ^ 2 * w ^ 4 := by
        rw [← sq_abs X]
        gcongr
        norm_num
    _ = _ := by ring

omit [Fintype ι] in
private theorem abs_mul_add_mul_pow_three_le {α β y w : ℝ} (hw : 1 + y ^ 2 ≤ w) :
    |α * y + β * y ^ 3| ≤ (|α| + |β|) * w ^ 2 := by
  have h₁ : |y| ≤ w := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  have h₂ : 1 ≤ w := by nlinarith [sq_nonneg y]
  have h₃ : |y| ≤ w ^ 2 := by nlinarith
  have h₄ : |y| ^ 3 ≤ w ^ 2 := by
    calc |y| ^ 3 = |y| * y ^ 2 := by rw [← sq_abs]; ring
      _ ≤ w * w := by gcongr; linarith
      _ = w ^ 2 := by ring
  calc |α * y + β * y ^ 3| ≤ |α| * |y| + |β| * |y| ^ 3 := by
        rw [← abs_pow, ← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ |α| * w ^ 2 + |β| * w ^ 2 := by gcongr
    _ = _ := by ring

/-- In the window `|v i| ≤ ε ^ (-1/16)` the quantity `√ε (1 + ∑ i, v i ^ 2) ^ 2` is small. -/
private theorem eventually_sqrt_mul_one_add_sum_sq_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v : ι → ℝ, ‖v‖ ≤ ε ^ (-(1 / 16) : ℝ) →
      √ε * (1 + ∑ i, v i ^ 2) ^ 2 ≤ η := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have h : Tendsto (fun ε : ℝ ↦ (ε ^ (1 / 8 : ℝ) * (1 + N)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := (((Real.continuousAt_rpow_const 0 (1 / 8) (.inr (by norm_num))).tendsto.mul_const
      (1 + N : ℝ)).pow 2).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  filter_upwards [h.eventually_le_const hη, Ioo_mem_nhdsGT one_pos] with ε hε hε₁ v hv
  have hε₀ := hε₁.1
  have h₁ : √ε = (ε ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hε₀.le]
    norm_num
  have h₂ : ε ^ (1 / 4 : ℝ) * (ε ^ (-(1 / 16) : ℝ)) ^ 2 = ε ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_mul_natCast hε₀.le, ← Real.rpow_add hε₀]
    norm_num
  have hsum : ∑ i, v i ^ 2 ≤ N * (ε ^ (-(1 / 16) : ℝ)) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ ?_
    rw [← sq_abs]
    gcongr
    exact (norm_le_pi_norm v i).trans hv
  refine le_trans ?_ hε
  rw [h₁, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc ε ^ (1 / 4 : ℝ) * (1 + ∑ i, v i ^ 2)
      ≤ ε ^ (1 / 4 : ℝ) * (1 + N * (ε ^ (-(1 / 16) : ℝ)) ^ 2) := by gcongr
    _ = ε ^ (1 / 4 : ℝ) + N * ε ^ (1 / 8 : ℝ) := by rw [← h₂]; ring
    _ ≤ ε ^ (1 / 8 : ℝ) + N * ε ^ (1 / 8 : ℝ) := by
        gcongr ?_ + _
        exact Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁.2.le (by norm_num)
    _ = ε ^ (1 / 8 : ℝ) * (1 + N) := by ring

/-! ### The sum over the window -/

/-- The sum of a polynomial Gaussian over the points of the window is an integral up to `O(ε)`. -/
private theorem exists_abs_sum_eval_mul_exp_sub_integral_le {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (P : MvPolynomial ι ℝ) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    ∃ C, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (S : Finset (ι → ℕ)) (v : (ι → ℕ) → ι → ℝ),
      (∀ n, v n = fun i ↦ √ε * (n i - s i / ε)) → (∀ n, n ∈ S ↔ ‖v n‖ ≤ ε ^ (-(1 / 16) : ℝ)) →
      |√ε ^ Fintype.card ι * ∑ n ∈ S,
          MvPolynomial.eval (v n) P * Real.exp (-(v n ⬝ᵥ H *ᵥ v n) / 2) -
        ∫ v : ι → ℝ, MvPolynomial.eval v P * Real.exp (-(v ⬝ᵥ H *ᵥ v) / 2)| ≤ C * ε := by
  obtain ⟨C, hC⟩ := (hH.isBigO_tsum_nat_indicator_eval_mul_cexp_sub_integral
    (P.map Complex.ofRealHom) hs (a := 1 / 16) (by norm_num)
      (.of_forall fun _ ↦ subset_rfl) 1).bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with ε key hε S v hv hS
  -- The integrand is real.
  have hF (v : ι → ℝ) : MvPolynomial.eval (fun i ↦ (v i : ℂ)) (P.map Complex.ofRealHom) *
      Complex.exp (-((v ⬝ᵥ (H *ᵥ v) : ℝ) : ℂ) / 2) =
        ((MvPolynomial.eval v P * Real.exp (-(v ⬝ᵥ H *ᵥ v) / 2) : ℝ) : ℂ) := by
    have h := MvPolynomial.map_eval Complex.ofRealHom v P
    rw [Complex.ofRealHom_eq_coe] at h
    push_cast
    rw [h]
    rfl
  simp only [hF, ← hv] at key
  have hmem (n : ι → ℕ) : v n ∈ closedBall 0 (ε ^ (-(1 / 16) : ℝ)) ↔ n ∈ S := by
    rw [mem_closedBall_zero_iff, hS]
  rwa [tsum_eq_sum (s := S) fun n hn ↦ indicator_of_notMem (fun h ↦ hn ((hmem n).1 h)) _,
    Finset.sum_congr rfl fun n hn ↦ indicator_of_mem ((hmem n).2 hn) _, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, pow_one, Real.norm_of_nonneg (le_of_lt hε)] at key

/-- The terms of `f_{A,B,C}(i ε / (2π))` outside of the window are negligible. -/
private theorem exists_abs_residueMajorant_one_sub_sum_le (D : NahmDatum ℝ ι) :
    ∃ C, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ S : Finset (ι → ℕ),
      (∀ n, n ∈ S ↔ ‖nahmSaddleVariable D.A ε n‖ ≤ ε ^ (-(1 / 16) : ℝ)) →
        |residueMajorant D 1 ε - ∑ n ∈ S, residueMajorantSummand D 1 n ε| ≤
          C * ε * Real.exp (nahmRogersValue D.A / ε) := by
  obtain ⟨C, hC⟩ := exists_norm_analyticNahmSum_sub_tsum_le D one_ne_zero (a := 1 / 16)
    (by norm_num) 1
  refine ⟨C, fun ε hε S hS ↦ ?_⟩
  have hsummand (n : ι → ℕ) : nahmSummand D n (Complex.I * ((ε / (2 * π) : ℝ) : ℂ)) =
      (residueMajorantSummand D 1 n ε : ℂ) := by
    rw [nahmSummand_I_mul_ofReal_div, residueMajorantSummand_def]
    simp only [Nat.cast_one, one_pow, one_mul, Nat.div_one]
  have hS' : {n : ι → ℕ | ‖nahmSaddleVariable D.A ε n‖ ≤ ε ^ (-(1 / 16) : ℝ)} = S :=
    Set.ext fun n ↦ (hS n).symm
  have key := hC ε hε (Complex.I * ((ε / (2 * π) : ℝ) : ℂ)) (by simp [- Complex.ofReal_div])
    (by simp [- Complex.ofReal_div])
  rw [← ofReal_residueMajorant_one, hS', Finset.tsum_subtype' S fun n ↦ nahmSummand D n _] at key
  simp only [hsummand] at key
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real] at key
  simpa using key

private theorem prod_rpow_mul_rpow_nonneg (D : NahmDatum ℝ ι) :
    0 ≤ ∏ i, nahmSolution D.A i ^ D.B i * (1 - nahmSolution D.A i) ^ (-(1 / 2) : ℝ) :=
  have hx := nahmEq_nahmSolution D.posDef
  Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hx.pos i).le _)
    (Real.rpow_nonneg (sub_nonneg.2 (hx.lt_one i).le) _)

/-- The terms in the window, to second order in `√ε`. -/
private theorem exists_abs_exp_mul_residueMajorantSummand_sub_le [DecidableEq ι]
    (D : NahmDatum ℝ ι) :
    ∃ (α β : ι → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (n : ι → ℕ) (v : ι → ℝ),
      v = nahmSaddleVariable D.A ε n → ‖v‖ ≤ ε ^ (-(1 / 16) : ℝ) →
      |Real.exp (-(nahmRogersValue D.A / ε)) * residueMajorantSummand D 1 n ε -
          √(ε / (2 * π)) ^ Fintype.card ι *
            (∏ i, nahmSolution D.A i ^ D.B i * (1 - nahmSolution D.A i) ^ (-(1 / 2) : ℝ)) *
            ((1 + √ε * ∑ i, (α i * v i + β i * v i ^ 3)) *
              Real.exp (-(v ⬝ᵥ nahmHessian D.A (nahmSolution D.A) *ᵥ v) / 2))| ≤
        C * ε * (√(ε / (2 * π)) ^ Fintype.card ι *
          (∏ i, nahmSolution D.A i ^ D.B i * (1 - nahmSolution D.A i) ^ (-(1 / 2) : ℝ)) *
          ((1 + ∑ i, v i ^ 2) ^ 4 *
            Real.exp (-(v ⬝ᵥ nahmHessian D.A (nahmSolution D.A) *ᵥ v) / 2))) := by
  obtain ⟨α, β, C, ρ, hC, hρ, hT⟩ := exists_residueMajorantSummand_one_eq D
  set c₀ := ∏ i, nahmSolution D.A i ^ D.B i * (1 - nahmSolution D.A i) ^ (-(1 / 2) : ℝ)
  have hc₀ : 0 ≤ c₀ := prod_rpow_mul_rpow_nonneg D
  set c := ∑ i, (|α i| + |β i|)
  refine ⟨α, β, C + (c + C) ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_sqrt_mul_one_add_sum_sq_le (ι := ι) hρ,
    eventually_sqrt_mul_one_add_sum_sq_le (ι := ι) (η := (c + C + 1)⁻¹) (by positivity),
    Ioo_mem_nhdsGT one_pos] with ε hε₁ hε₂ hε n v hv hvn
  have hsq : √ε ^ 2 = ε := Real.sq_sqrt hε.1.le
  set w := 1 + ∑ i, v i ^ 2
  have hvw (i : ι) : 1 + v i ^ 2 ≤ w := add_le_add_right
    (Finset.single_le_sum (f := fun i ↦ v i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) 1
  have hw : 1 ≤ w := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hvρ (i : ι) : |√ε * v i| ≤ ρ := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg ε)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg ε)) (hε₁ v hvn)
    nlinarith [hvw i, sq_abs (v i), sq_nonneg (|v i| - 1)]
  have hpt (i : ι) : ε * n i = √ε * v i - Real.log (nahmSolution D.A i) := by
    have := congrFun (sqrt_smul_nahmSaddleVariable D.A hε.1 n) i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← hv] at this
    linarith
  obtain ⟨X, hX, hX'⟩ := hT ε ⟨hε.1, hε.2.le⟩ n v hpt hvρ
  have hp : |∑ i, (α i * v i + β i * v i ^ 3)| ≤ c * w ^ 2 := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_mul_add_mul_pow_three_le (hvw i))
  have hsmall : (c + C) * (√ε * w ^ 2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (hε₂ v hvn) (by positivity)).trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have key := abs_exp_sub_one_add_mul_le hC (Real.sqrt_nonneg ε) (Real.sqrt_le_one.2 hε.2.le)
    (by rwa [hsq]) hp hw hsmall
  rw [hsq] at key
  rw [hX, mul_assoc (Real.exp _), ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul, ← mul_sub, mul_comm (1 + _) (Real.exp _), ← mul_sub, abs_mul,
    abs_mul (Real.exp _), Real.abs_exp, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (Real.exp_nonneg _))
    (by positivity)).trans_eq (by ring)

/-- Summation of the estimate of `exists_abs_exp_mul_residueMajorantSummand_sub_le`. -/
private theorem abs_mul_sum_sub_le {σ : Type*} {S : Finset σ} {T G p W : σ → ℝ} {e F h c : ℝ}
    (H : ∀ n ∈ S, |e * T n - F * ((1 + h * p n) * G n)| ≤ c * (F * (W n * G n))) :
    |e * ∑ n ∈ S, T n - F * (∑ n ∈ S, G n + h * ∑ n ∈ S, p n * G n)| ≤
      c * (F * ∑ n ∈ S, W n * G n) := by
  have h₁ : e * ∑ n ∈ S, T n - F * (∑ n ∈ S, G n + h * ∑ n ∈ S, p n * G n) =
      ∑ n ∈ S, (e * T n - F * ((1 + h * p n) * G n)) := by
    simp only [Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_add_distrib, mul_add]
    exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ by ring)
  rw [h₁, Finset.mul_sum, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum H)

/-! ### The asymptotics on the imaginary axis -/

/-- The integral of an odd cubic polynomial against a centred Gaussian is zero. -/
private theorem integral_cubic_mul_exp_eq_zero (H : Matrix ι ι ℝ) (α β : ι → ℝ) :
    ∫ v : ι → ℝ, (∑ i, (α i * v i + β i * v i ^ 3)) * Real.exp (-(v ⬝ᵥ H *ᵥ v) / 2) = 0 := by
  refine integral_eq_zero_of_odd (.of_forall fun v ↦ ?_)
  simp only [mulVec_neg, neg_dotProduct_neg, Pi.neg_apply, ← neg_mul, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The combination of the estimates for the sum over the window and for its complement. -/
private theorem abs_mul_sub_le_of_window {e M T G P W R q h ε I₀ I₂ C K₀ K₁ K₂ K₃ : ℝ}
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hT : |e * T - R * q * (G + h * P)| ≤ C * ε * (R * q * W))
    (h₀ : |R * G - I₀| ≤ K₀ * ε) (h₁ : |R * P - 0| ≤ K₁ * ε) (h₂ : |R * W - I₂| ≤ K₂ * ε)
    (h₃ : |e * (M - T)| ≤ K₃ * ε) :
    |e * M - q * I₀| ≤ (K₃ + C * q * (I₂ + |K₂|) + q * K₀ + q * K₁) * ε := by
  have h₁' : |h * (R * P)| ≤ K₁ * ε := by
    rw [abs_mul, abs_of_nonneg hh]
    rw [sub_zero] at h₁
    exact (mul_le_of_le_one_left (abs_nonneg _) hh₁).trans h₁
  have h₂' : R * W ≤ I₂ + |K₂| := by
    have : K₂ * ε ≤ |K₂| := (mul_le_mul_of_nonneg_right (le_abs_self K₂) hε).trans
      (mul_le_of_le_one_right (abs_nonneg K₂) hε₁)
    linarith [(abs_le.1 h₂).2]
  calc |e * M - q * I₀| = |e * (M - T) + (e * T - R * q * (G + h * P)) +
        (q * (R * G - I₀) + q * (h * (R * P)))| := by ring_nf
    _ ≤ K₃ * ε + C * ε * (R * q * W) + (q * (K₀ * ε) + q * (K₁ * ε)) := by
        refine (abs_add_three _ _ _).trans (add_le_add_three h₃ hT ((abs_add_le _ _).trans ?_))
        rw [abs_mul, abs_mul, abs_of_nonneg hq]
        gcongr
    _ = K₃ * ε + C * ε * q * (R * W) + (q * (K₀ * ε) + q * (K₁ * ε)) := by ring
    _ ≤ K₃ * ε + C * ε * q * (I₂ + |K₂|) + (q * (K₀ * ε) + q * (K₁ * ε)) := by gcongr
    _ = _ := by ring

/-- The leading asymptotics of `f_{A,B,C}(i ε / (2π))`. -/
private theorem isBigO_exp_neg_mul_residueMajorant_one_sub [DecidableEq ι] (D : NahmDatum ℝ ι) :
    (fun ε ↦ Real.exp (-(nahmRogersValue D.A / ε)) * residueMajorant D 1 ε -
      nahmLeadingConstant D.A D.B) =O[𝓝[>] 0] fun ε ↦ ε := by
  obtain ⟨α, β, C, hC, hT⟩ := exists_abs_exp_mul_residueMajorantSummand_sub_le D
  have hx : NahmEq D.A (nahmSolution D.A) := nahmEq_nahmSolution D.posDef
  have hH := posDef_nahmHessian D.posDef fun i ↦ ⟨(hx.pos i).le, (hx.lt_one i).le⟩
  have hs (i : ι) : 0 < -Real.log (nahmSolution D.A i) :=
    neg_pos.2 (Real.log_neg (hx.pos i) (hx.lt_one i))
  have hpow : (2 * π) ^ ((Fintype.card ι : ℝ) / 2) = √(2 * π) ^ Fintype.card ι := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity), one_div_mul_eq_div]
  -- The polynomials `1`, `∑ i, (α i v i + β i v i ^ 3)` and `(1 + ∑ i, v i ^ 2) ^ 4`.
  obtain ⟨K₀, hK₀⟩ := exists_abs_sum_eval_mul_exp_sub_integral_le hH 1 hs
  obtain ⟨K₁, hK₁⟩ := exists_abs_sum_eval_mul_exp_sub_integral_le hH
    (∑ i, (MvPolynomial.C (α i) * MvPolynomial.X i +
      MvPolynomial.C (β i) * MvPolynomial.X i ^ 3)) hs
  obtain ⟨K₂, hK₂⟩ := exists_abs_sum_eval_mul_exp_sub_integral_le hH
    ((1 + ∑ i, MvPolynomial.X i ^ 2) ^ 4) hs
  obtain ⟨K₃, hK₃⟩ := exists_abs_residueMajorant_one_sub_sum_le D
  simp only [map_one, one_mul, map_sum, map_add, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, hH.integral_exp_neg_half_quadratic, hpow, integral_cubic_mul_exp_eq_zero]
    at hK₀ hK₁ hK₂
  set c₀ := ∏ i, nahmSolution D.A i ^ D.B i * (1 - nahmSolution D.A i) ^ (-(1 / 2) : ℝ) with hc₀
  have hc₀' : 0 ≤ c₀ := prod_rpow_mul_rpow_nonneg D
  set I₂ := ∫ v : ι → ℝ, (1 + ∑ i, v i ^ 2) ^ 4 *
    Real.exp (-(v ⬝ᵥ nahmHessian D.A (nahmSolution D.A) *ᵥ v) / 2)
  set q := c₀ / √(2 * π) ^ Fintype.card ι with hq
  refine .of_bound (K₃ + C * q * (I₂ + |K₂|) + q * K₀ + q * K₁) ?_
  filter_upwards [hT, hK₀, hK₁, hK₂, Ioo_mem_nhdsGT one_pos] with ε hT hK₀ hK₁ hK₂ hε
  set S := (finite_setOf_norm_nahmSaddleVariable_le D.A hε.1 (ε ^ (-(1 / 16) : ℝ))).toFinset
  have hS (n : ι → ℕ) : n ∈ S ↔ ‖nahmSaddleVariable D.A ε n‖ ≤ ε ^ (-(1 / 16) : ℝ) :=
    Set.Finite.mem_toFinset _
  have hv (n : ι → ℕ) : nahmSaddleVariable D.A ε n =
      fun i ↦ √ε * (n i - -Real.log (nahmSolution D.A i) / ε) := funext fun i ↦ by
    rw [nahmSaddleVariable_apply, neg_div, sub_neg_eq_add]
  have hF : √(ε / (2 * π)) ^ Fintype.card ι * c₀ =
      √ε ^ Fintype.card ι * q := by
    rw [hq, Real.sqrt_div hε.1.le, div_pow, div_mul_eq_mul_div, mul_div_assoc]
  have hK : nahmLeadingConstant D.A D.B = q * (√(2 * π) ^ Fintype.card ι *
      (nahmHessian D.A (nahmSolution D.A)).det ^ (-(1 / 2) : ℝ)) := by
    rw [nahmLeadingConstant_def, ← hc₀, hq]
    field_simp
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hε.1.le, hK]
  simp only [hF] at hT
  refine abs_mul_sub_le_of_window hC (by positivity) (Real.sqrt_nonneg ε)
    (Real.sqrt_le_one.2 hε.2.le) hε.1.le hε.2.le
    (abs_mul_sum_sub_le fun n hn ↦ hT n _ rfl ((hS n).1 hn))
    (hK₀ S _ hv hS) (hK₁ S _ hv hS) (hK₂ S _ hv hS) (K₃ := K₃) ?_
  rw [abs_mul, Real.abs_exp]
  refine (mul_le_mul_of_nonneg_left (hK₃ ε ⟨hε.1, hε.2.le⟩ S hS) (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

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
        residueMajorant (D.residue m fun i ↦ s i) 1 (m ^ 2 * t) - K) =O[𝓝[>] 0] fun t ↦ t :=
      ((isBigO_exp_neg_mul_residueMajorant_one_sub (D.residue m fun i ↦ s i)).comp_tendsto
        hmt).trans (isBigO_const_mul_self _ _ _)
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
    rw [← Complex.ofReal_inj, ofReal_residueMajorant D m ht]
    push_cast
    exact Finset.sum_congr rfl fun s _ ↦ by rw [ofReal_residueMajorant_one]; push_cast; rfl
  rw [Finset.sum_sub_distrib, hsplit, Finset.mul_sum]
  exact congrArg (· - _) (Finset.sum_congr rfl fun s _ ↦ mul_left_comm _ _ _)

/-- **The leading asymptotics of a Nahm sum on the imaginary axis.** As `t → 0⁺`,

`f_{A,B,C}(i t / (2π)) = exp (Λ / t) (K_{A,B} + O(t))`. -/
theorem isBigO_exp_neg_mul_analyticNahmSum_sub [DecidableEq ι] (D : NahmDatum ℝ ι) :
    (fun t : ℝ ↦ (Real.exp (-(nahmRogersValue D.A / t)) : ℂ) *
      analyticNahmSum D (Complex.I * ((t / (2 * π) : ℝ) : ℂ)) -
        (nahmLeadingConstant D.A D.B : ℂ)) =O[𝓝[>] 0] fun t ↦ t := by
  refine .of_norm_left ((isBigO_exp_neg_mul_residueMajorant_one_sub D).norm_left.congr_left
    fun t ↦ ?_)
  rw [← ofReal_residueMajorant_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real]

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
