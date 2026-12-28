/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Basic
public import TauCeti.NumberTheory.NahmSeries.RogersValue
import Mathlib.Data.Pi.Interval
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.Gaussian.PolynomialLatticeSum
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Modulus
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

/-!
# The tails of a Nahm sum near a root of unity

Let `D = (A, B, C)` be a real analytic Nahm datum with positive solution `x` and Rogers value `Λ`.
Let `τ` tend vertically to a real number for which `e(Re τ)` is a primitive `m`-th root of unity,
and write `Im τ = ε / (2π m)`. The terms of the Nahm sum `f_{A,B,C}(τ)` are largest near the index
`n = s / ε` with `s = -log x`. In the coordinates

`v i = √ε (n i - s i / ε)`

every term is at most `M exp (Λ / (m ε)) exp (-c ∑ i, v i ^ 2)`, with constants `M` and `c > 0`
which do not depend on `ε`, on the root of unity or on `n`. So the terms outside the window
`max |v i| ≤ ε ^ (-a)`, for a fixed `a > 0`, contribute only `O(ε ^ K) exp (Λ / (m ε))`, for every
`K`. The estimate is for the sum of the norms of the terms, so it also holds for every subfamily,
such as the indices in a residue class.

These bounds reduce the asymptotic expansion of a Nahm sum at a root of unity to a local
computation in the window. They are proved for the norms of the terms, and nothing is claimed about
their phases.

The Gaussian factor comes from the quadratic lower bound for the Nahm potential on the whole
orthant, and the factor `exp (Λ / (m ε))` from the lower bound for finite Euler products near a root
of unity, which loses only a constant.

## Main definitions

* `TauCeti.nahmSaddleVariable A ε n`: the coordinates `v`.

## Main results

* `TauCeti.exists_norm_nahmSummand_le`: the Gaussian bound for the terms.
* `TauCeti.exists_tsum_norm_nahmSummand_le`: the bound for sums over indices outside the window.
* `TauCeti.exists_norm_analyticNahmSum_sub_tsum_le`: the Nahm sum agrees with the sum over the
  window up to `O(ε ^ K) exp (Λ / (m ε))`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), §4.3, Claims 2 and 3; arXiv:1812.07690.
* M. Vlasenko, S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), Lemma 2.2 and Theorem 2.3.
-/

public section

open Complex Matrix Metric Set
open scoped Real

namespace TauCeti

open Polylog

variable {ι : Type*} [Fintype ι]

/-- The coordinates `v i = √ε (n i - s i / ε)` of the index `n` about the saddle point `s / ε` of a
Nahm sum, where `s = -log x` for the positive solution `x` of the Nahm equations of `A`. -/
noncomputable def nahmSaddleVariable (A : Matrix ι ι ℝ) (ε : ℝ) (n : ι → ℕ) : ι → ℝ :=
  fun i ↦ √ε * (n i + Real.log (nahmSolution A i) / ε)

@[simp]
theorem nahmSaddleVariable_apply (A : Matrix ι ι ℝ) (ε : ℝ) (n : ι → ℕ) (i : ι) :
    nahmSaddleVariable A ε n i = √ε * (n i + Real.log (nahmSolution A i) / ε) :=
  (rfl)

/-- The rescaled index `ε n` in terms of the saddle variable: `√ε v = ε n + log x`. -/
theorem sqrt_smul_nahmSaddleVariable (A : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε) (n : ι → ℕ) :
    √ε • nahmSaddleVariable A ε n =
      (fun i ↦ ε * (n i : ℝ)) + fun i ↦ Real.log (nahmSolution A i) := by
  ext i
  rw [Pi.smul_apply, nahmSaddleVariable_apply, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt hε.le, Pi.add_apply]
  field_simp

/-- For `ε > 0` only finitely many indices have a bounded saddle variable. -/
theorem finite_setOf_norm_nahmSaddleVariable_le (A : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    {n : ι → ℕ | ‖nahmSaddleVariable A ε n‖ ≤ r}.Finite := by
  classical
  refine (Set.finite_Icc 0 fun i ↦ ⌈r / √ε - Real.log (nahmSolution A i) / ε⌉₊).subset
    fun n hn ↦ ⟨zero_le, fun i ↦ ?_⟩
  have h := (le_abs_self _).trans ((norm_le_pi_norm _ i).trans hn)
  rw [nahmSaddleVariable_apply, ← le_div_iff₀' (Real.sqrt_pos.2 hε)] at h
  exact_mod_cast (le_sub_iff_add_le.2 h).trans (Nat.le_ceil _)

/-- The points of the radial paths lie in the upper half-plane. -/
private theorem im_pos_of_eq_div {m : ℕ} (hm : m ≠ 0) {ε : ℝ} (hε : 0 < ε) {τ : ℂ}
    (hτ : τ.im = ε / (2 * π * m)) : 0 < τ.im := by
  rw [hτ]
  positivity

/-- The bound for the terms of a Nahm sum in terms of the Nahm potential. If `e(Re τ)` is a
primitive `m`-th root of unity and `Im τ = ε / (2π m)`, then the lower bound for finite Euler
products bounds the term of index `n` by
`exp (N c_m - ε Q(n) / m - (∑ i, Li₂(exp (-ε n i)) - N π² / 6) / (m ε))`. -/
private theorem norm_nahmSummand_le_exp (D : NahmDatum ℝ ι) {m : ℕ} (hm : m ≠ 0) {ε : ℝ}
    (hε : 0 < ε) {τ : ℂ} (hτ : τ.im = ε / (2 * π * m))
    (hζ : IsPrimitiveRoot (cexp (2 * π * I * τ.re)) m) (n : ι → ℕ) :
    ‖nahmSummand D n τ‖ ≤ Real.exp (Fintype.card ι * (m ^ 2 + m * Real.log m) -
      ε / m * quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) -
      (∑ i, dilogExpNeg (ε * n i) - Fintype.card ι * (π ^ 2 / 6)) / (m * ε)) := by
  have him : 2 * π * τ.im = ε / m := by
    rw [hτ]
    field_simp
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 :=
    Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 (im_pos_of_eq_div hm hε hτ)
  have hP (i : ι) := norm_pos_iff.2 (qPochhammer_ne_zero_of_norm_lt_one hq hq.le (n i))
  have hfactor (i : ι) := hζ.le_log_norm_qPochhammer hm hε (n i)
  simp only [← him, ← Complex.exp_two_pi_mul_I_mul_eq_exp_re_mul_exp_im] at hfactor
  have hden : Real.exp (∑ i, ((dilogExpNeg (ε * n i) - π ^ 2 / 6) / (m * ε) -
      (m ^ 2 + m * Real.log m))) ≤
        ∏ i, ‖qPochhammer (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) (n i)‖ := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le)
      fun i _ ↦ (Real.le_log_iff_exp_le (hP i)).1 (hfactor i)
  rw [norm_nahmSummand, him]
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden).trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- A small multiple of `∑ i, v i ^ 2` dominates the linear term `√ε B ⬝ᵥ v` up to a constant. -/
private theorem neg_sqrt_mul_dotProduct_le (B v : ι → ℝ) {ε c : ℝ} (hε : ε ∈ Icc 0 1)
    (hc : 0 < c) :
    -(√ε * B ⬝ᵥ v) ≤ c / 4 * ∑ i, v i ^ 2 + (∑ i, B i ^ 2) / c := by
  rw [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq := two_mul_le_add_mul_sq (a := v i) (b := -(√ε * B i)) (half_pos hc)
  rw [neg_sq, mul_pow, Real.sq_sqrt hε.1, inv_div] at hsq
  have hεB : ε * B i ^ 2 / c ≤ B i ^ 2 / c := by
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg _) hε.2
  linear_combination hsq / 2 + hεB

/-- For `0 < ε ≤ 1` the exponent of the bound for the terms, multiplied by `m`, is at most
`Λ / ε - c / 4 ∑ i, v i ^ 2` up to a constant. Here `c ∑ i, v i ^ 2` is a lower bound for the
quadratic form of `A`. -/
private theorem exponent_le (D : NahmDatum ℝ ι) {ε c : ℝ} (hε : ε ∈ Ioc 0 1) (hc : 0 < c)
    (hA : ∀ v : ι → ℝ, c * ∑ i, v i ^ 2 ≤ v ⬝ᵥ D.A *ᵥ v) (n : ι → ℕ) :
    -(ε * quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) -
        (∑ i, dilogExpNeg (ε * n i) - Fintype.card ι * (π ^ 2 / 6)) / ε ≤
      nahmRogersValue D.A / ε - c / 4 * ∑ i, nahmSaddleVariable D.A ε n i ^ 2 +
        ((∑ i, D.B i ^ 2) / c + D.B ⬝ᵥ (fun i ↦ Real.log (nahmSolution D.A i)) + |D.C|) := by
  have hε₀ := hε.1
  set l : ι → ℝ := fun i ↦ Real.log (nahmSolution D.A i)
  set v := nahmSaddleVariable D.A ε n
  set u : ι → ℝ := fun i ↦ ε * (n i : ℝ)
  have huv : u + l = √ε • v := (sqrt_smul_nahmSaddleVariable D.A hε₀ n).symm
  have hu : u = ε • fun i ↦ (n i : ℝ) := funext fun _ ↦ (smul_eq_mul ..).symm
  -- The potential.
  have hV := card_mul_add_le_nahmRogersValue_add_nahmPotential D.isSymm (u := u)
    fun i ↦ by positivity
  rw [huv, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, Real.mul_self_sqrt hε₀.le,
    smul_eq_mul, nahmPotential_def] at hV
  have hQ : ε * quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) =
      u ⬝ᵥ D.A *ᵥ u / 2 / ε + D.B ⬝ᵥ u + ε * D.C := by
    rw [quadraticExponent_def, hu, mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    field_simp
  have hV' : (Fintype.card ι * (π ^ 2 / 6) - nahmRogersValue D.A) / ε + v ⬝ᵥ D.A *ᵥ v / 2 ≤
      (u ⬝ᵥ D.A *ᵥ u / 2 + ∑ i, dilogExpNeg (u i)) / ε := by
    rw [le_div_iff₀ hε₀, add_mul, div_mul_cancel₀ _ hε₀.ne']
    linarith
  -- The linear term.
  have hB : -(D.B ⬝ᵥ u) ≤ c / 4 * ∑ i, v i ^ 2 + (∑ i, D.B i ^ 2) / c + D.B ⬝ᵥ l := by
    have h : D.B ⬝ᵥ u = √ε * D.B ⬝ᵥ v - D.B ⬝ᵥ l := by
      rw [eq_sub_iff_add_eq, ← dotProduct_add, huv, dotProduct_smul, smul_eq_mul]
    linarith [neg_sqrt_mul_dotProduct_le D.B v ⟨hε₀.le, hε.2⟩ hc]
  have hC : -(ε * D.C) ≤ |D.C| := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hε₀.le).trans
      (mul_le_of_le_one_left (abs_nonneg _) hε.2)
  have hAv := hA v
  rw [hQ]
  rw [add_div, sub_div] at hV'
  rw [sub_div]
  linarith

/-- **The terms of a Nahm sum near a root of unity.** Let `Λ` be the Rogers value of the matrix `A`
of the datum `D`, and let `m ≠ 0`. There are constants `M` and `c > 0` such that, if
`Im τ = ε / (2π m)` with `0 < ε ≤ 1` and `e(Re τ)` is a primitive `m`-th root of unity, then every
term of the Nahm sum satisfies

`‖nahmSummand D n τ‖ ≤ M exp (Λ / (m ε)) exp (-c ∑ i, v i ^ 2)`,

where `v i = √ε (n i - s i / ε)` are the coordinates about the saddle point. The constants depend
only on `D` and `m`. The hypotheses on `τ` hold for `τ = a / m + i ε / (2π m)` with `a` coprime to
`m`. -/
theorem exists_norm_nahmSummand_le (D : NahmDatum ℝ ι) {m : ℕ} (hm : m ≠ 0) :
    ∃ M c : ℝ, 0 < c ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℂ, τ.im = ε / (2 * π * m) →
      IsPrimitiveRoot (cexp (2 * π * I * τ.re)) m → ∀ n : ι → ℕ,
        ‖nahmSummand D n τ‖ ≤ M * Real.exp (nahmRogersValue D.A / (m * ε)) *
          Real.exp (-c * ∑ i, nahmSaddleVariable D.A ε n i ^ 2) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  obtain ⟨c, hc, hA⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec (S := D.A) fun v hv ↦ by
    simpa using D.posDef.dotProduct_mulVec_pos hv
  refine ⟨Real.exp (Fintype.card ι * (m ^ 2 + m * Real.log m) + ((∑ i, D.B i ^ 2) / c +
    D.B ⬝ᵥ (fun i ↦ Real.log (nahmSolution D.A i)) + |D.C|) / m), c / 4 / m, by positivity,
    fun ε hε τ hτ hζ n ↦ (norm_nahmSummand_le_exp D hm hε.1 hτ hζ n).trans ?_⟩
  have h := div_le_div_of_nonneg_right (exponent_le D hε hc hA n) hm'.le
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hε₀ := hε.1
  calc _ = Fintype.card ι * (m ^ 2 + m * Real.log m) +
        (-(ε * quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) -
          (∑ i, dilogExpNeg (ε * n i) - Fintype.card ι * (π ^ 2 / 6)) / ε) / m := by
        field_simp
        ring
    _ ≤ _ := add_le_add_right h _
    _ = _ := by
        field_simp
        ring

/-- The Gaussian `exp (-c ∑ i, v i ^ 2)` in the form used for lattice sums of polynomial
Gaussians. -/
private theorem norm_eval_one_mul_cexp [DecidableEq ι] (c : ℝ) (v : ι → ℝ) :
    ‖MvPolynomial.eval (fun i ↦ (v i : ℂ)) 1 *
      cexp (-((v ⬝ᵥ (((2 * c) • (1 : Matrix ι ι ℝ)) *ᵥ v) : ℝ) : ℂ) / 2)‖ =
        Real.exp (-c * ∑ i, v i ^ 2) := by
  simp [Complex.norm_exp, smul_mulVec, dotProduct, sq, mul_left_comm (v _), mul_assoc,
    ← Finset.mul_sum, neg_div]

/-- **The tails of a Nahm sum near a root of unity.** Let `Λ` be the Rogers value of the matrix `A`
of the datum `D`, let `m ≠ 0`, and fix `a > 0` and `K`. There is a constant `C` such that, if
`Im τ = ε / (2π m)` with `0 < ε ≤ 1` and `e(Re τ)` is a primitive `m`-th root of unity, then

`∑ n ∈ S, ‖nahmSummand D n τ‖ ≤ C ε ^ K exp (Λ / (m ε))`

for every set `S` of indices outside the window `max |v i| ≤ ε ^ (-a)`, where
`v i = √ε (n i - s i / ε)`. For instance, `S` may consist of the indices outside the window in one
residue class. -/
theorem exists_tsum_norm_nahmSummand_le (D : NahmDatum ℝ ι) {m : ℕ} (hm : m ≠ 0) {a : ℝ}
    (ha : 0 < a) (K : ℕ) :
    ∃ C, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℂ, τ.im = ε / (2 * π * m) →
      IsPrimitiveRoot (cexp (2 * π * I * τ.re)) m → ∀ S : Set (ι → ℕ),
        (∀ n ∈ S, ε ^ (-a) < ‖nahmSaddleVariable D.A ε n‖) →
          ∑' n : S, ‖nahmSummand D n τ‖ ≤
            C * ε ^ K * Real.exp (nahmRogersValue D.A / (m * ε)) := by
  classical
  obtain ⟨M, c, hc, hM⟩ := exists_norm_nahmSummand_le D hm
  have hG : ((2 * c) • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul (by positivity)
  obtain ⟨C, hC⟩ := hG.exists_tsum_indicator_compl_norm_eval_mul_cexp_le 1 one_pos
    (mul_pos two_pos ha) (2 * K)
  refine ⟨|M| * C, fun ε hε τ hτ hζ S hS ↦ ?_⟩
  have hε₀ := hε.1
  have hτ₀ := im_pos_of_eq_div hm hε₀ hτ
  set E := Real.exp (nahmRogersValue D.A / (m * ε))
  -- The Gaussian sum over the points `√ε (n + log x / ε)`, `n ∈ ℤ^ι`, outside the window.
  have hradius : 1 * √ε ^ (-(2 * a)) = ε ^ (-a) := by
    rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul hε₀.le]
    ring_nf
  obtain ⟨hsum, hle⟩ := hC (√ε) (Real.sqrt_pos.2 hε₀)
    (fun i ↦ √ε * (Real.log (nahmSolution D.A i) / ε)) (closedBall 0 (ε ^ (-a))) (by rw [hradius])
  rw [pow_mul, Real.sq_sqrt hε₀.le] at hle
  simp only [norm_eval_one_mul_cexp] at hsum hle
  set g : (ι → ℤ) → ℝ := fun n ↦ (closedBall (0 : ι → ℝ) (ε ^ (-a)))ᶜ.indicator
    (fun v ↦ Real.exp (-c * ∑ i, v i ^ 2))
    fun i ↦ √ε * (Real.log (nahmSolution D.A i) / ε) + √ε * n i
  have hg₀ (n : ι → ℤ) : 0 ≤ g n := indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
  have hinj : Function.Injective fun (n : S) (i : ι) ↦ ((n : ι → ℕ) i : ℤ) := fun n n' h ↦
    Subtype.ext (funext fun i ↦ Int.ofNat_injective (congrFun h i))
  have hterm (n : S) : ‖nahmSummand D n τ‖ ≤ |M| * E * g fun i ↦ ((n : ι → ℕ) i : ℤ) := by
    have hpt : (fun i ↦ √ε * (Real.log (nahmSolution D.A i) / ε) +
        √ε * (((n : ι → ℕ) i : ℤ) : ℝ)) = nahmSaddleVariable D.A ε n := by
      ext i
      rw [nahmSaddleVariable_apply, Int.cast_natCast]
      ring
    simp only [g]
    rw [hpt, indicator_of_mem (by simpa using hS n n.property)]
    refine (hM ε hε τ hτ hζ n).trans ?_
    gcongr
    exact le_abs_self M
  calc ∑' n : S, ‖nahmSummand D n τ‖ ≤ ∑' n, |M| * E * g n :=
        Summable.tsum_le_tsum_of_inj _ hinj (fun n _ ↦ mul_nonneg (by positivity) (hg₀ n)) hterm
          ((summable_norm_nahmSummand D hτ₀).comp_injective Subtype.val_injective) (hsum.mul_left _)
    _ = |M| * E * ∑' n, g n := tsum_mul_left
    _ ≤ |M| * E * (C * ε ^ K) := by gcongr
    _ = |M| * C * ε ^ K * E := by ring

/-- **A Nahm sum near a root of unity is concentrated about the saddle point.** Let `Λ` be the
Rogers value of the matrix `A` of the datum `D`, let `m ≠ 0`, and fix `a > 0` and `K`. There is a
constant `C` such that, if `Im τ = ε / (2π m)` with `0 < ε ≤ 1` and `e(Re τ)` is a primitive `m`-th
root of unity, then the Nahm sum differs from the sum of its terms in the window
`max |v i| ≤ ε ^ (-a)`, where `v i = √ε (n i - s i / ε)`, by at most
`C ε ^ K exp (Λ / (m ε))`. -/
theorem exists_norm_analyticNahmSum_sub_tsum_le (D : NahmDatum ℝ ι) {m : ℕ} (hm : m ≠ 0) {a : ℝ}
    (ha : 0 < a) (K : ℕ) :
    ∃ C, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℂ, τ.im = ε / (2 * π * m) →
      IsPrimitiveRoot (cexp (2 * π * I * τ.re)) m →
        ‖analyticNahmSum D τ -
            ∑' n : {n : ι → ℕ | ‖nahmSaddleVariable D.A ε n‖ ≤ ε ^ (-a)}, nahmSummand D n τ‖ ≤
          C * ε ^ K * Real.exp (nahmRogersValue D.A / (m * ε)) := by
  obtain ⟨C, hC⟩ := exists_tsum_norm_nahmSummand_le D hm ha K
  refine ⟨C, fun ε hε τ hτ hζ ↦ ?_⟩
  have hτ₀ := im_pos_of_eq_div hm hε.1 hτ
  set S := {n : ι → ℕ | ‖nahmSaddleVariable D.A ε n‖ ≤ ε ^ (-a)}
  have hsum := summable_nahmSummand D hτ₀
  rw [analyticNahmSum_def, ← Summable.tsum_add_tsum_compl (s := S)
    (hsum.comp_injective Subtype.val_injective) (hsum.comp_injective Subtype.val_injective),
    add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm
    ((summable_norm_nahmSummand D hτ₀).comp_injective Subtype.val_injective)).trans
    (hC ε hε τ hτ hζ Sᶜ fun n hn ↦ not_le.1 hn)

end TauCeti
