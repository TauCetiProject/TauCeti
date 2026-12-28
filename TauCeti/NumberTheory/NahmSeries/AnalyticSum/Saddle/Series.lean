/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Analysis.SpecialFunctions.QPochhammer.Radial.Scaled
public import TauCeti.NumberTheory.Nahm.Datum
public import TauCeti.NumberTheory.NahmSeries.PositiveSolution
public import TauCeti.RingTheory.MvPolynomial.FormalGaussian.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.TotalDegree

/-!
# The formal saddle series of a Nahm sum at a root of unity

Let `D = (A, B, C)` be a real analytic Nahm datum with `N` variables, let `x` be the positive
solution of the Nahm equations of `A`, and let `ζ` be an `m`-th root of unity. This file studies the
formal series

`exp (∑ i, ψ_{w i,ζ}(v i / t, t ^ 2) - (B ⬝ v) t / m - (C + N / 24) t ^ 2 / m)
= ∑ p, P_{k,p}(v) t ^ p`

with `w i = ζ ^ k i x i ^ (1 / m)`. Here `ψ_{w,ζ}(v / t, t ^ 2)` stands for its asymptotic expansion
`∑ p, d_p(v) t ^ p`, which has the coefficients `TauCeti.pochhammerRadialScaledCoeff`.

The definition is motivated by Laplace's method for the Nahm sum at `q = ζ exp (-t ^ 2 / m)` as
`t → 0⁺`. Heuristically, the indices in the residue class of `k` modulo `m` contribute a Gaussian in
the rescaled index `v` times this series. The terms of the Nahm sum are expressed exactly through
the function `TauCeti.nahmSaddleRemainder` in `TauCeti.nahmSummand_mul_pow_eq`
(`TauCeti.NumberTheory.NahmSeries.AnalyticSum.Saddle.Summand`). If `ζ` is a primitive `m`-th root of
unity, this series is the asymptotic expansion of that function.

The series is defined as a formal power series in `t` whose coefficients are polynomials in `v`. The
polynomial `P_{k,p}` has total degree at most `3 p` and the parity of `p`, and `P_{k,0} = 1`. By
parity the formal Gaussian functional vanishes on `P_{k,p}` for odd `p`, so that only integral
powers of `ε = t ^ 2` remain after integration against a Gaussian.

The file `TauCeti.NumberTheory.NahmSeries.AnalyticSum.Saddle.Remainder` proves that the series is
the asymptotic expansion of the function `TauCeti.nahmSaddleRemainder`, which is defined by the
formula above. It does not prove an expansion of the terms of the Nahm sum.

## Main definitions

* `TauCeti.nahmSaddleRoot A m ζ k`: the vector `w`.
* `TauCeti.nahmSaddleExponent D m ζ k`: the formal exponent.
* `TauCeti.nahmSaddleSeries D m ζ k`: the formal series `∑ p, P_{k,p} t ^ p`.
* `TauCeti.nahmSaddleGaussianSeries D m ζ k`: the series `I_k(ε) = ∑ p, ⟨P_{k,2p}⟩ ε ^ p` of the
  Gaussian means of the coefficients of the even powers of `t`.

## Main results

* `TauCeti.constantCoeff_nahmSaddleSeries`: `P_{k,0} = 1`.
* `TauCeti.totalDegree_coeff_nahmSaddleSeries_le`: `P_{k,p}` has total degree at most `3 p`.
* `TauCeti.aeval_neg_X_coeff_nahmSaddleSeries`: `P_{k,p}(-v) = (-1) ^ p P_{k,p}(v)`.
* `TauCeti.formalGaussian_coeff_nahmSaddleSeries_of_odd`: the formal Gaussian functional vanishes on
  `P_{k,p}` for odd `p`.
* `TauCeti.constantCoeff_nahmSaddleGaussianSeries`: `I_k` has constant term `1`.
* `TauCeti.nahmSaddleExponent_mod`, `TauCeti.nahmSaddleSeries_mod`,
  `TauCeti.nahmSaddleGaussianSeries_mod`: the exponent and the two series depend only on `k` modulo
  `m`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, Proposition 2.2. The signs of the linear term and of the term
  `N / 24` are corrected here.
* M. Vlasenko and S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), 617–642; arXiv:1104.4008, Theorem 2.3.
-/

public section

open Finset MvPolynomial
open scoped PowerSeries

namespace TauCeti

variable {ι : Type*}

section Point

variable [Fintype ι]

/-- The `m`-th roots `w i = ζ ^ k i x i ^ (1 / m)` of the coordinates of the positive solution
`x = TauCeti.nahmSolution A` that belong to the residue class `k` modulo the order `m` of `ζ`. -/
noncomputable def nahmSaddleRoot (A : Matrix ι ι ℝ) (m : ℕ) (ζ : ℂ) (k : ι → ℕ) (i : ι) : ℂ :=
  ζ ^ k i * ((nahmSolution A i ^ (m : ℝ)⁻¹ : ℝ) : ℂ)

variable {A : Matrix ι ι ℝ} {m : ℕ} {ζ : ℂ}

theorem nahmSaddleRoot_def (A : Matrix ι ι ℝ) (m : ℕ) (ζ : ℂ) (k : ι → ℕ) (i : ι) :
    nahmSaddleRoot A m ζ k i = ζ ^ k i * ((nahmSolution A i ^ (m : ℝ)⁻¹ : ℝ) : ℂ) :=
  (rfl)

/-- If `ζ ^ m = 1`, then `w i ^ m = x i`. -/
theorem nahmSaddleRoot_pow (hζ : ζ ^ m = 1) (hm : m ≠ 0) (k : ι → ℕ) (i : ι) :
    nahmSaddleRoot A m ζ k i ^ m = nahmSolution A i := by
  rw [nahmSaddleRoot_def, mul_pow, pow_right_comm, hζ, one_pow, one_mul, ← Complex.ofReal_pow,
    Real.rpow_inv_natCast_pow (nahmSolution_nonneg A i) hm]

/-- If `ζ ^ m = 1`, then `w i` has norm `x i ^ (1 / m)`. -/
theorem norm_nahmSaddleRoot (hζ : ζ ^ m = 1) (hm : m ≠ 0) (k : ι → ℕ) (i : ι) :
    ‖nahmSaddleRoot A m ζ k i‖ = nahmSolution A i ^ (m : ℝ)⁻¹ := by
  rw [nahmSaddleRoot_def, norm_mul, norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ hm, one_pow,
    one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (nahmSolution_nonneg A i) _)]

theorem norm_nahmSaddleRoot_lt_one (hζ : ζ ^ m = 1) (hm : m ≠ 0) (k : ι → ℕ) (i : ι) :
    ‖nahmSaddleRoot A m ζ k i‖ < 1 := by
  rw [norm_nahmSaddleRoot hζ hm]
  exact Real.rpow_lt_one (nahmSolution_nonneg A i) (nahmSolution_lt_one A i) (by positivity)

/-- The vector `w` depends only on `k` modulo `m`. -/
theorem nahmSaddleRoot_mod (hζ : ζ ^ m = 1) (k : ι → ℕ) :
    nahmSaddleRoot A m ζ (fun i ↦ k i % m) = nahmSaddleRoot A m ζ k := by
  ext i
  rw [nahmSaddleRoot_def, nahmSaddleRoot_def, ← pow_eq_pow_mod _ hζ]

end Point

variable [Fintype ι]

/-- The formal exponent
`∑ i, ∑ p, d_{i,p}(v i) t ^ p - (B ⬝ v) t / m - (C + N / 24) t ^ 2 / m`
of the saddle series, as a power series in `t` over the polynomials in `v`. The polynomials
`d_{i,p}` are the coefficients `TauCeti.pochhammerRadialScaledCoeff m ζ (w i) p`. -/
noncomputable def nahmSaddleExponent (D : NahmDatum ℝ ι) (m : ℕ) (ζ : ℂ) (k : ι → ℕ) :
    (MvPolynomial ι ℂ)⟦X⟧ :=
  PowerSeries.mk (fun p ↦ ∑ i, Polynomial.aeval (X i)
      (pochhammerRadialScaledCoeff m ζ (nahmSaddleRoot D.A m ζ k i) p)) -
    PowerSeries.monomial 1 (∑ i, C ((D.B i : ℂ) / m) * X i) -
      PowerSeries.monomial 2 (C (((D.C : ℂ) + Fintype.card ι / 24) / m))

variable (D : NahmDatum ℝ ι) (m : ℕ) (ζ : ℂ) (k : ι → ℕ)

theorem coeff_nahmSaddleExponent (p : ℕ) :
    PowerSeries.coeff p (nahmSaddleExponent D m ζ k) =
      ∑ i, Polynomial.aeval (X i)
          (pochhammerRadialScaledCoeff m ζ (nahmSaddleRoot D.A m ζ k i) p) -
        (if p = 1 then ∑ i, C ((D.B i : ℂ) / m) * X i else 0) -
        if p = 2 then C (((D.C : ℂ) + Fintype.card ι / 24) / m) else 0 := by
  simp [nahmSaddleExponent, PowerSeries.coeff_monomial]

@[simp]
theorem constantCoeff_nahmSaddleExponent :
    PowerSeries.constantCoeff (nahmSaddleExponent D m ζ k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_nahmSaddleExponent]
  simp

/-- The coefficient of `t ^ p` in the formal exponent has total degree at most `p + 2`. -/
theorem totalDegree_coeff_nahmSaddleExponent_le (p : ℕ) :
    (PowerSeries.coeff p (nahmSaddleExponent D m ζ k)).totalDegree ≤ p + 2 := by
  rw [coeff_nahmSaddleExponent]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · refine totalDegree_finsetSum_le fun i _ ↦ ?_
    rw [Polynomial.aeval_eq_sum_range]
    refine totalDegree_finsetSum_le fun j hj ↦ (totalDegree_smul_le _ _).trans ?_
    rw [totalDegree_X_pow]
    exact (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans
      (natDegree_pochhammerRadialScaledCoeff_le ..)
  · split_ifs with h
    · refine totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X]
      omega
    · simp
  · split_ifs <;> simp

/-- The coefficient of `t ^ p` in the formal exponent has the parity of `p`. -/
theorem aeval_neg_X_coeff_nahmSaddleExponent (p : ℕ) :
    aeval (fun i ↦ -X i) (PowerSeries.coeff p (nahmSaddleExponent D m ζ k)) =
      (-1) ^ p * PowerSeries.coeff p (nahmSaddleExponent D m ζ k) := by
  have h (i : ι) : aeval (fun i ↦ -X i) (Polynomial.aeval (X i : MvPolynomial ι ℂ)
      (pochhammerRadialScaledCoeff m ζ (nahmSaddleRoot D.A m ζ k i) p)) =
      (-1) ^ p * Polynomial.aeval (X i : MvPolynomial ι ℂ)
        (pochhammerRadialScaledCoeff m ζ (nahmSaddleRoot D.A m ζ k i) p) := by
    have h1 := congrArg (Polynomial.aeval (X i : MvPolynomial ι ℂ))
      (pochhammerRadialScaledCoeff_comp_neg_X m ζ (nahmSaddleRoot D.A m ζ k i) p)
    rw [Polynomial.aeval_comp] at h1
    simpa [← Polynomial.aeval_algHom_apply] using h1
  rw [coeff_nahmSaddleExponent, map_sub, map_sub, map_sum, mul_sub, mul_sub, mul_sum]
  simp only [h]
  congr 2
  · split_ifs with hp
    · simp [hp]
    · simp
  · split_ifs with hp
    · simp [hp, algebraMap_eq]
    · simp

variable {m ζ} in
/-- The formal exponent depends only on `k` modulo `m`. -/
theorem nahmSaddleExponent_mod (hζ : ζ ^ m = 1) :
    nahmSaddleExponent D m ζ (fun i ↦ k i % m) = nahmSaddleExponent D m ζ k := by
  ext1 p
  simp only [coeff_nahmSaddleExponent, nahmSaddleRoot_mod hζ]

/-- The formal saddle series `∑ p, P_{k,p} t ^ p`, the formal exponential of
`TauCeti.nahmSaddleExponent D m ζ k`. -/
noncomputable def nahmSaddleSeries : (MvPolynomial ι ℂ)⟦X⟧ :=
  (PowerSeries.exp (MvPolynomial ι ℂ)).subst (nahmSaddleExponent D m ζ k)

theorem nahmSaddleSeries_def :
    nahmSaddleSeries D m ζ k =
      (PowerSeries.exp (MvPolynomial ι ℂ)).subst (nahmSaddleExponent D m ζ k) :=
  (rfl)

/-- The formal exponent has no constant term, so it can be substituted into the exponential
series. -/
theorem hasSubst_nahmSaddleExponent : PowerSeries.HasSubst (nahmSaddleExponent D m ζ k) :=
  .of_constantCoeff_zero' (constantCoeff_nahmSaddleExponent D m ζ k)

@[simp]
theorem constantCoeff_nahmSaddleSeries :
    PowerSeries.constantCoeff (nahmSaddleSeries D m ζ k) = 1 :=
  PowerSeries.constantCoeff_subst_exp (constantCoeff_nahmSaddleExponent D m ζ k)

/-- The polynomial `P_{k,p}` has total degree at most `3 p`. -/
theorem totalDegree_coeff_nahmSaddleSeries_le (p : ℕ) :
    (PowerSeries.coeff p (nahmSaddleSeries D m ζ k)).totalDegree ≤ 3 * p := by
  rw [nahmSaddleSeries_def, PowerSeries.coeff_subst_eq_sum_range _
    (constantCoeff_nahmSaddleExponent D m ζ k)]
  refine totalDegree_finsetSum_le fun j _ ↦ ?_
  rw [PowerSeries.coeff_exp, smul_eq_mul, IsScalarTower.algebraMap_apply ℚ ℂ, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine PowerSeries.totalDegree_coeff_pow_le (fun q ↦ ?_) j p
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
  · exact (totalDegree_coeff_nahmSaddleExponent_le D m ζ k q).trans (by omega)

/-- The polynomial `P_{k,p}` has the parity of `p`. -/
theorem aeval_neg_X_coeff_nahmSaddleSeries (p : ℕ) :
    aeval (fun i ↦ -X i) (PowerSeries.coeff p (nahmSaddleSeries D m ζ k)) =
      (-1) ^ p * PowerSeries.coeff p (nahmSaddleSeries D m ζ k) := by
  let φ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ := aeval fun i ↦ -X i
  have hE : PowerSeries.map (φ : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ)
      (nahmSaddleExponent D m ζ k) = PowerSeries.rescale (-1) (nahmSaddleExponent D m ζ k) := by
    ext1 p
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale]
    exact aeval_neg_X_coeff_nahmSaddleExponent D m ζ k p
  have hs := hasSubst_nahmSaddleExponent D m ζ k
  have h := (PowerSeries.map_subst_exp (φ : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) hs).trans
      ((congrArg (fun f ↦ (PowerSeries.exp _).subst f) hE).trans
        (PowerSeries.rescale_subst hs (-1) _).symm)
  simpa [nahmSaddleSeries_def, φ] using congrArg (PowerSeries.coeff p) h

/-- The formal Gaussian functional of any covariance matrix vanishes on `P_{k,p}` for odd `p`. -/
theorem formalGaussian_coeff_nahmSaddleSeries_of_odd (S : Matrix ι ι ℂ) {p : ℕ} (hp : Odd p) :
    S.formalGaussian (PowerSeries.coeff p (nahmSaddleSeries D m ζ k)) = 0 := by
  have h := S.formalGaussian_aeval_neg_X (PowerSeries.coeff p (nahmSaddleSeries D m ζ k))
  rw [aeval_neg_X_coeff_nahmSaddleSeries, hp.neg_one_pow, neg_one_mul, map_neg] at h
  exact self_eq_neg.1 h.symm

variable {m ζ} in
/-- The saddle series depends only on `k` modulo `m`. -/
theorem nahmSaddleSeries_mod (hζ : ζ ^ m = 1) :
    nahmSaddleSeries D m ζ (fun i ↦ k i % m) = nahmSaddleSeries D m ζ k := by
  rw [nahmSaddleSeries_def, nahmSaddleSeries_def, nahmSaddleExponent_mod D k hζ]

/-! ### Gaussian means of the coefficients -/

variable [DecidableEq ι]

/-- The power series `I_k(ε) = ∑ p, ⟨P_{k,2p}⟩ ε ^ p`, where `∑ p, P_{k,p}(v) t ^ p` is the saddle
series `TauCeti.nahmSaddleSeries` and `⟨P⟩` is the mean of `P(v)` for the Gaussian weight
`exp (-vᵀHv / (2m))`, with `H` the Hessian at the positive solution. The mean is taken as a value of
the formal Gaussian functional, whose covariance matrix is `(H / m)⁻¹`. -/
noncomputable def nahmSaddleGaussianSeries : ℂ⟦X⟧ :=
  .mk fun p ↦ (((m : ℝ)⁻¹ • nahmHessian D.A (nahmSolution D.A))⁻¹.map Complex.ofReal).formalGaussian
    (PowerSeries.coeff (2 * p) (nahmSaddleSeries D m ζ k))

theorem coeff_nahmSaddleGaussianSeries (p : ℕ) :
    PowerSeries.coeff p (nahmSaddleGaussianSeries D m ζ k) =
      (((m : ℝ)⁻¹ • nahmHessian D.A (nahmSolution D.A))⁻¹.map Complex.ofReal).formalGaussian
        (PowerSeries.coeff (2 * p) (nahmSaddleSeries D m ζ k)) :=
  PowerSeries.coeff_mk ..

/-- The series `I_k` has constant term `1`. -/
@[simp]
theorem constantCoeff_nahmSaddleGaussianSeries :
    PowerSeries.constantCoeff (nahmSaddleGaussianSeries D m ζ k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_nahmSaddleGaussianSeries, mul_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_nahmSaddleSeries,
    Matrix.formalGaussian_one]

variable {m ζ} in
/-- The series `I_k` depends only on `k` modulo `m`. -/
theorem nahmSaddleGaussianSeries_mod (hζ : ζ ^ m = 1) :
    nahmSaddleGaussianSeries D m ζ (fun i ↦ k i % m) = nahmSaddleGaussianSeries D m ζ k := by
  ext p
  simp only [coeff_nahmSaddleGaussianSeries, nahmSaddleSeries_mod D k hζ]

end TauCeti
