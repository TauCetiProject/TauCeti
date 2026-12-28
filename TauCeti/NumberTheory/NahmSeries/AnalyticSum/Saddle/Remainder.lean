/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Saddle.Series
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.Analysis.SpecialFunctions.Gaussian.PolynomialLatticeSum
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The remaining exponential of a Nahm sum about the saddle point

Let `D = (A, B, C)` be a real analytic Nahm datum with `N` variables and positive solution `x`, and
let `ζ` be a primitive `m`-th root of unity. This file proves an expansion as `t → 0⁺` of the
function

`R_k(v, t) = exp (∑ i, ψ_{w i,ζ}(v i / t, t ^ 2) - (B ⬝ v) t / m - (C + N / 24) t ^ 2 / m)`,

where `w i = ζ ^ k i x i ^ (1 / m)` and `ψ` is the radial remainder `TauCeti.pochhammerRadialPsi`.

The formula is motivated by Laplace's method for the Nahm sum at `q = ζ exp (-ε / m)`, with
`t = √ε`. There one writes the index as `n = -log x / ε + v / √ε`. For `n` in the residue class of
`k` modulo `m`, the leading terms of the infinite q-Pochhammer products and the quadratic form of
`A` should give a constant and a Gaussian in `v`, and `R_k(v, t)` should be the exponential of the
other terms. The summand `N / 24` corresponds to the factor `(q; q)_∞ ^ (-N)`. This file takes the
formula for `R_k` as a definition. Its relation to the terms of the Nahm sum is
`TauCeti.nahmSummand_mul_pow_eq` in `TauCeti.NumberTheory.NahmSeries.AnalyticSum.Saddle.Summand`.

The main results say that `R_k(v, t)` has the expansion `∑ p, P_{k,p}(v) t ^ p`, where `P_{k,p}` are
the coefficients of the formal series `TauCeti.nahmSaddleSeries`. The error of the truncation below
`t ^ L` is `O((t (1 + ‖v‖) ^ 3) ^ L)`, uniformly in `k` and for `‖v‖ ≤ ε ^ (-a)` with a fixed
`a ≤ 1 / 6`. Multiplied by a Gaussian and by the covolume `√ε ^ N`, the sum of the errors over the
points of a translate of `√ε ℤ^ι` in this window is `O(√ε ^ L)`.

## Main definitions

* `TauCeti.nahmSaddleRemainder D m ζ k v t`: the exponential `R_k(v, t)`.

## Main results

* `TauCeti.exists_norm_nahmSaddleRemainder_sub_sum_le`: the expansion for complex `v`, uniformly for
  bounded `t (1 + ‖v‖) ^ 3`.
* `TauCeti.exists_eventually_norm_nahmSaddleRemainder_sub_sum_le`: the expansion for real `v` in the
  window `‖v‖ ≤ ε ^ (-a)`.
* `TauCeti.exists_eventually_tsum_norm_nahmSaddleRemainder_sub_sum_le`: the bound for the sum of the
  errors over lattice points in the window.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, Proposition 2.2 and §4.2. The signs of the linear term and of
  the term `N / 24` are corrected here.
* M. Vlasenko and S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), 617–642; arXiv:1104.4008, Theorem 2.3.
-/

public section

open Filter Finset MvPolynomial
open scoped Matrix PowerSeries Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] {m : ℕ} {ζ : ℂ}

/-- The function

`R_k(v, t) = exp (∑ i, ψ_{w i,ζ}(v i / t, t ^ 2) - (B ⬝ v) t / m - (C + N / 24) t ^ 2 / m)`

with `w = TauCeti.nahmSaddleRoot D.A m ζ k` and `N` the number of variables. If `ζ ^ m = 1`
and `m ≠ 0`, it is the factor that is left of a term of the Nahm sum of `D`, for an index in the
residue class `k` modulo `m`, after a constant and the Gaussian about the saddle point have been
split off (`TauCeti.nahmSummand_mul_pow_eq`). -/
noncomputable def nahmSaddleRemainder (D : NahmDatum ℝ ι) (m : ℕ) (ζ : ℂ) (k : ι → ℕ) (v : ι → ℂ)
    (t : ℝ) : ℂ :=
  Complex.exp (∑ i, pochhammerRadialPsi m ζ (nahmSaddleRoot D.A m ζ k i) (v i / t) (t ^ 2) -
    (∑ i, D.B i * v i) / m * t - (D.C + Fintype.card ι / 24) / m * t ^ 2)

theorem nahmSaddleRemainder_def (D : NahmDatum ℝ ι) (m : ℕ) (ζ : ℂ) (k : ι → ℕ) (v : ι → ℂ)
    (t : ℝ) :
    nahmSaddleRemainder D m ζ k v t =
      Complex.exp (∑ i, pochhammerRadialPsi m ζ (nahmSaddleRoot D.A m ζ k i) (v i / t) (t ^ 2) -
        (∑ i, D.B i * v i) / m * t - (D.C + Fintype.card ι / 24) / m * t ^ 2) :=
  (rfl)

/-- The exponential `R_k` depends only on `k` modulo `m`. -/
theorem nahmSaddleRemainder_mod (D : NahmDatum ℝ ι) (hζ : ζ ^ m = 1) (k : ι → ℕ) :
    nahmSaddleRemainder D m ζ (fun i ↦ k i % m) = nahmSaddleRemainder D m ζ k := by
  ext v t
  simp only [nahmSaddleRemainder_def, nahmSaddleRoot_mod hζ]

/-- The values of the coefficients of the formal exponent. -/
private theorem eval_coeff_nahmSaddleExponent (D : NahmDatum ℝ ι) (k : ι → ℕ) (v : ι → ℂ)
    (p : ℕ) :
    eval v (PowerSeries.coeff p (nahmSaddleExponent D m ζ k)) =
      ∑ i, (pochhammerRadialScaledCoeff m ζ (nahmSaddleRoot D.A m ζ k i) p).eval (v i) -
        (if p = 1 then (∑ i, D.B i * v i) / m else 0) -
        if p = 2 then ((D.C : ℂ) + Fintype.card ι / 24) / m else 0 := by
  have h (P : Polynomial ℂ) (i : ι) :
      eval v (Polynomial.aeval (X i : MvPolynomial ι ℂ) P) = P.eval (v i) := by
    rw [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply]
    simp
  rw [coeff_nahmSaddleExponent, map_sub, map_sub, map_sum]
  simp only [h]
  congr 2 <;> split_ifs <;> simp [sum_div, div_mul_eq_mul_div]

/-- The expansion of the exponent of `R_k(v, t)` for one residue class. For `L ≥ 3` the terms of
degree one and two in `t` belong to the truncation. -/
private theorem exists_norm_exponent_sub_sum_le (D : NahmDatum ℝ ι) (hζ : IsPrimitiveRoot ζ m)
    (hm : m ≠ 0) (k : ι → ℕ) {L : ℕ} (hL : 3 ≤ L) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ v : ι → ℂ,
      (∀ i, -((v i).re * t) ≤ -Real.log (nahmSolution D.A i) / 2) → t * (1 + ‖v‖) ^ 3 ≤ R →
        ‖∑ i, pochhammerRadialPsi m ζ (nahmSaddleRoot D.A m ζ k i) (v i / t) (t ^ 2) -
            (∑ i, D.B i * v i) / m * t - (D.C + Fintype.card ι / 24) / m * t ^ 2 -
          ∑ p ∈ range L, eval v (PowerSeries.coeff p (nahmSaddleExponent D m ζ k)) * (t : ℂ) ^ p‖ ≤
          C * (t * (1 + ‖v‖) ^ 3) ^ L := by
  have hw := norm_nahmSaddleRoot_lt_one (A := D.A) hζ.pow_eq_one hm k
  choose C hC₀ hC using fun i ↦
    hζ.exists_norm_pochhammerRadialPsi_div_sub_sum_le hm (hw i) L R
  refine ⟨∑ i, C i, sum_nonneg fun i _ ↦ hC₀ i, fun t ht v hv hvR ↦ ?_⟩
  have ht₀ := ht.1
  have hsum : ∑ p ∈ range L, eval v (PowerSeries.coeff p (nahmSaddleExponent D m ζ k)) *
      (t : ℂ) ^ p = ∑ i, ∑ p ∈ range L,
        (pochhammerRadialScaledCoeff m ζ (nahmSaddleRoot D.A m ζ k i) p).eval (v i) * (t : ℂ) ^ p -
          (∑ i, D.B i * v i) / m * t - (D.C + Fintype.card ι / 24) / m * t ^ 2 := by
    simp only [eval_coeff_nahmSaddleExponent, sub_mul, sum_sub_distrib, ite_mul, zero_mul,
      sum_ite_eq', Finset.mem_range, show 1 < L by omega, show 2 < L by omega, ite_true, pow_one]
    rw [sum_comm]
    simp only [sum_mul]
  rw [hsum, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hvi : t * (1 + ‖v i‖) ^ 3 ≤ t * (1 + ‖v‖) ^ 3 := by
    gcongr
    exact norm_le_pi_norm v i
  refine (hC i t ht (v i) ?_ (hvi.trans hvR)).trans ?_
  · rw [norm_nahmSaddleRoot hζ.pow_eq_one hm,
      Real.log_rpow ((nahmEq_nahmSolution D.posDef).pos i)]
    convert div_le_div_of_nonneg_right (hv i) m.cast_nonneg using 1 <;> ring
  · gcongr
    exact hC₀ i

/-- The values of the formal exponent at `v` have no constant term. -/
private theorem constantCoeff_map_nahmSaddleExponent (D : NahmDatum ℝ ι) (k : ι → ℕ) (v : ι → ℂ) :
    PowerSeries.constantCoeff (PowerSeries.map (eval v) (nahmSaddleExponent D m ζ k)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  simp

/-- The formal exponential commutes with evaluation at `v` and with rescaling of `t`. -/
private theorem subst_exp_rescale_map_nahmSaddleExponent (D : NahmDatum ℝ ι) (k : ι → ℕ)
    (v : ι → ℂ) (c : ℂ) :
    (PowerSeries.exp ℂ).subst
        (PowerSeries.rescale c (PowerSeries.map (eval v) (nahmSaddleExponent D m ζ k))) =
      PowerSeries.rescale c (PowerSeries.map (eval v) (nahmSaddleSeries D m ζ k)) := by
  rw [nahmSaddleSeries_def, PowerSeries.map_subst_exp _ (hasSubst_nahmSaddleExponent D m ζ k),
    PowerSeries.rescale_subst
      (.of_constantCoeff_zero' (constantCoeff_map_nahmSaddleExponent D k v))]

/-- The expansion of `R_k(v, t)` for one residue class and `L ≥ 3`. After scaling the coefficient of
`t ^ p` by `(1 + ‖v‖) ^ (-3 p)` it is an expansion in powers of `t (1 + ‖v‖) ^ 3` with coefficients
that are bounded in `v`. -/
private theorem exists_norm_nahmSaddleRemainder_sub_sum_le_of_le (D : NahmDatum ℝ ι)
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) (k : ι → ℕ) {L : ℕ} (hL : 3 ≤ L) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ v : ι → ℂ,
      (∀ i, -((v i).re * t) ≤ -Real.log (nahmSolution D.A i) / 2) → t * (1 + ‖v‖) ^ 3 ≤ R →
        ‖nahmSaddleRemainder D m ζ k v t -
          ∑ p ∈ range L, eval v (PowerSeries.coeff p (nahmSaddleSeries D m ζ k)) * (t : ℂ) ^ p‖ ≤
          C * (t * (1 + ‖v‖) ^ 3) ^ L := by
  obtain ⟨M, hM₀, hM⟩ := exists_norm_exponent_sub_sum_le D hζ hm k hL R
  set E := nahmSaddleExponent D m ζ k
  set M' := M + ∑ p ∈ range L, (PowerSeries.coeff p E).l1Norm
  obtain ⟨C, hC₀, hC⟩ := PowerSeries.exists_norm_cexp_sub_eval_trunc_subst_exp_le L M' R
  refine ⟨C, hC₀, fun t ht v hv hvR ↦ ?_⟩
  have ht₀ := ht.1
  have hy : 1 ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg v)
  set c : ℂ := ((((1 + ‖v‖) ^ 3)⁻¹ : ℝ) : ℂ)
  set x : ℂ := ((t * (1 + ‖v‖) ^ 3 : ℝ) : ℂ)
  have hcx : c * x = t := by
    simp only [c, x, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have hx : ‖x‖ = t * (1 + ‖v‖) ^ 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- The value at `x` of a truncated series with the weights `c ^ p`.
  have heval (f : (MvPolynomial ι ℂ)⟦X⟧) :
      (PowerSeries.trunc L (PowerSeries.rescale c (PowerSeries.map (eval v) f))).eval x =
        ∑ p ∈ range L, eval v (PowerSeries.coeff p f) * (t : ℂ) ^ p := by
    simp only [PowerSeries.eval_trunc, PowerSeries.coeff_rescale, PowerSeries.coeff_map, ← hcx]
    exact sum_congr rfl fun p _ ↦ by ring
  have key := hC (PowerSeries.rescale c (PowerSeries.map (eval v) E))
    (by rw [PowerSeries.constantCoeff_rescale, constantCoeff_map_nahmSaddleExponent])
    (fun p hp ↦ ?_)
    x (∑ i, pochhammerRadialPsi m ζ (nahmSaddleRoot D.A m ζ k i) (v i / t) (t ^ 2) -
      (∑ i, D.B i * v i) / m * t - (D.C + Fintype.card ι / 24) / m * t ^ 2) (hx.trans_le hvR) ?_
  · rwa [subst_exp_rescale_map_nahmSaddleExponent, heval, hx] at key
  · rcases p.eq_zero_or_pos with rfl | hp₀
    · simpa [E] using add_nonneg hM₀ (sum_nonneg fun p _ ↦ (PowerSeries.coeff p E).l1Norm_nonneg)
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_pow, ← pow_mul, inv_mul_le_iff₀ (by positivity),
      mul_comm]
    refine (norm_eval_le_l1Norm_mul_one_add_norm_pow _ v).trans ?_
    have hle : (PowerSeries.coeff p E).l1Norm ≤ M' :=
      (single_le_sum (fun p _ ↦ (PowerSeries.coeff p E).l1Norm_nonneg)
        (Finset.mem_range.2 hp)).trans (le_add_of_nonneg_left hM₀)
    gcongr
    · exact (l1Norm_nonneg _).trans hle
    · exact (totalDegree_coeff_nahmSaddleExponent_le D m ζ k p).trans (by omega)
  · rw [heval, hx]
    refine (hM t ht v hv hvR).trans ?_
    gcongr
    exact le_add_of_nonneg_right (sum_nonneg fun p _ ↦ (PowerSeries.coeff p E).l1Norm_nonneg)

/-- The expansion of `R_k(v, t)` for one residue class. The terms with `L ≤ p < L + 3` are part of
the error. -/
private theorem exists_norm_nahmSaddleRemainder_sub_sum_le_aux (D : NahmDatum ℝ ι)
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) (k : ι → ℕ) (L : ℕ) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ v : ι → ℂ,
      (∀ i, -((v i).re * t) ≤ -Real.log (nahmSolution D.A i) / 2) → t * (1 + ‖v‖) ^ 3 ≤ R →
        ‖nahmSaddleRemainder D m ζ k v t -
          ∑ p ∈ range L, eval v (PowerSeries.coeff p (nahmSaddleSeries D m ζ k)) * (t : ℂ) ^ p‖ ≤
          C * (t * (1 + ‖v‖) ^ 3) ^ L := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_nahmSaddleRemainder_sub_sum_le_of_le D hζ hm k (Nat.le_add_left 3 L) R
  set P := fun p ↦ PowerSeries.coeff p (nahmSaddleSeries D m ζ k)
  refine ⟨C * |R| ^ 3 + ∑ j ∈ range 3, (P (L + j)).l1Norm * |R| ^ j, add_nonneg (by positivity)
    (sum_nonneg fun j _ ↦ mul_nonneg (l1Norm_nonneg _) (by positivity)), fun t ht v hv hvR ↦ ?_⟩
  have ht₀ := ht.1
  have hy : 1 ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg v)
  set x := t * (1 + ‖v‖) ^ 3
  have hxR : x ≤ |R| := hvR.trans (le_abs_self R)
  have h := hC t ht v hv hvR
  rw [sum_range_add, ← sub_sub] at h
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h (norm_sum_le _ _)).trans ?_)
  rw [add_mul, sum_mul]
  refine add_le_add ?_ (sum_le_sum fun j _ ↦ ?_)
  · rw [pow_add, mul_comm (x ^ L), ← mul_assoc]
    gcongr
  · calc _ ≤ (P (L + j)).l1Norm * (1 + ‖v‖) ^ (3 * (L + j)) * t ^ (L + j) := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht₀.le]
          gcongr
          refine (norm_eval_le_l1Norm_mul_one_add_norm_pow _ v).trans ?_
          gcongr
          · exact l1Norm_nonneg _
          · exact totalDegree_coeff_nahmSaddleSeries_le D m ζ k _
      _ = (P (L + j)).l1Norm * x ^ (L + j) := by
          rw [mul_assoc, pow_mul, ← mul_pow, mul_comm (_ ^ 3) t]
      _ = (P (L + j)).l1Norm * x ^ j * x ^ L := by ring
      _ ≤ _ := by
          gcongr
          exact l1Norm_nonneg _

/-- **The expansion of the remaining exponential about the saddle point.** Let `ζ` be a primitive
`m`-th root of unity with `m ≠ 0`. Fix `L` and `R`. There is a constant `C` such that

`‖R_k(v, t) - ∑_{p < L} P_{k,p}(v) t ^ p‖ ≤ C (t (1 + ‖v‖) ^ 3) ^ L`

for all `k`, all `0 < t ≤ 1` and all `v ∈ ℂ^ι` with `t (1 + ‖v‖) ^ 3 ≤ R` and
`-Re (v i) t ≤ -log (x i) / 2` for all `i`. The last condition keeps the factors of the infinite
products away from `0`. -/
theorem exists_norm_nahmSaddleRemainder_sub_sum_le (D : NahmDatum ℝ ι)
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) (L : ℕ) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ k : ι → ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ v : ι → ℂ,
      (∀ i, -((v i).re * t) ≤ -Real.log (nahmSolution D.A i) / 2) → t * (1 + ‖v‖) ^ 3 ≤ R →
        ‖nahmSaddleRemainder D m ζ k v t -
          ∑ p ∈ range L, eval v (PowerSeries.coeff p (nahmSaddleSeries D m ζ k)) * (t : ℂ) ^ p‖ ≤
          C * (t * (1 + ‖v‖) ^ 3) ^ L := by
  classical
  choose C hC₀ hC using fun k : ι → Fin m ↦
    exists_norm_nahmSaddleRemainder_sub_sum_le_aux D hζ hm (fun i ↦ (k i : ℕ)) L R
  refine ⟨∑ k, C k, sum_nonneg fun k _ ↦ hC₀ k, fun k t ht v hv hvR ↦ ?_⟩
  let k' : ι → Fin m := fun i ↦ ⟨k i % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩
  have h := hC k' t ht v hv hvR
  rw [nahmSaddleRemainder_mod D hζ.pow_eq_one, nahmSaddleSeries_mod D k hζ.pow_eq_one] at h
  have ht₀ := ht.1
  refine h.trans ?_
  gcongr
  exact single_le_sum (fun k _ ↦ hC₀ k) (Finset.mem_univ k')

/-! ### The expansion in the window -/

/-- For small `ε` the points of the window `‖v‖ ≤ ε ^ (-a)`, `a ≤ 1 / 6`, satisfy the conditions of
the expansion with `t = √ε` and `R = 8`. -/
private theorem eventually_window (D : NahmDatum ℝ ι) {a : ℝ} (ha : a ≤ 1 / 6) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v : ι → ℝ, ‖v‖ ≤ ε ^ (-a) →
      (∀ i, -(v i * √ε) ≤ -Real.log (nahmSolution D.A i) / 2) ∧ √ε * (1 + ‖v‖) ^ 3 ≤ 8 := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε ^ (1 / 3 : ℝ) < -Real.log (nahmSolution D.A i) / 2 :=
    eventually_all.2 fun i ↦ (tendsto_rpow_nhdsGT_zero (by norm_num)).eventually_lt_const (by
      have h := nahmEq_nahmSolution D.posDef
      linarith [Real.log_neg (h.pos i) (h.lt_one i)])
  filter_upwards [hev, Ioc_mem_nhdsGT one_pos] with ε hε hε₁ v hv
  have hε₀ := hε₁.1
  have hy : ‖v‖ ≤ ε ^ (-(1 / 6) : ℝ) :=
    hv.trans (Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁.2 (by linarith))
  have hy₁ : 1 ≤ ε ^ (-(1 / 6) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε₀ hε₁.2 (by norm_num)
  constructor
  · intro i
    refine le_trans ?_ (hε i).le
    calc -(v i * √ε) ≤ ‖v‖ * √ε := by
          rw [← neg_mul]
          gcongr
          exact (neg_le_abs _).trans (norm_le_pi_norm v i)
      _ ≤ ε ^ (-(1 / 6) : ℝ) * √ε := by gcongr
      _ = ε ^ (1 / 3 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε₀]
          norm_num
  · calc √ε * (1 + ‖v‖) ^ 3 ≤ √ε * (2 * ε ^ (-(1 / 6) : ℝ)) ^ 3 := by
          gcongr
          linarith
      _ = 8 * (√ε * (ε ^ (-(1 / 6) : ℝ)) ^ 3) := by ring
      _ = 8 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hε₀.le, ← Real.rpow_add hε₀]
          norm_num

/-- **The expansion in the window.** Fix `a ≤ 1 / 6` and `L`. For all sufficiently small `ε > 0`,

`‖R_k(v, √ε) - ∑_{p < L} P_{k,p}(v) √ε ^ p‖ ≤ C (√ε (1 + ‖v‖) ^ 3) ^ L`

for all `k` and all real `v` with `max |v i| ≤ ε ^ (-a)`. So for `L = 2 K` the error is at most
`C ε ^ K (1 + ‖v‖) ^ (6 K)`. -/
theorem exists_eventually_norm_nahmSaddleRemainder_sub_sum_le (D : NahmDatum ℝ ι)
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) {a : ℝ} (ha : a ≤ 1 / 6) (L : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : ι → ℕ, ∀ v : ι → ℝ, ‖v‖ ≤ ε ^ (-a) →
      ‖nahmSaddleRemainder D m ζ k (fun i ↦ v i) √ε -
        ∑ p ∈ range L, eval (fun i ↦ (v i : ℂ)) (PowerSeries.coeff p (nahmSaddleSeries D m ζ k)) *
          (√ε : ℂ) ^ p‖ ≤ C * (√ε * (1 + ‖v‖) ^ 3) ^ L := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_nahmSaddleRemainder_sub_sum_le D hζ hm L 8
  refine ⟨C, hC₀, ?_⟩
  filter_upwards [eventually_window D ha, Ioc_mem_nhdsGT one_pos] with ε hwin hε k v hv
  obtain ⟨h₁, h₂⟩ := hwin v hv
  have hnorm : ‖fun i ↦ (v i : ℂ)‖ = ‖v‖ := by simp [Pi.norm_def]
  have h := hC k √ε ⟨Real.sqrt_pos.2 hε.1, Real.sqrt_le_one.2 hε.2⟩ (fun i ↦ (v i : ℂ))
    (by simpa using h₁) (by rwa [hnorm])
  rwa [hnorm] at h

/-- The factor `(1 + ‖v‖) ^ (3 L)` in the error is bounded by the values of a polynomial. -/
private theorem pow_le_norm_eval (v : ι → ℝ) (L : ℕ) :
    ((1 + ‖v‖) ^ 3) ^ L ≤ (2 ^ 3) ^ L *
      ‖eval (fun i ↦ (v i : ℂ)) (((1 + ∑ i, X i ^ 2) ^ 3) ^ L : MvPolynomial ι ℂ)‖ := by
  have hv : 1 + ‖v‖ ≤ 2 * (1 + ∑ i, v i ^ 2) := by
    have h : ‖v‖ ≤ 1 + ∑ i, v i ^ 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      have hi := single_le_sum (f := fun i ↦ v i ^ 2) (fun i _ ↦ sq_nonneg _) (mem_univ i)
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (v i), sq_nonneg (|v i| - 1)]
    linarith [show 0 ≤ ∑ i, v i ^ 2 by positivity]
  have heval : eval (fun i ↦ (v i : ℂ)) (((1 + ∑ i, X i ^ 2) ^ 3) ^ L : MvPolynomial ι ℂ) =
      ((((1 + ∑ i, v i ^ 2) ^ 3) ^ L : ℝ) : ℂ) := by
    simp
  rw [heval, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_pow, ← mul_pow]
  gcongr

/-- **The errors of the expansion summed over the window.** Let `M` be positive definite, and fix
`a ≤ 1 / 6` and `L`. For all sufficiently small `ε > 0` and for every translate `b + √ε ℤ^ι`, the
sum of the norms of the errors

`R_k(v, √ε) - ∑_{p < L} P_{k,p}(v) √ε ^ p`

times the Gaussian `exp (-vᵀMv / 2)`, over any set of lattice points `v = b + √ε z` in the window
`max |v i| ≤ ε ^ (-a)`, times the covolume `√ε ^ N`, is at most `C √ε ^ L`. The residue class `k`
may depend on the lattice point. The application to Nahm sums takes for `M` the Hessian
`TauCeti.nahmHessian` divided by `m`. -/
theorem exists_eventually_tsum_norm_nahmSaddleRemainder_sub_sum_le (D : NahmDatum ℝ ι)
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) {M : Matrix ι ι ℝ} (hM : M.PosDef) {a : ℝ}
    (ha : a ≤ 1 / 6) (L : ℕ) :
    ∃ C, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (k : (ι → ℤ) → ι → ℕ) (b : ι → ℝ) (v : (ι → ℤ) → ι → ℝ),
      (∀ z i, v z i = b i + √ε * z i) → ∀ S : Set (ι → ℤ), (∀ z ∈ S, ‖v z‖ ≤ ε ^ (-a)) →
        Summable (fun z : S ↦ ‖nahmSaddleRemainder D m ζ (k z) (fun i ↦ v z i) √ε -
          ∑ p ∈ range L, eval (fun i ↦ (v z i : ℂ))
            (PowerSeries.coeff p (nahmSaddleSeries D m ζ (k z))) * (√ε : ℂ) ^ p‖ *
              Real.exp (-(v z ⬝ᵥ M *ᵥ v z) / 2)) ∧
        √ε ^ Fintype.card ι * ∑' z : S, ‖nahmSaddleRemainder D m ζ (k z) (fun i ↦ v z i) √ε -
          ∑ p ∈ range L, eval (fun i ↦ (v z i : ℂ))
            (PowerSeries.coeff p (nahmSaddleSeries D m ζ (k z))) * (√ε : ℂ) ^ p‖ *
              Real.exp (-(v z ⬝ᵥ M *ᵥ v z) / 2) ≤ C * √ε ^ L := by
  obtain ⟨C, hC₀, hC⟩ := exists_eventually_norm_nahmSaddleRemainder_sub_sum_le D hζ hm ha L
  set P : MvPolynomial ι ℂ := ((1 + ∑ i, X i ^ 2) ^ 3) ^ L
  obtain ⟨C', hC'⟩ := hM.exists_mul_tsum_norm_eval_mul_cexp_le P
  refine ⟨C * (2 ^ 3) ^ L * C', ?_⟩
  filter_upwards [hC, Ioc_mem_nhdsGT one_pos] with ε hC hε k b v hv S hS
  have hs₀ : 0 < √ε := Real.sqrt_pos.2 hε.1
  have hsum := hM.summable_norm_eval_mul_cexp P hs₀.ne' b
  have hle := hC' √ε ⟨hs₀, Real.sqrt_le_one.2 hε.2⟩ b
  simp only [← hv] at hsum hle
  set g : (ι → ℤ) → ℝ := fun z ↦ ‖eval (fun i ↦ (v z i : ℂ)) P *
    Complex.exp (-((v z ⬝ᵥ M *ᵥ v z : ℝ) : ℂ) / 2)‖
  have hg (z : ι → ℤ) : g z =
      ‖eval (fun i ↦ (v z i : ℂ)) P‖ * Real.exp (-(v z ⬝ᵥ M *ᵥ v z) / 2) := by
    simp only [g]
    rw [norm_mul, ← Complex.norm_exp_ofReal]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
  have hterm (z : S) := (mul_le_mul_of_nonneg_right (hC (k z) (v z) (hS z z.property))
    (Real.exp_pos (-(v z ⬝ᵥ M *ᵥ v z) / 2)).le).trans (c := C * (2 ^ 3) ^ L * √ε ^ L * g z) (by
      rw [hg, mul_pow √ε]
      calc _ = C * √ε ^ L * Real.exp (-(v z ⬝ᵥ M *ᵥ v z) / 2) * ((1 + ‖v z‖) ^ 3) ^ L := by ring
        _ ≤ C * √ε ^ L * Real.exp (-(v z ⬝ᵥ M *ᵥ v z) / 2) *
            ((2 ^ 3) ^ L * ‖eval (fun i ↦ (v z i : ℂ)) P‖) :=
          mul_le_mul_of_nonneg_left (pow_le_norm_eval (v z) L) (by positivity)
        _ = _ := by ring)
  have hsum' := hsum.mul_left (C * (2 ^ 3) ^ L * √ε ^ L)
  have hS' := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm
    (hsum'.comp_injective Subtype.val_injective)
  refine ⟨hS', ?_⟩
  calc _ ≤ √ε ^ Fintype.card ι * ∑' z, C * (2 ^ 3) ^ L * √ε ^ L * g z := by
        gcongr
        exact Summable.tsum_le_tsum_of_inj _ Subtype.val_injective (fun z _ ↦ by positivity) hterm
          hS' hsum'
    _ = C * (2 ^ 3) ^ L * √ε ^ L * (√ε ^ Fintype.card ι * ∑' z, g z) := by
        rw [tsum_mul_left]
        ring
    _ ≤ C * (2 ^ 3) ^ L * √ε ^ L * C' := by gcongr
    _ = _ := by ring

end TauCeti
