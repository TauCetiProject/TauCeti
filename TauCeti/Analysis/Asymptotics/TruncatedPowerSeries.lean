/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Polynomial.L1Norm
import TauCeti.RingTheory.PowerSeries.Exp.Trunc
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Finite-order power-series expansions along a filter

Let `w` tend to `0` along a filter `l`. A function `F` has the expansion `P : PowerSeries 𝕜` to
order `N` along `w` when `F - (trunc N P).eval ∘ w = O(w ^ N)`. Such expansions are needed when
a function is only known to finitely many orders, so that `Asymptotics.HasAsymptoticExpansion`
with the scale `wⁿ` does not apply. This file shows that they are compatible with polynomials,
sums and products, and that finite power expansions at `0` are unique: a polynomial with vector
coefficients that is `O(hᵐ)` as `h → 0` has no terms of degree below `m`.

## Main results

* `Polynomial.isBigO_eval_of_X_pow_dvd`: if `X ^ N ∣ p`, then `p.eval ∘ w = O(w ^ N)`, for
  coefficients in any seminormed ring.
* `Polynomial.X_pow_dvd_of_isBigO_eval`: the converse at `0`, for coefficients in a nontrivially
  normed field and any nontrivial filter `l ≤ 𝓝[≠] 0`.
* `Polynomial.isBigO_eval_algebraMap_of_X_pow_dvd`: if `X ^ n ∣ P` with coefficients in a normed
  algebra over `𝕂`, then `P.eval (algebraMap 𝕂 𝔸 t) = O(t ^ n)` as `t → 0`.
* `Polynomial.isBigO_eval_pow_of_coeff_eq_zero`: if `p` has zero coefficients below degree `N`,
  then `p.eval ∘ w = O(w ^ N)`.
* `Filter.Tendsto.isBigO_mul_add_mul_sq_add_mul_cube`: if `w → 0`, then
  `c₁ w + c₂ w² + c₃ w³ = O(w)`.
* `Polynomial.isBigO_eval_sub_eval_trunc_coe`: a polynomial has itself as expansion to every
  order.
* `PowerSeries.isBigO_add_sub_eval_trunc_add`, `PowerSeries.isBigO_sum_sub_eval_trunc_sum`,
  `PowerSeries.isBigO_eval_trunc_mul_eval_trunc_sub`, `PowerSeries.isBigO_mul_sub_eval_trunc_mul`:
  expansions add and multiply.
* `PowerSeries.isBigO_eval_trunc_one`, `PowerSeries.isBigO_one_of_isBigO_sub_eval_trunc`: a
  truncation or function with an expansion is bounded.
* `PowerSeries.isBigO_sub_eval_trunc_mk_of_isBigO_sub_sum_inv_pow`: an expansion
  `F = ∑_{q < K} f_q x^{-q} + O(x^{-K})` in inverse powers of `x` is an expansion along `w = x⁻¹`.
* `PowerSeries.exists_norm_cexp_sub_eval_trunc_subst_exp_le`: if `y` has the expansion `g` to order
  `N` and `g` has no constant term, then `exp y` has the expansion `exp g` to order `N`, with a
  constant that depends on `g` only through a bound for its coefficients.
* `TauCeti.eq_zero_of_isBigO_sum_pow_smul`: if `l` is nontrivial and `l ≤ 𝓝[≠] 0`, a
  polynomial `∑_{k < m} hᵏ bₖ` that is `O(hᵐ)` along `l` has zero coefficients.
* `TauCeti.isBigO_one_add_mul_cpow_sub_eval_trunc`: `(1 + j w)^c` has the binomial series
  `∑ C(c, m) jᵐ Xᵐ` as expansion to every order along `w → 0`.
-/

public section

open Filter Finset Asymptotics
open scoped Polynomial Topology

variable {α 𝕜 : Type*} [NormedField 𝕜] {l : Filter α} {w : α → 𝕜}

namespace Polynomial

/-- If `X ^ N` divides `p` and `v → 0`, then `p (v) = O(v ^ N)`. The coefficient ring is any
seminormed ring, not necessarily commutative. -/
theorem isBigO_eval_of_X_pow_dvd {R : Type*} [SeminormedRing R] {v : α → R}
    (hv : Tendsto v l (𝓝 0)) {N : ℕ} {p : R[X]} (hp : X ^ N ∣ p) :
    (fun i ↦ p.eval (v i)) =O[l] fun i ↦ v i ^ N := by
  obtain ⟨q, rfl⟩ := hp
  have hq : (fun i ↦ q.eval (v i)) =O[l] fun _ ↦ (1 : ℝ) :=
    ((q.continuous.tendsto 0).comp hv).isBigO_one ℝ
  have hvN : (fun i ↦ v i ^ N) =O[l] fun i ↦ ‖v i ^ N‖ := isBigO_norm_right.2 (isBigO_refl _ _)
  refine isBigO_norm_right.1 ((hq.mul hvN).congr (fun i ↦ ?_) fun i ↦ one_mul _)
  rw [(commute_X_pow q N).eq, eval_mul_X_pow]

/-- If `X ^ n` divides a polynomial `P` with coefficients in a normed algebra `𝔸` over a normed
field `𝕂`, then `t ↦ P.eval (algebraMap 𝕂 𝔸 t)` is `O(t ^ n)` as `t → 0`. -/
theorem isBigO_eval_algebraMap_of_X_pow_dvd {𝕂 𝔸 : Type*} [NormedField 𝕂] [SeminormedRing 𝔸]
    [NormedAlgebra 𝕂 𝔸] {n : ℕ} {P : 𝔸[X]} (h : X ^ n ∣ P) :
    (fun t : 𝕂 ↦ P.eval (algebraMap 𝕂 𝔸 t)) =O[𝓝 0] fun t ↦ t ^ n :=
  (isBigO_eval_of_X_pow_dvd ((continuous_algebraMap 𝕂 𝔸).tendsto' 0 0 (map_zero _)) h).trans
    (isBigO_of_le' (c := ‖(1 : 𝔸)‖) _ fun t ↦ by rw [← map_pow, norm_algebraMap, mul_comm])

/-- A polynomial whose coefficients below degree `N` vanish is `O(w ^ N)` when evaluated at
`w → 0`. -/
theorem isBigO_eval_pow_of_coeff_eq_zero (p : 𝕜[X]) {N : ℕ} (hw : Tendsto w l (𝓝 0))
    (h : ∀ k < N, p.coeff k = 0) :
    (fun i ↦ p.eval (w i)) =O[l] fun i ↦ w i ^ N :=
  isBigO_eval_of_X_pow_dvd hw (X_pow_dvd_iff.mpr h)

/-- A polynomial has itself as expansion to every order. -/
theorem isBigO_eval_sub_eval_trunc_coe (hw : Tendsto w l (𝓝 0)) (N : ℕ) (p : 𝕜[X]) :
    (fun i ↦ p.eval (w i) - (PowerSeries.trunc N (p : PowerSeries 𝕜)).eval (w i)) =O[l]
      fun i ↦ w i ^ N := by
  refine ((p - PowerSeries.trunc N (p : PowerSeries 𝕜)).isBigO_eval_pow_of_coeff_eq_zero hw
    fun d hd ↦ ?_).congr_left fun i ↦ by simp
  simp [PowerSeries.coeff_trunc, hd]

end Polynomial

/-- A cubic polynomial without constant term is `O(w)` when evaluated at `w → 0`. -/
theorem Filter.Tendsto.isBigO_mul_add_mul_sq_add_mul_cube {R : Type*} [SeminormedCommRing R]
    {w : α → R} (hw : Tendsto w l (𝓝 0)) (c₁ c₂ c₃ : R) :
    (fun i ↦ c₁ * w i + c₂ * w i ^ 2 + c₃ * w i ^ 3) =O[l] w := by
  have hp : (.X : R[X]) ^ 1 ∣ .C c₁ * .X + .C c₂ * .X ^ 2 + .C c₃ * .X ^ 3 :=
    ⟨.C c₁ + .C c₂ * .X + .C c₃ * .X ^ 2, by ring⟩
  simpa using Polynomial.isBigO_eval_of_X_pow_dvd hw hp

namespace PowerSeries

variable {N : ℕ} {F G : α → 𝕜} {P Q : PowerSeries 𝕜}

/-- If `F` and `G` have the expansions `P` and `Q` to order `N` along `w`, then `F + G` has the
expansion `P + Q`. -/
theorem isBigO_add_sub_eval_trunc_add
    (hF : (fun i ↦ F i - (trunc N P).eval (w i)) =O[l] fun i ↦ w i ^ N)
    (hG : (fun i ↦ G i - (trunc N Q).eval (w i)) =O[l] fun i ↦ w i ^ N) :
    (fun i ↦ F i + G i - (trunc N (P + Q)).eval (w i)) =O[l] fun i ↦ w i ^ N :=
  (hF.add hG).congr_left fun i ↦ by simp only [map_add, Polynomial.eval_add]; ring

/-- If each `F k` has the expansion `P k` to order `N` along `w`, then `∑ k ∈ s, F k` has the
expansion `∑ k ∈ s, P k`. -/
theorem isBigO_sum_sub_eval_trunc_sum {κ : Type*} (s : Finset κ) {F : κ → α → 𝕜}
    {P : κ → PowerSeries 𝕜}
    (h : ∀ k ∈ s, (fun i ↦ F k i - (trunc N (P k)).eval (w i)) =O[l] fun i ↦ w i ^ N) :
    (fun i ↦ ∑ k ∈ s, F k i - (trunc N (∑ k ∈ s, P k)).eval (w i)) =O[l] fun i ↦ w i ^ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero (fun i ↦ w i ^ N) l
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact isBigO_add_sub_eval_trunc_add (h k (mem_insert_self k s))
      (ih fun k' hk' ↦ h k' (mem_insert_of_mem hk'))

/-- The `N`-th truncation `(trunc N P).eval (w x)` is `O(1)` when `w → 0`. -/
theorem isBigO_eval_trunc_one (P : 𝕜⟦X⟧) (N : ℕ) (hw : Tendsto w l (𝓝 0)) :
    (fun i ↦ (trunc N P).eval (w i)) =O[l] fun _ ↦ (1 : 𝕜) :=
  (((trunc N P).continuous.tendsto 0).comp hw).isBigO_one 𝕜

/-- A function with an expansion along `w → 0` is bounded. -/
theorem isBigO_one_of_isBigO_sub_eval_trunc (hw : Tendsto w l (𝓝 0))
    (hF : (fun i ↦ F i - (trunc N P).eval (w i)) =O[l] fun i ↦ w i ^ N) :
    F =O[l] fun _ ↦ (1 : 𝕜) := by
  have hpow : (fun i ↦ w i ^ N) =O[l] fun _ ↦ (1 : 𝕜) :=
    (((continuous_pow N).tendsto 0).comp hw).isBigO_one 𝕜
  exact ((hF.trans hpow).add (P.isBigO_eval_trunc_one N hw)).congr_left fun i ↦ by simp

/-- An expansion `F = ∑_{q < K} f_q x^{-q} + O(x^{-K})` in inverse powers of `x`, in the component
form used by `Asymptotics.HasAsymptoticExpansion` with the scale `fun q i ↦ (x i ^ q)⁻¹`, is an
expansion `F - (trunc K (mk fs)).eval x⁻¹ = O(x⁻¹ ^ K)` to order `K` along `x⁻¹`. -/
theorem isBigO_sub_eval_trunc_mk_of_isBigO_sub_sum_inv_pow {x : α → 𝕜} {fs : ℕ → 𝕜} {K : ℕ}
    (hF : (fun i ↦ F i - ∑ q ∈ range K, (x i ^ q)⁻¹ • fs q) =O[l] fun i ↦ (x i ^ K)⁻¹) :
    (fun i ↦ F i - (trunc K (mk fs)).eval (x i)⁻¹) =O[l] fun i ↦ (x i)⁻¹ ^ K :=
  (hF.congr_left fun i ↦ by simp [eval_trunc, mul_comm]).congr_right
    fun i ↦ (inv_pow _ _).symm

/-- Multiplying two `N`-th truncations agrees with the `N`-th truncation of the product up to
`O(w ^ N)` when `w → 0`. -/
theorem isBigO_eval_trunc_mul_eval_trunc_sub (P Q : 𝕜⟦X⟧) (N : ℕ) (hw : Tendsto w l (𝓝 0)) :
    (fun i ↦ (trunc N P).eval (w i) * (trunc N Q).eval (w i) -
      (trunc N (P * Q)).eval (w i)) =O[l] fun i ↦ w i ^ N := by
  -- the product of the truncations agrees with the truncated product below degree `N`
  have hdvd : Polynomial.X ^ N ∣ trunc N P * trunc N Q - trunc N (P * Q) := by
    refine Polynomial.X_pow_dvd_iff.2 fun d hd ↦ ?_
    rw [Polynomial.coeff_sub, ← trunc_trunc_mul_trunc, coeff_trunc, ← Polynomial.coe_mul,
      Polynomial.coeff_coe]
    simp [hd]
  refine (Polynomial.isBigO_eval_of_X_pow_dvd hw hdvd).congr_left fun i ↦ ?_
  simp [Polynomial.eval_sub, Polynomial.eval_mul]

/-- If `F` and `G` have the expansions `P` and `Q` to order `N` along `w → 0`, then `F * G` has
the expansion `P * Q`. -/
theorem isBigO_mul_sub_eval_trunc_mul (hw : Tendsto w l (𝓝 0))
    (hF : (fun i ↦ F i - (trunc N P).eval (w i)) =O[l] fun i ↦ w i ^ N)
    (hG : (fun i ↦ G i - (trunc N Q).eval (w i)) =O[l] fun i ↦ w i ^ N) :
    (fun i ↦ F i * G i - (trunc N (P * Q)).eval (w i)) =O[l] fun i ↦ w i ^ N := by
  have h1 := (hF.mul (isBigO_one_of_isBigO_sub_eval_trunc hw hG)).congr_right fun i ↦ mul_one _
  have h2 := ((P.isBigO_eval_trunc_one N hw).mul hG).congr_right fun i ↦ one_mul _
  refine ((h1.add h2).add (isBigO_eval_trunc_mul_eval_trunc_sub P Q N hw)).congr_left fun i ↦ ?_
  ring

/-! ### Exponentials

The constants in this section do not depend on the power series, only on a bound for its
coefficients. This is needed if the coefficients vary, for instance as polynomials in further
variables. -/

section Exp

/-- The terms of degree at least `N` in the composition of the truncations of `exp` and `g`. -/
private theorem norm_eval_trunc_exp_comp_trunc_sub_le {g : ℂ⟦X⟧} (hg : constantCoeff g = 0) {N : ℕ}
    {M R : ℝ} (hM : ∀ p < N, ‖coeff p g‖ ≤ M) {x : ℂ} (hx : ‖x‖ ≤ R) (hR : 1 ≤ R) :
    ‖((trunc N (exp ℂ)).comp (trunc N g)).eval x - (trunc N ((exp ℂ).subst g)).eval x‖ ≤
      (trunc N (exp ℂ)).l1Norm * max 1 (N * M) ^ N * ‖x‖ ^ N * R ^ (N * N) := by
  have hdeg (f : ℂ⟦X⟧) : (trunc N f).natDegree ≤ N :=
    Polynomial.natDegree_le_of_degree_le (degree_trunc_lt f N).le
  set Q := (trunc N (exp ℂ)).comp (trunc N g)
  set D := Q - trunc N ((exp ℂ).subst g)
  have hD (d : ℕ) : D.coeff d = if d < N then 0 else Q.coeff d := by
    rw [Polynomial.coeff_sub, coeff_trunc]
    split_ifs with h
    · rw [coeff_trunc_comp_trunc _ hg h h, sub_self]
    · rw [sub_zero]
  have hsupp : D.support ⊆ Q.support := fun d hd ↦ by
    rw [Polynomial.mem_support_iff, hD] at hd
    exact Polynomial.mem_support_iff.2 fun h ↦ hd (by simp [h])
  have hl1 : D.l1Norm ≤ (trunc N (exp ℂ)).l1Norm * max 1 (N * M) ^ N := by
    calc _ ≤ Q.l1Norm := by
          rw [D.l1Norm_eq_sum_of_support_subset hsupp, Q.l1Norm_eq_sum_support]
          refine sum_le_sum fun d _ ↦ ?_
          rw [hD]
          split_ifs <;> simp
      _ ≤ _ := (Polynomial.l1Norm_comp_le _ _).trans <| by
          gcongr
          · exact Polynomial.l1Norm_nonneg _
          · exact (pow_le_pow_right₀ (le_max_left _ _) (hdeg _)).trans
              (pow_le_pow_left₀ (by positivity) (max_le_max_left _ (l1Norm_trunc_le hM)) _)
  have hDdeg : D.natDegree ≤ N * N :=
    (Polynomial.natDegree_le_natDegree (Polynomial.degree_mono hsupp)).trans
      (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul (hdeg _) (hdeg _)))
  have hdvd : Polynomial.X ^ N ∣ D :=
    Polynomial.X_pow_dvd_iff.2 fun d hd ↦ by rw [hD, ite_eq_left hd]
  rw [← Polynomial.eval_sub]
  refine (Polynomial.norm_eval_le_l1Norm_mul_pow_of_X_pow_dvd hdvd x).trans ?_
  gcongr
  · exact mul_nonneg (D.l1Norm_nonneg.trans hl1) (by positivity)
  · exact (pow_le_pow_left₀ (by positivity) (max_le hR hx) _).trans (pow_le_pow_right₀ hR hDdeg)

/-- **Exponentials of finite expansions, uniformly in the coefficients.** Fix `N`, `M` and `R`. Let
`g` be a power series without constant term whose coefficients below degree `N` are at most `M` in
norm. If `‖x‖ ≤ R` and `y` agrees with the truncation of `g` below degree `N` at `x` up to
`M ‖x‖ ^ N`, then `exp y` agrees with the truncation of the formal exponential of `g` up to
`C ‖x‖ ^ N`. The constant `C` depends only on `N`, `M` and `R`. -/
theorem exists_norm_cexp_sub_eval_trunc_subst_exp_le (N : ℕ) (M R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ g : ℂ⟦X⟧, constantCoeff g = 0 → (∀ p < N, ‖coeff p g‖ ≤ M) →
      ∀ x y : ℂ, ‖x‖ ≤ R → ‖y - (trunc N g).eval x‖ ≤ M * ‖x‖ ^ N →
        ‖Complex.exp y - (trunc N ((exp ℂ).subst g)).eval x‖ ≤ C * ‖x‖ ^ N := by
  wlog hR : 1 ≤ R generalizing R
  · obtain ⟨C, hC₀, hC⟩ := this 1 le_rfl
    exact ⟨C, hC₀, fun g hg hM x y hx ↦ hC g hg hM x y (hx.trans (not_le.1 hR).le)⟩
  wlog hM₀ : 0 ≤ M generalizing M
  · obtain ⟨C, hC₀, hC⟩ := this |M| (abs_nonneg M)
    exact ⟨C, hC₀, fun g hg hM x y hx hy ↦ hC g hg (fun p hp ↦ (hM p hp).trans (le_abs_self M)) x y
      hx (hy.trans (by gcongr; exact le_abs_self M))⟩
  have hE := (trunc N (exp ℂ)).l1Norm_nonneg
  set b : ℝ := N * M * R ^ N
  refine ⟨Real.exp (b * R) * (M * Real.exp (M * R ^ N)) + b ^ N * Real.exp (b * R) +
    (trunc N (exp ℂ)).l1Norm * max 1 (N * M) ^ N * R ^ (N * N), by positivity,
    fun g hg hM x y hx hy ↦ ?_⟩
  set s := (trunc N g).eval x
  have hs : ‖s‖ ≤ b * ‖x‖ := by
    refine (Polynomial.norm_eval_le_l1Norm_mul_pow_of_X_pow_dvd (N := 1)
      (Polynomial.X_pow_dvd_iff.2 fun d hd ↦ ?_) x).trans ?_
    · obtain rfl : d = 0 := by omega
      simp [coeff_trunc, hg]
    · rw [pow_one, mul_right_comm]
      simp only [b]
      gcongr
      · exact l1Norm_trunc_le hM
      · exact (pow_le_pow_left₀ (by positivity) (max_le hR hx) _).trans
          (pow_le_pow_right₀ hR (Polynomial.natDegree_le_of_degree_le (degree_trunc_lt g N).le))
  have hsR : ‖s‖ ≤ b * R := hs.trans (by gcongr)
  have h₁ : ‖Complex.exp y - Complex.exp s‖ ≤
      Real.exp (b * R) * (M * Real.exp (M * R ^ N)) * ‖x‖ ^ N := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (y - s) 1
    simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one] at h
    rw [show Complex.exp y - Complex.exp s = Complex.exp s * (Complex.exp (y - s) - 1) by
      rw [mul_sub, ← Complex.exp_add]; ring_nf, norm_mul]
    calc _ ≤ Real.exp (b * R) * (M * ‖x‖ ^ N * Real.exp (M * R ^ N)) := by
          gcongr
          · exact (Complex.norm_exp_le_exp_norm s).trans (Real.exp_le_exp.2 hsR)
          · refine h.trans ?_
            gcongr
            exact hy.trans (by gcongr)
      _ = _ := by ring
  have h₂ : ‖Complex.exp s - ((trunc N (exp ℂ)).comp (trunc N g)).eval x‖ ≤
      b ^ N * Real.exp (b * R) * ‖x‖ ^ N := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp s N
    rw [Polynomial.eval_comp, TauCeti.eval_trunc_exp]
    refine h.trans ?_
    rw [mul_right_comm, ← mul_pow]
    gcongr
  have h₃ := norm_eval_trunc_exp_comp_trunc_sub_le hg hM hx hR
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_)
  ring

end Exp

end PowerSeries

namespace TauCeti

/-- The binomial expansion `(1 + j w)^c = ∑_{m < K} C(c, m) jᵐ wᵐ + O(w^K)` along `w → 0`: the
function `(1 + j w)^c` has the binomial series `∑ C(c, m) jᵐ Xᵐ` as expansion to order `K`. -/
theorem isBigO_one_add_mul_cpow_sub_eval_trunc {w : α → ℂ} (hw : Tendsto w l (𝓝 0)) (j c : ℂ)
    (K : ℕ) :
    (fun i ↦ (1 + j * w i) ^ c -
      (PowerSeries.trunc K (PowerSeries.mk fun m ↦ Ring.choose c m * j ^ m)).eval (w i)) =O[l]
      fun i ↦ w i ^ K := by
  have hjw : Tendsto (fun i ↦ j * w i) l (𝓝 0) := by simpa using hw.const_mul j
  have hscale : (fun i ↦ (j * w i) ^ K) =O[l] fun i ↦ w i ^ K :=
    ((isBigO_refl _ _).const_mul_left (j ^ K)).congr_left fun i ↦ (mul_pow _ _ _).symm
  refine (((isBigO_one_add_cpow_sub_sum c K).comp_tendsto hjw).trans hscale).congr_left
    fun i ↦ ?_
  simp only [Function.comp_apply, PowerSeries.eval_trunc, PowerSeries.coeff_mk, sub_right_inj]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- **Uniqueness of finite power expansions.** If the polynomial `∑_{k < m} hᵏ bₖ` is `O(hᵐ)` as
`h → 0` along a nontrivial filter of nonzero scalars, such as `𝓝[≠] 0` or, over `ℝ`, `𝓝[>] 0`,
then all its coefficients vanish. -/
theorem eq_zero_of_isBigO_sum_pow_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter 𝕜} [l.NeBot]
    (hl : l ≤ 𝓝[≠] 0) {m : ℕ} {b : ℕ → E}
    (hb : (fun h : 𝕜 ↦ ∑ k ∈ range m, h ^ k • b k) =O[l] fun h ↦ h ^ m) :
    ∀ k < m, b k = 0 := by
  induction m generalizing b with
  | zero => exact fun k hk ↦ absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    -- The constant coefficient is the value at `0` of a continuous function tending to `0`.
    have hb0 : b 0 = 0 := by
      have hcont : Continuous fun h : 𝕜 ↦ ∑ k ∈ range (m + 1), h ^ k • b k := by fun_prop
      have hpow : Tendsto (fun h : 𝕜 ↦ h ^ (m + 1)) l (𝓝 0) := by
        simpa using
          ((continuous_pow (m + 1)).tendsto (0 : 𝕜)).mono_left (hl.trans nhdsWithin_le_nhds)
      have := tendsto_nhds_unique ((hcont.tendsto 0).mono_left (hl.trans nhdsWithin_le_nhds))
        (hb.trans_tendsto hpow)
      simpa [sum_range_succ'] using this
    -- Dividing by `h` lowers the order of the remaining coefficients by one.
    have hshift (h : 𝕜) :
        ∑ k ∈ range (m + 1), h ^ k • b k = h • ∑ k ∈ range m, h ^ k • b (k + 1) := by
      simp [sum_range_succ', hb0, smul_sum, pow_succ', mul_smul]
    have htail : (fun h : 𝕜 ↦ ∑ k ∈ range m, h ^ k • b (k + 1)) =O[l] fun h ↦ h ^ m := by
      refine ((isBigO_refl (fun h : 𝕜 ↦ h⁻¹) l).smul hb).congr' ?_ ?_ <;>
        filter_upwards [hl self_mem_nhdsWithin] with h (hh : h ≠ 0)
      · rw [hshift, smul_smul, inv_mul_cancel₀ hh, one_smul]
      · rw [smul_eq_mul, pow_succ', ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
    rintro (_ | k) hk
    · exact hb0
    · exact ih htail k (Nat.succ_lt_succ_iff.1 hk)

end TauCeti

/-- Converse of `Polynomial.isBigO_eval_of_X_pow_dvd` at `0`: if `p (h) = O(h ^ N)` as `h → 0` along
a nontrivial filter of nonzero scalars, such as `𝓝[≠] 0` or, over `ℝ`, `𝓝[>] 0`, then `X ^ N`
divides `p`. -/
theorem Polynomial.X_pow_dvd_of_isBigO_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] {l : Filter 𝕜}
    [l.NeBot] (hl : l ≤ 𝓝[≠] 0) {N : ℕ} {p : 𝕜[X]}
    (hp : (fun h ↦ p.eval h) =O[l] fun h ↦ h ^ N) : X ^ N ∣ p := by
  refine X_pow_dvd_iff.2 (TauCeti.eq_zero_of_isBigO_sum_pow_smul hl ?_)
  have hw : Tendsto (fun h : 𝕜 ↦ h) l (𝓝 0) := hl.trans nhdsWithin_le_nhds
  refine (hp.sub (isBigO_eval_sub_eval_trunc_coe hw N p)).congr_left fun h ↦ ?_
  rw [sub_sub_cancel, PowerSeries.eval_trunc]
  exact sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_coe, smul_eq_mul, mul_comm]
