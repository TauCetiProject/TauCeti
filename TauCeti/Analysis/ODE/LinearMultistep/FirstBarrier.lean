/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.Order
public import TauCeti.Analysis.ODE.LinearMultistep.ZeroStability
import TauCeti.Algebra.Polynomial.Homogenize.Substitution
import TauCeti.Algebra.Polynomial.RealClosed.Complex
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Artanh.Series

/-!
# Dahlquist's first barrier

A linear `k`-step method with `α_k ≠ 0` that satisfies the root condition has order at most `k + 2`,
and at most `k + 1` if `k` is odd.

Put `ζ = (1 + z) / (1 - z)`, so that `log ζ = 2 artanh z`. The transforms `r(z) = (1 - z)^k ρ(ζ)`
and `s(z) = (1 - z)^k σ(ζ)` are polynomials of degree at most `k`, and order `p` means that
`r(z) - 2 artanh(z) s(z) = O(z^(p+1))`. By the root condition `0` is a simple root of `r` and no
root of `r` has positive real part, so all nonzero coefficients of `r` have the same sign. The even
power series `z / artanh z` has the constant coefficient `1`, and by Kaluza's lemma its other even
coefficients are negative. Hence for every even `n > k` the coefficient of `z^n` in
`(z / artanh z) (r(z) / z)` is not `0`. But this series agrees with `2 s(z)` in all degrees below
`p`, and `s` has degree at most `k`, so `p ≤ n`.

## Main results

* `TauCeti.LinearMultistepMethod.OrderConditions.le_of_rootCondition`: under the same hypotheses the
  order is at most `n` for every even `n > k`. For this it is enough that the roots of `ρ` lie in
  the closed unit disc and that `1` is a simple one
  (`TauCeti.LinearMultistepMethod.OrderConditions.le_of_forall_norm_le_one`).
* `TauCeti.LinearMultistepMethod.not_orderConditions_of_rootCondition`: **Dahlquist's first
  barrier**.

## References

* G. Dahlquist, *Convergence and stability in the numerical integration of ordinary differential
  equations*, Math. Scand. 4 (1956), 33–53.
* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 3.5, Lemma 3 and Theorem 12.
-/

public section

open Asymptotics Filter Finset Matrix Polynomial Topology
open scoped PowerSeries

namespace TauCeti

namespace LinearMultistepMethod

variable {k : ℕ} {m : LinearMultistepMethod k}

/-! ### The transform to the half-plane -/

-- The matrix of the Möbius transformation `z ↦ (1 + z) / (1 - z)`.
private def cayley : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]

-- Order `p`, along the exponential function with step `h ≥ 0`.
private theorem OrderConditions.isBigO_rho_exp_sub {p : ℕ} (h : m.OrderConditions p) :
    (fun x : ℝ ↦ m.rho.eval (Real.exp x) - x * m.sigma.eval (Real.exp x)) =O[𝓝[≥] 0]
      fun x ↦ x ^ (p + 1) := by
  obtain ⟨C, hC⟩ := (hasOrder_iff m).1 h.hasOrder Real.exp Real.contDiff_exp 0 k
  refine IsBigO.of_bound C ?_
  filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ)] with x hx
  have hk : 0 + k * x ≤ k := by nlinarith [hx.1, hx.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have := hC 0 x le_rfl hx.1 hk
  simp only [Real.deriv_exp, zero_add, Real.exp_natCast_mul] at this
  rwa [rho_eval, sigma_eval, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hx.1 _)]

-- Order `p` for the transforms, as `z → 0` from the right.
private theorem OrderConditions.isBigO_homogSubst_sub {p : ℕ} (h : m.OrderConditions p) :
    (fun z : ℝ ↦ (m.rho.homogSubst k cayley).eval z -
      2 * Real.artanh z * (m.sigma.homogSubst k cayley).eval z) =O[𝓝[>] 0]
        fun z ↦ z ^ (p + 1) := by
  have hart : (fun z : ℝ ↦ 2 * Real.artanh z) =O[𝓝[>] 0] fun z ↦ z := by
    have := (Real.isBigO_artanh_sub_sum_range 0).mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this.const_mul_left 2
  have hlim : Tendsto (fun z : ℝ ↦ 2 * Real.artanh z) (𝓝[>] 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hart.trans_tendsto nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with z hz
    exact mul_nonneg zero_le_two (hz.1.le.trans (Real.self_le_artanh hz.1.le hz.2))
  have hpow : (fun z : ℝ ↦ (1 - z) ^ k) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
    (((by fun_prop : Continuous fun z : ℝ ↦ (1 - z) ^ k).tendsto 0).mono_left
      nhdsWithin_le_nhds).isBigO_one ℝ
  refine (hpow.mul ((h.isBigO_rho_exp_sub.comp_tendsto hlim).trans
    (hart.pow (p + 1)))).congr' ?_ (.of_forall fun z ↦ one_mul _)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with z hz
  have hz₁ : 1 - z ≠ 0 := (sub_pos.2 hz.2).ne'
  have hexp : Real.exp (2 * Real.artanh z) = (1 + z) / (1 - z) := by
    rw [Real.artanh_eq_half_log ⟨by linarith [hz.1], hz.2.le⟩, ← mul_assoc, mul_one_div_cancel
      two_ne_zero, one_mul, Real.exp_log (div_pos (by linarith [hz.1]) (sub_pos.2 hz.2))]
  have hden : cayley 1 0 * z + cayley 1 1 = 1 - z := by simp [cayley]; ring
  have hnum : cayley 0 0 * z + cayley 0 1 = 1 + z := by simp [cayley]; ring
  rw [eval_homogSubst m.natDegree_rho_le _ (hden ▸ hz₁),
    eval_homogSubst m.natDegree_sigma_le _ (hden ▸ hz₁), hden, hnum]
  simp only [Function.comp_apply, hexp]
  ring

-- The transform of `σ` agrees with `(z / artanh z) q(z)` in all degrees below `p`, if `2 z q(z)` is
-- the transform of `ρ`.
private theorem OrderConditions.X_pow_dvd {p : ℕ} (h : m.OrderConditions p) {q : ℝ[X]}
    (hq : m.rho.homogSubst k cayley = C 2 * X * q) :
    PowerSeries.X ^ p ∣ divArtanhSeries * (q : ℝ⟦X⟧) -
      (m.sigma.homogSubst k cayley : ℝ⟦X⟧) := by
  set s := m.sigma.homogSubst k cayley
  set T := PowerSeries.trunc (p + 1) artanhSeries
  -- Replace `artanh` by its Taylor polynomial.
  have h₁ : X ^ (p + 1) ∣ C 2 * X * q - C 2 * T * s := by
    refine X_pow_dvd_of_isBigO_eval (l := 𝓝[>] (0 : ℝ)) (w := id) nhdsWithin_le_nhds
      (eventually_mem_nhdsWithin.mono fun z hz ↦ (Set.mem_Ioi.1 hz).ne').frequently ?_
    have hs : (fun z : ℝ ↦ s.eval z) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
      ((s.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    have hart := ((isBigO_artanh_sub_eval_trunc (p + 1)).mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul hs
    refine (h.isBigO_homogSubst_sub.add (hart.const_mul_left 2 |>.congr_right
      fun z ↦ mul_one _)).congr_left fun z ↦ ?_
    simp only [hq, eval_sub, eval_mul, eval_C, eval_X, id]
    ring
  have h₂ : (PowerSeries.X : ℝ⟦X⟧) ^ (p + 1) ∣ (T : ℝ⟦X⟧) - artanhSeries := by
    refine PowerSeries.X_pow_dvd_iff.2 fun j hj ↦ ?_
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hj, sub_self]
  -- Multiply by the series of `z / artanh z` and divide by `2 z`.
  have h₃ : (PowerSeries.X : ℝ⟦X⟧) ^ (p + 1) ∣
      ((C 2 * X * q - C 2 * T * s : ℝ[X]) : ℝ⟦X⟧) := by
    obtain ⟨u, hu⟩ := h₁
    exact ⟨u, by rw [hu]; simp⟩
  have h₄ := (h₃.add (h₂.mul_right (PowerSeries.C 2 * (s : ℝ⟦X⟧)))).mul_left
    (PowerSeries.C (1 / 2 : ℝ) * divArtanhSeries)
  have h₅ : PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C 2 = 1 := by
    rw [← map_mul, one_div, inv_mul_cancel₀ two_ne_zero, map_one]
  rw [pow_succ'] at h₄
  refine (mul_dvd_mul_iff_left (PowerSeries.X_ne_zero (R := ℝ))).1 (h₄.trans (dvd_of_eq ?_))
  push_cast
  linear_combination (PowerSeries.X * divArtanhSeries * (q : ℝ⟦X⟧) -
    artanhSeries * divArtanhSeries * (s : ℝ⟦X⟧)) * h₅ -
      (s : ℝ⟦X⟧) * artanhSeries_mul_divArtanhSeries

/-! ### The barrier -/

-- The transform of `ρ` is `2 z` times a polynomial of degree less than `k` that does not vanish at
-- `0` and has no root with positive real part.
private theorem exists_homogSubst_eq (hαk : m.α (Fin.last k) ≠ 0)
    (hle : ∀ z : ℂ, aeval z m.rho = 0 → ‖z‖ ≤ 1) (h₁ : m.rho.eval 1 = 0)
    (h₁' : (derivative m.rho).eval 1 ≠ 0) :
    ∃ q : ℝ[X], m.rho.homogSubst k cayley = C 2 * X * q ∧ q.natDegree < k ∧ q.eval 0 ≠ 0 ∧
      ∀ z : ℂ, aeval z q = 0 → z.re ≤ 0 := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 h₁
  have hg₀ : g ≠ 0 := by
    rintro rfl
    exact h₁' (by simp [show m.rho = 0 by simpa using hg])
  have hdeg : g.natDegree + 1 = k := by
    rw [← m.natDegree_rho_of_ne_zero hαk, hg, natDegree_mul (X_sub_C_ne_zero 1) hg₀,
      natDegree_X_sub_C, add_comm]
  have hr : m.rho.homogSubst k cayley = C 2 * X * g.homogSubst g.natDegree cayley := by
    rw [hg, show k = ((X - C 1) * g).natDegree by
      rw [← hg, m.natDegree_rho_of_ne_zero hαk], X_sub_C_mul_homogSubst]
    simp [cayley, one_add_one_eq_two]
  refine ⟨_, hr, (natDegree_homogSubst_le _ _ _).trans_lt (by lia), ?_, fun z hz ↦ ?_⟩
  · rw [eval_homogSubst le_rfl _ (by simp [cayley])]
    rw [hg] at h₁'
    simpa [cayley, derivative_mul] using h₁'
  · have hz' : aeval z (m.rho.homogSubst k cayley) = 0 := by rw [hr, map_mul, hz, mul_zero]
    by_contra! hre
    rcases eq_or_ne z 1 with rfl | hz₁
    · rw [aeval_homogSubst_of_eq_zero _ _ _ (by simp [cayley])] at hz'
      have hc : m.rho.coeff k = m.α (Fin.last k) := m.coeff_rho (Fin.last k)
      simp [cayley, hc, hαk] at hz'
    · have hz₂ : 1 - z ≠ 0 := sub_ne_zero.2 hz₁.symm
      rw [aeval_homogSubst_of_eq_mul m.natDegree_rho_le _ (y := (1 + z) / (1 - z))
        (by simp [cayley]; field_simp; ring), mul_eq_zero, or_iff_right (pow_ne_zero _ (by
          simpa [cayley, neg_add_eq_sub] using hz₂))] at hz'
      have := hle _ hz'
      rw [norm_div, div_le_one (norm_pos_iff.2 hz₂), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at this
      simp at this
      nlinarith

/-- A method with `α_k ≠ 0`, with all roots of `ρ` in the closed unit disc and with `ρ'(1) ≠ 0`, has
order at most `n` for every even `n > k`. Multiple roots of `ρ` on the unit circle other than `1`
are allowed. -/
theorem OrderConditions.le_of_forall_norm_le_one {p n : ℕ} (h : m.OrderConditions p)
    (hαk : m.α (Fin.last k) ≠ 0) (hle : ∀ z : ℂ, aeval z m.rho = 0 → ‖z‖ ≤ 1)
    (h₁ : (derivative m.rho).eval 1 ≠ 0) (hkn : k < n) (hn : Even n) : p ≤ n := by
  by_contra! hnp
  obtain ⟨q, hq, hdeg, hq₀, hre⟩ := exists_homogSubst_eq hαk hle h.rho_eval_one h₁
  -- The coefficient of `z ^ n` in `(z / artanh z) q(z)` vanishes.
  have hzero := PowerSeries.X_pow_dvd_iff.1 (h.X_pow_dvd hq) n hnp
  rw [map_sub, Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt
    ((natDegree_homogSubst_le _ _ _).trans_lt hkn), sub_zero, PowerSeries.coeff_mul] at hzero
  -- Its product with the leading coefficient of `q` is negative.
  have hsign := leadingCoeff_mul_coeff_nonneg_of_forall_aeval_eq_zero_re_nonpos hre
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h ↦ hq₀ (by simp [h])
  have hneg : ∑ ij ∈ antidiagonal n, PowerSeries.coeff ij.1 divArtanhSeries *
      (q.leadingCoeff * q.coeff ij.2) < 0 := by
    refine Finset.sum_neg' (fun ij hij ↦ ?_) ⟨(n, 0), by simp, ?_⟩
    · rcases eq_or_ne ij.1 0 with hi | hi
      · rw [mem_antidiagonal, hi, zero_add] at hij
        rw [coeff_eq_zero_of_natDegree_lt (hij ▸ hdeg.trans hkn), mul_zero, mul_zero]
      · refine mul_nonpos_of_nonpos_of_nonneg ?_ (hsign _)
        rcases Nat.even_or_odd ij.1 with he | ho
        · exact (coeff_divArtanhSeries_neg he hi).le
        · exact (coeff_divArtanhSeries_of_odd ho).le
    · refine mul_neg_of_neg_of_pos (coeff_divArtanhSeries_neg hn (by lia)) ((hsign 0).lt_of_ne' ?_)
      exact mul_ne_zero hlc (by rwa [coeff_zero_eq_eval_zero])
  refine hneg.ne ?_
  rw [← mul_zero q.leadingCoeff, ← hzero, mul_sum]
  exact Finset.sum_congr rfl fun ij _ ↦ by rw [Polynomial.coeff_coe]; ring

/-- A method with `α_k ≠ 0` that satisfies the root condition has order at most `n`, for every even
`n > k`. -/
theorem OrderConditions.le_of_rootCondition {p n : ℕ} (h : m.OrderConditions p)
    (hαk : m.α (Fin.last k) ≠ 0) (hroot : m.RootCondition) (hkn : k < n) (hn : Even n) : p ≤ n :=
  h.le_of_forall_norm_le_one hαk (fun _ ↦ hroot.norm_le_one)
    (hroot.derivative_rho_eval_one_ne_zero h.rho_eval_one) hkn hn

/-- **Dahlquist's first barrier.** A `k`-step method with `α_k ≠ 0` that satisfies the root
condition does not have order `k + 3`, and it does not have order `k + 2` if `k` is odd. -/
theorem not_orderConditions_of_rootCondition (hαk : m.α (Fin.last k) ≠ 0)
    (hroot : m.RootCondition) :
    ¬ m.OrderConditions (k + 3) ∧ (Odd k → ¬ m.OrderConditions (k + 2)) := by
  have hodd (hk : Odd k) : ¬ m.OrderConditions (k + 2) := fun h ↦ by
    have := h.le_of_rootCondition hαk hroot k.lt_succ_self hk.add_one
    lia
  refine ⟨fun h ↦ ?_, hodd⟩
  rcases Nat.even_or_odd k with hk | hk
  · have := h.le_of_rootCondition hαk hroot (show k < k + 2 by lia) (hk.add even_two)
    lia
  · exact hodd hk (h.mono (by lia))

end LinearMultistepMethod

end TauCeti
