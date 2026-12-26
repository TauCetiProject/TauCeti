/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.Order
public import TauCeti.Analysis.ODE.LinearMultistep.ZeroStability
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Polynomial.Homogenize.Substitution
import TauCeti.Algebra.Polynomial.Normalize
import TauCeti.Algebra.Polynomial.RealClosed.Complex
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.RingTheory.PowerSeries.Kaluza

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

* `TauCeti.LinearMultistepMethod.OrderConditions.le_of_rootCondition`: the order is at most `n` for
  every even `n > k`.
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

-- The first `p` terms of the power series of `artanh`.
private noncomputable def artanhPoly (p : ℕ) : ℝ[X] :=
  ∑ i ∈ range p, C (1 / (2 * i + 1) : ℝ) * X ^ (2 * i + 1)

private theorem eval_artanhPoly (p : ℕ) (z : ℝ) :
    (artanhPoly p).eval z = ∑ i ∈ range p, z ^ (2 * i + 1) / (2 * i + 1) := by
  simp [artanhPoly, eval_finsetSum, div_eq_inv_mul]

private theorem OrderConditions.X_pow_dvd {p : ℕ} (h : m.OrderConditions p) :
    X ^ (p + 1) ∣ m.rho.homogSubst k cayley -
      C 2 * artanhPoly p * m.sigma.homogSubst k cayley := by
  refine X_pow_dvd_of_isBigO_eval (l := 𝓝[>] (0 : ℝ)) (w := id) nhdsWithin_le_nhds
    (eventually_mem_nhdsWithin.mono fun z hz ↦ (Set.mem_Ioi.1 hz).ne') ?_
  have hpow : (fun z : ℝ ↦ z ^ (2 * p + 1)) =O[𝓝[>] 0] fun z ↦ z ^ (p + 1) := by
    have hone : (fun z : ℝ ↦ z ^ p) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
      (((continuous_pow p).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    refine ((isBigO_refl (fun z : ℝ ↦ z ^ (p + 1)) (𝓝[>] 0)).mul hone).congr (fun z ↦ ?_)
      fun z ↦ mul_one _
    ring
  have hs : (fun z : ℝ ↦ (m.sigma.homogSubst k cayley).eval z) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
    (((Polynomial.continuous _).tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hart := (((Real.isBigO_artanh_sub_sum_range p).mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).trans hpow).mul hs
  refine (h.isBigO_homogSubst_sub.add (hart.const_mul_left 2 |>.congr_right
    fun z ↦ mul_one _)).congr_left fun z ↦ ?_
  simp only [eval_sub, eval_mul, eval_C, eval_artanhPoly, id]
  ring

/-! ### The power series of `z / artanh z` -/

-- The power series of `artanh z / z` in the variable `z ^ 2`.
private noncomputable def artanhSeries : PowerSeries ℝ :=
  PowerSeries.mk fun i ↦ 1 / (2 * i + 1)

-- The power series of `z / artanh z`.
private noncomputable def invSeries : PowerSeries ℝ :=
  PowerSeries.expand 2 two_ne_zero artanhSeries⁻¹

private theorem artanhSeries_mul_inv : artanhSeries * artanhSeries⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [artanhSeries])

private theorem expand_mul_invSeries :
    PowerSeries.expand 2 two_ne_zero artanhSeries * invSeries = 1 := by
  rw [invSeries, ← map_mul, artanhSeries_mul_inv, map_one]

private theorem coeff_invSeries_nonpos {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n invSeries ≤ 0 ∧ (Even n → PowerSeries.coeff n invSeries < 0) := by
  have hneg {i : ℕ} (hi : i ≠ 0) : PowerSeries.coeff i artanhSeries⁻¹ < 0 := by
    refine PowerSeries.coeff_neg_of_mul_eq_one_of_sq_lt (fun j ↦ ?_) (fun j ↦ ?_)
      artanhSeries_mul_inv hi
    · simp only [artanhSeries, PowerSeries.coeff_mk]
      positivity
    · simp only [artanhSeries, PowerSeries.coeff_mk]
      push_cast
      rw [div_pow, one_pow, div_mul_div_comm, one_mul]
      exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  rw [invSeries, PowerSeries.coeff_expand]
  split_ifs with h
  · have := hneg (i := n / 2) (by lia)
    exact ⟨this.le, fun _ ↦ this⟩
  · exact ⟨le_rfl, fun he ↦ absurd he.two_dvd h⟩

-- `X` times the power series of `artanh z / z` agrees with the polynomial.
private theorem X_pow_dvd_X_mul_expand_sub (p : ℕ) :
    (PowerSeries.X : PowerSeries ℝ) ^ (p + 1) ∣
      PowerSeries.X * PowerSeries.expand 2 two_ne_zero artanhSeries -
        (artanhPoly p : PowerSeries ℝ) := by
  refine PowerSeries.X_pow_dvd_iff.2 fun j hj ↦ ?_
  rw [map_sub, sub_eq_zero, Polynomial.coeff_coe, artanhPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rcases j with _ | j
  · simp
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand]
  split_ifs with hdvd
  · obtain ⟨i, rfl⟩ := hdvd
    rw [Finset.sum_eq_single i (fun l _ hl ↦ ite_eq_right (by lia))
      (fun hi ↦ absurd (mem_range.2 (by lia)) hi)]
    simp [artanhSeries]
  · exact (Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by lia)).symm

/-! ### The barrier -/

-- The transform of `ρ` is `2 z` times a polynomial of degree less than `k` that does not vanish at
-- `0` and has no root with positive real part.
private theorem RootCondition.exists_homogSubst_eq (hαk : m.α (Fin.last k) ≠ 0)
    (hroot : m.RootCondition) (h₁ : m.rho.eval 1 = 0) :
    ∃ q : ℝ[X], m.rho.homogSubst k cayley = C 2 * X * q ∧ q.natDegree < k ∧ q.eval 0 ≠ 0 ∧
      ∀ z : ℂ, aeval z q = 0 → z.re ≤ 0 := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 h₁
  have hg₀ : g ≠ 0 := by
    rintro rfl
    exact hroot.rho_ne_zero (by simpa using hg)
  have hdeg : g.natDegree + 1 = k := by
    rw [← m.natDegree_rho_of_ne_zero hαk, hg, natDegree_mul (X_sub_C_ne_zero 1) hg₀,
      natDegree_X_sub_C, add_comm]
  have hr : m.rho.homogSubst k cayley = C 2 * X * g.homogSubst g.natDegree cayley := by
    rw [hg, show k = ((X - C 1) * g).natDegree by
      rw [← hg, m.natDegree_rho_of_ne_zero hαk], X_sub_C_mul_homogSubst]
    simp [cayley, one_add_one_eq_two]
  refine ⟨_, hr, (natDegree_homogSubst_le _ _ _).trans_lt (by lia), ?_, fun z hz ↦ ?_⟩
  · rw [eval_homogSubst le_rfl _ (by simp [cayley])]
    have := hroot.derivative_rho_eval_one_ne_zero h₁
    rw [hg] at this
    simpa [cayley, derivative_mul] using this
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
      have := hroot.norm_le_one hz'
      rw [norm_div, div_le_one (norm_pos_iff.2 hz₂), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at this
      simp at this
      nlinarith

/-- A method with `α_k ≠ 0` that satisfies the root condition has order at most `n`, for every even
`n > k`. -/
theorem OrderConditions.le_of_rootCondition {p n : ℕ} (h : m.OrderConditions p)
    (hαk : m.α (Fin.last k) ≠ 0) (hroot : m.RootCondition) (hkn : k < n) (hn : Even n) : p ≤ n := by
  by_contra! hnp
  obtain ⟨q, hq, hdeg, hq₀, hre⟩ := hroot.exists_homogSubst_eq hαk h.rho_eval_one
  obtain ⟨t, ht, hqt, _⟩ := exists_monic_eq_C_leadingCoeff_mul (algebraMap ℝ ℂ) q
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h ↦ hq₀ (by simp [h])
  have htn (i : ℕ) : 0 ≤ t.coeff i := by
    refine coeff_nonneg_of_forall_aeval_eq_zero_re_nonpos ht (fun z hz ↦ hre z ?_) i
    rw [hqt, map_mul, hz, mul_zero]
  have ht₀ : 0 < t.coeff 0 := by
    refine (htn 0).lt_of_ne' fun h0 ↦ hq₀ ?_
    rw [hqt, eval_mul, ← coeff_zero_eq_eval_zero t, h0, mul_zero]
  -- The coefficient of `X ^ n` in `invSeries * q` vanishes.
  have hzero : PowerSeries.coeff n (invSeries * (q : PowerSeries ℝ)) = 0 := by
    set s := m.sigma.homogSubst k cayley
    have h₁ : (PowerSeries.X : PowerSeries ℝ) ^ (p + 1) ∣
        ((C 2 * X * q - C 2 * artanhPoly p * s : ℝ[X]) : PowerSeries ℝ) := by
      obtain ⟨u, hu⟩ := hq ▸ h.X_pow_dvd
      exact ⟨u, by rw [hu]; simp⟩
    have h₂ : (PowerSeries.X : PowerSeries ℝ) ^ (p + 1) ∣ PowerSeries.X * (PowerSeries.C 2 *
        ((q : PowerSeries ℝ) -
          PowerSeries.expand 2 two_ne_zero artanhSeries * (s : PowerSeries ℝ))) := by
      have := h₁.sub ((X_pow_dvd_X_mul_expand_sub p).mul_left
        (PowerSeries.C 2 * (s : PowerSeries ℝ)))
      refine this.trans (dvd_of_eq ?_)
      push_cast
      ring
    rw [pow_succ', mul_dvd_mul_iff_left (PowerSeries.X_ne_zero (R := ℝ))] at h₂
    have h₃ := PowerSeries.X_pow_dvd_iff.1 (h₂.mul_left invSeries) n hnp
    have h₄ : invSeries * (PowerSeries.C 2 * ((q : PowerSeries ℝ) -
        PowerSeries.expand 2 two_ne_zero artanhSeries * (s : PowerSeries ℝ))) =
          PowerSeries.C 2 * (invSeries * (q : PowerSeries ℝ) - (s : PowerSeries ℝ)) := by
      linear_combination -PowerSeries.C 2 * (s : PowerSeries ℝ) * expand_mul_invSeries
    rw [h₄, PowerSeries.coeff_C_mul, map_sub, Polynomial.coeff_coe,
      coeff_eq_zero_of_natDegree_lt ((natDegree_homogSubst_le _ _ _).trans_lt hkn), sub_zero] at h₃
    simpa using h₃
  -- It is negative for the monic multiple `t` of `q`.
  rw [hqt, Polynomial.coe_mul, Polynomial.coe_C, mul_left_comm, PowerSeries.coeff_C_mul,
    mul_eq_zero, or_iff_right hlc, PowerSeries.coeff_mul] at hzero
  refine hzero.not_lt (Finset.sum_neg' (fun ij hij ↦ ?_) ⟨(n, 0), by simp, ?_⟩)
  · rw [Polynomial.coeff_coe]
    rcases eq_or_ne ij.1 0 with hi | hi
    · have : t.natDegree < ij.2 := by
        rw [mem_antidiagonal, hi, zero_add] at hij
        rw [hij]
        have : t.natDegree = q.natDegree := by rw [hqt, natDegree_C_mul hlc]
        lia
      rw [coeff_eq_zero_of_natDegree_lt this, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (coeff_invSeries_nonpos hi).1 (htn _)
  · rw [Polynomial.coeff_coe]
    exact mul_neg_of_neg_of_pos ((coeff_invSeries_nonpos (by lia)).2 hn) ht₀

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
