/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import TauCeti.Analysis.PSeries
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# The lattice sums of the power series of the theta functions

The logarithms of the theta functions `θⱼ(πz|τ)` have power series in `z` whose coefficients are
the lattice sums (DLMF 20.6.6–20.6.9)

* `δ_k(τ) = ∑_n ∑_m (m + nτ)^{−k}` over `(m, n) ≠ (0, 0)`,
* `α_k(τ) = ∑_n ∑_m (m − ½ + nτ)^{−k}`,
* `β_k(τ) = ∑_n ∑_m (m − ½ + (n − ½)τ)^{−k}`,
* `γ_k(τ) = ∑_n ∑_m (m + (n − ½)τ)^{−k}`,

with `k = 2j`, `j ≥ 1`, summed first over `m ∈ ℤ` and then over `n ∈ ℤ`. All four are values of the
shifted lattice sum `∑_n ∑_m (m + nτ + c)^{−k}` at `c = 0`, `−½`, `−½ − τ/2` and `−τ/2`. This file
defines them and proves that for `Im τ ≠ 0` and every `c`

* for `k ≥ 3` the double series converges absolutely, so that the order of summation is irrelevant;
* for `k = 2` the double series does not converge absolutely, but the iterated sum converges;
* the sum for `(2c, 2τ)`, multiplied by `2^k`, is the sum for `(c, τ)` plus that for `(c + ½, τ)`,
  which gives the relations DLMF 20.6.10.

## Main definitions

* `TauCeti.iteratedLatticeSum k c τ`: the iterated sum `∑_n ∑_m (m + nτ + c)^{−k}`.
* `TauCeti.thetaDelta`, `TauCeti.thetaAlpha`, `TauCeti.thetaBeta`, `TauCeti.thetaGamma`: the sums
  `δ_k(τ)`, `α_k(τ)`, `β_k(τ)`, `γ_k(τ)`.

## Main results

* `TauCeti.hasSum_iteratedLatticeSum`: absolute convergence for `k ≥ 3`.
* `TauCeti.hasSum_tsum_iteratedLatticeSum`: convergence of the outer sum.
* `TauCeti.not_summable_inv_lattice_add_sq`: failure of absolute convergence for `k = 2`.
* `TauCeti.two_pow_mul_iteratedLatticeSum`: the duplication formula.
* `TauCeti.thetaAlpha_eq_two_pow_mul_thetaDelta_sub`,
  `TauCeti.thetaBeta_eq_two_pow_mul_thetaGamma_sub`: DLMF 20.6.10.

## Implementation notes

With `0⁻¹ = 0` the term at a lattice point `m + nτ + c = 0` is `0` for `k ≥ 1`, so `δ_k` needs no
separate condition `(m, n) ≠ (0, 0)`; `TauCeti.thetaDelta_eq_tsum_ite` is the form with it.

For `k = 2` the series `∑_m 1 / ((m + w)(m + w + 1))` telescopes to `0` when `w` is not an integer,
so `∑_m (m + w)^{−2} = ∑_m 1 / ((m + w)² (m + w + 1))`. The right side is the inner sum of a double
series that converges absolutely, as for `k = 3`.

## References

* *NIST Digital Library of Mathematical Functions*, [§20.6](https://dlmf.nist.gov/20.6),
  equations 20.6.6–20.6.10.

The definitions of `δ`, `α`, `β`, `γ`, the duplication formula and the divergence proof are adapted
from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Theta/Basic/PowerSeries.lean` and `DLMF/Theta/PowerSeries.lean`.
-/

public section

noncomputable section

open Complex Filter Topology

namespace TauCeti

variable {k : ℕ} {τ : ℂ}

/-! ### Definitions -/

/-- The iterated lattice sum `∑_n ∑_m (m + nτ + c)^{−k}`, first over `m ∈ ℤ`, then over `n ∈ ℤ`.
For `k ≥ 1` a term with `m + nτ + c = 0` is `0`. -/
def iteratedLatticeSum (k : ℕ) (c τ : ℂ) : ℂ :=
  ∑' n : ℤ, ∑' m : ℤ, ((m + n * τ + c) ^ k)⁻¹

/-- The defining formula of `iteratedLatticeSum`. -/
theorem iteratedLatticeSum_def (k : ℕ) (c τ : ℂ) :
    iteratedLatticeSum k c τ = ∑' n : ℤ, ∑' m : ℤ, ((m + n * τ + c) ^ k)⁻¹ := (rfl)

/-- The lattice sum `δ_k(τ) = ∑_n ∑_m (m + nτ)^{−k}` over `(m, n) ≠ (0, 0)` (DLMF 20.6.6, where
`k = 2j`). -/
def thetaDelta (k : ℕ) (τ : ℂ) : ℂ := iteratedLatticeSum k 0 τ

/-- The lattice sum `α_k(τ) = ∑_n ∑_m (m − ½ + nτ)^{−k}` (DLMF 20.6.7, where `k = 2j`). -/
def thetaAlpha (k : ℕ) (τ : ℂ) : ℂ := iteratedLatticeSum k (-1 / 2) τ

/-- The lattice sum `β_k(τ) = ∑_n ∑_m (m − ½ + (n − ½)τ)^{−k}` (DLMF 20.6.8, where `k = 2j`). -/
def thetaBeta (k : ℕ) (τ : ℂ) : ℂ := iteratedLatticeSum k (-1 / 2 - τ / 2) τ

/-- The lattice sum `γ_k(τ) = ∑_n ∑_m (m + (n − ½)τ)^{−k}` (DLMF 20.6.9, where `k = 2j`). -/
def thetaGamma (k : ℕ) (τ : ℂ) : ℂ := iteratedLatticeSum k (-τ / 2) τ

/-- `δ_k(τ)` is the lattice sum with shift `0`. -/
theorem thetaDelta_def (k : ℕ) (τ : ℂ) : thetaDelta k τ = iteratedLatticeSum k 0 τ := (rfl)

/-- `α_k(τ)` is the lattice sum with shift `−½`. -/
theorem thetaAlpha_def (k : ℕ) (τ : ℂ) : thetaAlpha k τ = iteratedLatticeSum k (-1 / 2) τ := (rfl)

/-- `β_k(τ)` is the lattice sum with shift `−½ − τ/2`. -/
theorem thetaBeta_def (k : ℕ) (τ : ℂ) :
    thetaBeta k τ = iteratedLatticeSum k (-1 / 2 - τ / 2) τ := (rfl)

/-- `γ_k(τ)` is the lattice sum with shift `−τ/2`. -/
theorem thetaGamma_def (k : ℕ) (τ : ℂ) : thetaGamma k τ = iteratedLatticeSum k (-τ / 2) τ := (rfl)

/-- **DLMF 20.6.6**: `δ_k(τ) = ∑_n ∑_m (m + nτ)^{−k}` over `(m, n) ≠ (0, 0)`. -/
theorem thetaDelta_eq_tsum_ite (k : ℕ) (τ : ℂ) :
    thetaDelta k τ =
      ∑' n : ℤ, ∑' m : ℤ, if m = 0 ∧ n = 0 then 0 else ((m + n * τ) ^ k : ℂ)⁻¹ := by
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · -- both inner series diverge, so their sums are `0` by convention
    have h₁ : ¬ Summable fun _ : ℤ ↦ (1 : ℂ) := by simp [summable_const_iff]
    have h₂ : ¬ Summable fun m : ℤ ↦ if m = 0 ∧ n = 0 then 0 else ((m + n * τ) ^ 0 : ℂ)⁻¹ :=
      fun h ↦ h₁ (h.congr_cofinite <| by
        filter_upwards [eventually_cofinite_ne 0] with m hm
        simp [hm])
    rw [tsum_eq_zero_of_not_summable h₂, tsum_eq_zero_of_not_summable (by simpa using h₁)]
  refine tsum_congr fun m ↦ ?_
  split_ifs with h
  · simp [h.1, h.2, hk]
  · rw [add_zero]

/-- **DLMF 20.6.7**: `α_k(τ) = ∑_n ∑_m (m − ½ + nτ)^{−k}`. -/
theorem thetaAlpha_eq_tsum (k : ℕ) (τ : ℂ) :
    thetaAlpha k τ = ∑' n : ℤ, ∑' m : ℤ, ((m - 1 / 2 + n * τ) ^ k : ℂ)⁻¹ :=
  tsum_congr fun n ↦ tsum_congr fun m ↦ by ring_nf

/-- **DLMF 20.6.8**: `β_k(τ) = ∑_n ∑_m (m − ½ + (n − ½)τ)^{−k}`. -/
theorem thetaBeta_eq_tsum (k : ℕ) (τ : ℂ) :
    thetaBeta k τ = ∑' n : ℤ, ∑' m : ℤ, ((m - 1 / 2 + (n - 1 / 2) * τ) ^ k : ℂ)⁻¹ :=
  tsum_congr fun n ↦ tsum_congr fun m ↦ by ring_nf

/-- **DLMF 20.6.9**: `γ_k(τ) = ∑_n ∑_m (m + (n − ½)τ)^{−k}`. -/
theorem thetaGamma_eq_tsum (k : ℕ) (τ : ℂ) :
    thetaGamma k τ = ∑' n : ℤ, ∑' m : ℤ, ((m + (n - 1 / 2) * τ) ^ k : ℂ)⁻¹ :=
  tsum_congr fun n ↦ tsum_congr fun m ↦ by ring_nf

/-! ### Convergence -/

/-- For `k ≥ 3` and `Im τ ≠ 0` the double series `∑_{m,n} (m + nτ + c)^{−k}` converges
absolutely. -/
private theorem summable_inv_lattice_add_pow (hk : 3 ≤ k) (hτ : τ.im ≠ 0) (c : ℂ) :
    Summable fun p : ℤ × ℤ ↦ ((p.1 + p.2 * τ + c) ^ k)⁻¹ := by
  let L : PeriodPair := ⟨1, τ, LinearIndependent.pair_iff.2 fun s t h ↦ by
    have hi := congrArg im h
    have ht : t = 0 := by simpa [hτ] using hi
    simpa [ht] using h⟩
  refine (L.latticeEquivProd.symm.toEquiv.summable_iff.2
    (L.hasSum_sumInvPow (-c) hk).summable).congr fun p ↦ ?_
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, PeriodPair.latticeEquiv_symm_apply,
    sub_neg_eq_add, L, mul_one]

/-- For `k ≥ 2` the series `∑_m (m + w)^{−k}` over `m ∈ ℤ` converges absolutely. -/
private theorem summable_inv_intCast_add_pow (hk : 2 ≤ k) (w : ℂ) :
    Summable fun m : ℤ ↦ (((m : ℂ) + w) ^ k)⁻¹ :=
  (EisensteinSeries.linear_right_summable w 1 (k := k) (by exact_mod_cast hk)).congr
    fun m ↦ by simp [add_comm]

/-- For `k < 2` the series `∑_m (m + w)^{−k}` diverges, so its sum is `0` by convention. -/
private theorem tsum_inv_intCast_add_pow_eq_zero (hk : k < 2) (w : ℂ) :
    ∑' m : ℤ, (((m : ℂ) + w) ^ k)⁻¹ = 0 := by
  refine tsum_eq_zero_of_not_summable fun h ↦ ?_
  -- along `m = n + N` with `N > −Re w` no term vanishes
  obtain ⟨N, hN⟩ := exists_nat_gt (-w.re)
  have hinj : Function.Injective fun n : ℕ ↦ ((n + N : ℕ) : ℤ) := fun a b h ↦ by simpa using h
  refine not_summable_norm_zpow_neg_add_mul (v := 1) (w := w + N) hk (fun n h0 ↦ ?_)
    ((h.comp_injective hinj).norm.congr fun n ↦ ?_)
  · have hre := congrArg re h0
    simp only [add_re, natCast_re, one_mul, zero_re] at hre
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rw [Function.comp_apply, zpow_neg, zpow_natCast]
    push_cast
    ring_nf

/-- The telescoping series `∑_m 1 / ((m + w)(m + w + 1)) = 0` over `m ∈ ℤ`, for every `w`; with
`0⁻¹ = 0` this includes integer `w`. -/
private theorem hasSum_inv_sub_inv_add_one (w : ℂ) :
    HasSum (fun m : ℤ ↦ ((m : ℂ) + w)⁻¹ - ((m : ℂ) + w + 1)⁻¹) 0 := by
  have hs : Summable fun m : ℤ ↦ ((m : ℂ) + w)⁻¹ - ((m : ℂ) + w + 1)⁻¹ := by
    have h := ((summable_inv_intCast_add_pow le_rfl w).norm.add
      (summable_inv_intCast_add_pow le_rfl (w + 1)).norm)
    -- the bound holds for all `m` except the at most two with `m + w = 0` or `m + w + 1 = 0`
    have hfin (c : ℂ) : {m : ℤ | (m : ℂ) + c = 0}.Finite :=
      Set.Subsingleton.finite fun a ha b hb ↦ by
        exact_mod_cast (add_right_cancel (ha.trans hb.symm) : (a : ℂ) = b)
    refine .of_norm_bounded_eventually h ?_
    filter_upwards [(hfin w).compl_mem_cofinite, (hfin (w + 1)).compl_mem_cofinite] with m h₁ h₂
    have h₂' : (m : ℂ) + w + 1 ≠ 0 := by simpa [add_assoc] using h₂
    rw [inv_sub_inv h₁ h₂', add_sub_cancel_left, norm_div, norm_one, norm_mul, norm_inv, norm_inv,
      norm_pow, norm_pow, one_div, mul_inv, ← add_assoc, ← inv_pow, ← inv_pow]
    nlinarith [sq_nonneg (‖(m : ℂ) + w‖⁻¹ - ‖(m : ℂ) + w + 1‖⁻¹),
      sq_nonneg (‖(m : ℂ) + w‖⁻¹), sq_nonneg (‖(m : ℂ) + w + 1‖⁻¹)]
  have h₁ := EisensteinSeries.tendsto_zero_inv_linear w 1
  have h₂ := EisensteinSeries.tendsto_zero_inv_linear_sub w 1
  simp only [Int.cast_one, one_mul, one_div] at h₁ h₂
  have ht : Tendsto (fun m : ℤ ↦ ((m : ℂ) + w)⁻¹) atTop (𝓝 0) := by
    rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
    exact h₁.congr fun N ↦ by simp [add_comm]
  have hb : Tendsto (fun m : ℤ ↦ ((m : ℂ) + w)⁻¹) atBot (𝓝 0) := by
    have h : Tendsto (fun m : ℤ ↦ (((-m : ℤ) : ℂ) + w)⁻¹) atTop (𝓝 0) := by
      rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
      exact h₂.congr fun N ↦ by simp [sub_eq_neg_add]
    simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop
  have hf (m : ℤ) : ((m : ℂ) + w + 1)⁻¹ = (((m + 1 : ℤ) : ℂ) + w)⁻¹ := by
    rw [Int.cast_add, Int.cast_one, add_right_comm]
  simp only [hf] at hs ⊢
  -- the forward differences of `m ↦ (m + w)⁻¹` sum to `0 - 0`
  have h := (Summable.hasSum_int_add_one_sub (g := fun m : ℤ ↦ ((m : ℂ) + w)⁻¹)
    (hs.neg.congr fun m ↦ neg_sub _ _) ht hb).neg
  simp only [sub_self, neg_zero, neg_sub] at h
  exact h

/-- `∑_m (m + w)^{−2} = ∑_m 1 / ((m + w)² (m + w + 1))` over `m ∈ ℤ`, for `w ∉ ℝ`. -/
private theorem tsum_inv_intCast_add_sq {w : ℂ} (hw : w.im ≠ 0) :
    ∑' m : ℤ, (((m : ℂ) + w) ^ 2)⁻¹ = ∑' m : ℤ, (((m : ℂ) + w) ^ 2 * ((m : ℂ) + w + 1))⁻¹ := by
  have h := (summable_inv_intCast_add_pow le_rfl w).hasSum.sub (hasSum_inv_sub_inv_add_one w)
  rw [sub_zero] at h
  refine h.tsum_eq.symm.trans (tsum_congr fun m ↦ ?_)
  have hne (c : ℂ) (hc : c.im ≠ 0) : (m : ℂ) + c ≠ 0 := fun h ↦ hc (by simpa using congrArg im h)
  have h₁ := hne w hw
  have h₂ : (m : ℂ) + w + 1 ≠ 0 := by simpa [add_assoc] using hne (w + 1) (by simpa using hw)
  field_simp
  ring

/-- For `Im τ ≠ 0` the inner sums `∑_m (m + nτ + c)^{−k}` are summable over `n`. -/
private theorem summable_tsum_inv_lattice_add_pow (k : ℕ) (hτ : τ.im ≠ 0) (c : ℂ) :
    Summable fun n : ℤ ↦ ∑' m : ℤ, ((m + n * τ + c) ^ k)⁻¹ := by
  rcases lt_or_ge k 2 with hk | hk
  · simp only [add_assoc, tsum_inv_intCast_add_pow_eq_zero hk, summable_zero]
  rcases hk.lt_or_eq with hk | rfl
  · exact ((Equiv.prodComm ℤ ℤ).summable_iff.2 (summable_inv_lattice_add_pow hk hτ c)).prod
  -- the double series of `1 / ((m + w)² (m + w + 1))` with `w = nτ + c` converges absolutely
  have hs : Summable fun p : ℤ × ℤ ↦
      ((p.1 + p.2 * τ + c) ^ 2 * (p.1 + p.2 * τ + c + 1))⁻¹ := by
    refine .of_norm_bounded ((summable_inv_lattice_add_pow le_rfl hτ c).norm.add
      (summable_inv_lattice_add_pow le_rfl hτ (c + 1)).norm) fun p ↦ ?_
    rw [← add_assoc]
    simp only [norm_inv, norm_mul, norm_pow, mul_inv, ← inv_pow]
    have hx := inv_nonneg.2 (norm_nonneg (p.1 + p.2 * τ + c))
    have hy := inv_nonneg.2 (norm_nonneg (p.1 + p.2 * τ + c + 1))
    generalize ‖(p.1 + p.2 * τ + c : ℂ)‖⁻¹ = x at hx ⊢
    generalize ‖(p.1 + p.2 * τ + c + 1 : ℂ)‖⁻¹ = y at hy ⊢
    rcases le_total x y with h | h
    · nlinarith [pow_le_pow_left₀ hx h 2, pow_nonneg hx 3]
    · nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x), pow_nonneg hy 3]
  refine ((Equiv.prodComm ℤ ℤ).summable_iff.2 hs).prod.congr_cofinite ?_
  -- the two inner sums agree unless `nτ + c` is real, which happens for at most one `n`
  have hfin : {n : ℤ | (n * τ + c).im = 0}.Finite := by
    refine Set.Subsingleton.finite fun n hn n' hn' ↦ ?_
    have h : (n : ℝ) * τ.im = n' * τ.im := by
      simp only [Set.mem_ofPred_eq, add_im, mul_im, intCast_re, intCast_im, zero_mul,
        add_zero] at hn hn'
      linarith
    exact_mod_cast mul_right_cancel₀ hτ h
  filter_upwards [hfin.compl_mem_cofinite] with n hn
  simpa only [add_assoc, Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    using (tsum_inv_intCast_add_sq hn).symm

/-- **Absolute convergence** of the lattice sums for `k ≥ 3`: the double series converges to
`iteratedLatticeSum k c τ` in every order. -/
theorem hasSum_iteratedLatticeSum (hk : 3 ≤ k) (hτ : τ.im ≠ 0) (c : ℂ) :
    HasSum (fun p : ℤ × ℤ ↦ ((p.1 + p.2 * τ + c) ^ k)⁻¹) (iteratedLatticeSum k c τ) := by
  have hs := (Equiv.prodComm ℤ ℤ).summable_iff.2 (summable_inv_lattice_add_pow hk hτ c)
  rw [iteratedLatticeSum_def, ← (Equiv.prodComm ℤ ℤ).hasSum_iff]
  exact (hs.hasSum_iff.2 hs.tsum_prod)

/-- **Convergence of the iterated sum**: the inner sums `∑_m (m + nτ + c)^{−k}` add up to
`iteratedLatticeSum k c τ`. The inner series converge absolutely for `k ≥ 2`; for `k ≤ 1` they
diverge, and all sums are `0` by convention. -/
theorem hasSum_tsum_iteratedLatticeSum (k : ℕ) (hτ : τ.im ≠ 0) (c : ℂ) :
    HasSum (fun n : ℤ ↦ ∑' m : ℤ, ((m + n * τ + c) ^ k)⁻¹) (iteratedLatticeSum k c τ) :=
  (summable_tsum_inv_lattice_add_pow k hτ c).hasSum

/-- `∑_{a,b ≥ 0} (a + b + 2)^{−2}` diverges. -/
private theorem not_summable_one_div_add_add_two_sq :
    ¬ Summable fun p : ℕ × ℕ ↦ (1 : ℝ) / ((p.1 : ℝ) + p.2 + 2) ^ 2 := by
  intro h
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun a ↦ ?_) (h.prod.mul_left 4)
  -- the terms with `b ≤ a` contribute at least `(a + 1) / (2 (a + 1))²`
  have hle := (h.prod_factor a).sum_le_tsum (Finset.range (a + 1)) fun b _ ↦ by positivity
  have hlow : ∀ b ∈ Finset.range (a + 1),
      (1 : ℝ) / (2 * (a + 1)) ^ 2 ≤ 1 / ((a : ℝ) + b + 2) ^ 2 := fun b hb ↦ by
    have : (b : ℝ) ≤ a := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    gcongr
    linarith
  have hsum := (Finset.sum_le_sum hlow).trans hle
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  calc (1 : ℝ) / ((a + 1 : ℕ) : ℝ) = 4 * (((a + 1 : ℕ) : ℝ) * (1 / (2 * (a + 1)) ^ 2)) := by
        push_cast
        field_simp
        norm_num
    _ ≤ _ := by gcongr

/-- The double series `∑_{m,n} (m + nτ + c)^{−2}` is not summable for real `τ`: for every `n` there
is an `m` with `1 ≤ Re (m + nτ + c) < 2`, so the terms do not tend to `0`. -/
private theorem not_summable_inv_lattice_add_sq_of_im_eq_zero (hτ : τ.im = 0) (c : ℂ) :
    ¬ Summable fun p : ℤ × ℤ ↦ ((p.1 + p.2 * τ + c) ^ 2)⁻¹ := by
  intro h
  set g : ℤ → ℤ := fun n ↦ 1 - ⌊n * τ.re + c.re⌋
  have hinj : Function.Injective fun n : ℤ ↦ (g n, n) := fun a b h ↦ (Prod.mk.inj h).2
  have ht := (h.comp_injective hinj).norm.tendsto_cofinite_zero
  have hpos : 0 < (4 + c.im ^ 2)⁻¹ := by positivity
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hpos).exists
  refine hn.not_ge ?_
  simp only [Function.comp_apply]
  set x : ℂ := g n + n * τ + c
  have hre : x.re = 1 - ⌊n * τ.re + c.re⌋ + (n * τ.re + c.re) := by
    simp [x, g, hτ, add_assoc]
  have him : x.im = c.im := by simp [x, hτ]
  have h₁ := Int.floor_le (n * τ.re + c.re)
  have h₂ := Int.lt_floor_add_one (n * τ.re + c.re)
  have hsq : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have h1 : 1 ≤ x.re := by linarith
  have h2 : x.re ≤ 2 := by linarith
  rw [norm_inv, norm_pow, hsq, him]
  exact inv_anti₀ (by positivity) (by nlinarith [h2])

/-- **Failure of absolute convergence for `k = 2`**: the double series `∑_{m,n} (m + nτ + c)^{−2}`
is not summable, for all `τ` and `c`. -/
theorem not_summable_inv_lattice_add_sq (τ c : ℂ) :
    ¬ Summable fun p : ℤ × ℤ ↦ ((p.1 + p.2 * τ + c) ^ 2)⁻¹ := by
  by_cases hτ : τ.im = 0
  · exact not_summable_inv_lattice_add_sq_of_im_eq_zero hτ c
  intro h
  -- for `n ≥ B` the point `nτ + c` is not real
  obtain ⟨B, hB⟩ := exists_nat_gt |c.im / τ.im|
  have hinj : Function.Injective fun p : ℕ × ℕ ↦ ((p.1 : ℤ), ((p.2 + B : ℕ) : ℤ)) := by
    intro p q hpq
    simp only [Prod.mk.injEq, Nat.cast_inj, Nat.add_right_cancel_iff] at hpq
    exact Prod.ext hpq.1 hpq.2
  set C := 1 + (B + 1) * ‖τ‖ + ‖c‖
  refine not_summable_one_div_add_add_two_sq (.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun p ↦ ?_) ((h.norm.comp_injective hinj).mul_left (C ^ 2)))
  simp only [Function.comp_apply, Int.cast_natCast, Nat.cast_add]
  have hne : (p.1 + (p.2 + B) * τ + c : ℂ) ≠ 0 := fun h0 ↦ by
    have him : ((p.2 : ℝ) + B) * τ.im = -c.im := by
      have := congrArg im h0
      simp at this
      linarith
    have hq : |c.im / τ.im| = p.2 + B := by
      rw [← abs_neg, ← neg_div, ← him, mul_div_cancel_right₀ _ hτ, abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]
  have hle : ‖(p.1 + (p.2 + B) * τ + c : ℂ)‖ ≤ C * (p.1 + p.2 + 2) := by
    have h₁ : ‖(p.1 + (p.2 + B) * τ + c : ℂ)‖ ≤ p.1 + (p.2 + B) * ‖τ‖ + ‖c‖ := by
      refine norm_add₃_le.trans (le_of_eq ?_)
      rw [norm_mul, norm_natCast, ← Nat.cast_add, norm_natCast]
      push_cast
      ring
    refine h₁.trans (sub_nonneg.1 ?_)
    have : C * (p.1 + p.2 + 2) - (p.1 + (p.2 + B) * ‖τ‖ + ‖c‖) = p.2 + 2 + ‖τ‖ * (B * p.1 + p.1 +
        B * p.2 + B + 2) + ‖c‖ * (p.1 + p.2 + 1) := by
      simp only [C]
      ring
    rw [this]
    positivity
  have hpos := norm_pos_iff.2 hne
  push_cast
  rw [norm_inv, norm_pow, div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos hpos 2), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ hpos.le hle 2

/-! ### The duplication formula and DLMF 20.6.10 -/

/-- The lattice sum is unchanged under `c ↦ c + 1`. -/
theorem iteratedLatticeSum_add_one (k : ℕ) (c τ : ℂ) :
    iteratedLatticeSum k (c + 1) τ = iteratedLatticeSum k c τ := by
  simp only [iteratedLatticeSum_def]
  refine tsum_congr fun n ↦ ?_
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun m : ℤ ↦ ((m + n * τ + c) ^ k)⁻¹]
  refine tsum_congr fun m ↦ ?_
  rw [Equiv.coe_addRight]
  push_cast
  ring_nf

/-- The terms with even and with odd `m` of `2^k ∑_m (m + 2w)^{−k}` give `∑_m (m + w)^{−k}` and
`∑_m (m + w + ½)^{−k}`. -/
private theorem two_pow_mul_tsum_inv_intCast_add_two_mul_pow (k : ℕ) (w : ℂ) :
    2 ^ k * ∑' m : ℤ, (((m : ℂ) + 2 * w) ^ k)⁻¹ =
      ∑' m : ℤ, (((m : ℂ) + w) ^ k)⁻¹ + ∑' m : ℤ, (((m : ℂ) + (w + 1 / 2)) ^ k)⁻¹ := by
  rcases lt_or_ge k 2 with hk | hk
  · simp [tsum_inv_intCast_add_pow_eq_zero hk]
  set f : ℤ → ℂ := fun m ↦ 2 ^ k * (((m : ℂ) + 2 * w) ^ k)⁻¹
  have hscale (x : ℂ) : 2 ^ k * ((2 * x) ^ k)⁻¹ = (x ^ k)⁻¹ := by
    rw [mul_pow, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  have he : HasSum (fun m : ℤ ↦ f (2 * m)) (∑' m : ℤ, (((m : ℂ) + w) ^ k)⁻¹) := by
    refine (summable_inv_intCast_add_pow hk w).hasSum.congr_fun fun m ↦ ?_
    rw [← hscale]
    simp only [f]
    push_cast
    ring_nf
  have ho : HasSum (fun m : ℤ ↦ f (2 * m + 1)) (∑' m : ℤ, (((m : ℂ) + (w + 1 / 2)) ^ k)⁻¹) := by
    refine (summable_inv_intCast_add_pow hk (w + 1 / 2)).hasSum.congr_fun fun m ↦ ?_
    rw [← hscale]
    simp only [f]
    push_cast
    ring_nf
  have hcompl : IsCompl (Set.range fun m : ℤ ↦ 2 * m) (Set.range fun m : ℤ ↦ 2 * m + 1) := by
    simpa using Int.isCompl_even_odd
  have hi : Function.Injective fun m : ℤ ↦ 2 * m := fun a b h ↦ by simpa using h
  have hi' : Function.Injective fun m : ℤ ↦ 2 * m + 1 := fun a b h ↦ by simpa using h
  rw [← tsum_mul_left]
  exact (HasSum.add_isCompl (f := f) hcompl ((hi.hasSum_range_iff (f := f)).2 he)
    ((hi'.hasSum_range_iff (f := f)).2 ho)).tsum_eq

/-- **The duplication formula** of the lattice sums, for `Im τ ≠ 0`:
`2^k ∑_n ∑_m (m + 2nτ + 2c)^{−k} = ∑_n ∑_m (m + nτ + c)^{−k} + ∑_n ∑_m (m + nτ + c + ½)^{−k}`. -/
theorem two_pow_mul_iteratedLatticeSum (k : ℕ) (hτ : τ.im ≠ 0) (c : ℂ) :
    2 ^ k * iteratedLatticeSum k (2 * c) (2 * τ) =
      iteratedLatticeSum k c τ + iteratedLatticeSum k (c + 1 / 2) τ := by
  refine Eq.trans ?_ ((hasSum_tsum_iteratedLatticeSum k hτ c).add
    (hasSum_tsum_iteratedLatticeSum k hτ (c + 1 / 2))).tsum_eq
  rw [iteratedLatticeSum_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h := two_pow_mul_tsum_inv_intCast_add_two_mul_pow k (n * τ + c)
  simp only [add_assoc] at h ⊢
  rw [← h]
  congr 1
  refine tsum_congr fun m ↦ ?_
  ring_nf

/-- **DLMF 20.6.10**: `α_k(τ) = 2^k δ_k(2τ) − δ_k(τ)` for `Im τ ≠ 0`. -/
theorem thetaAlpha_eq_two_pow_mul_thetaDelta_sub (k : ℕ) (hτ : τ.im ≠ 0) :
    thetaAlpha k τ = 2 ^ k * thetaDelta k (2 * τ) - thetaDelta k τ := by
  have h := two_pow_mul_iteratedLatticeSum k hτ 0
  rw [mul_zero, show (0 + 1 / 2 : ℂ) = -1 / 2 + 1 by ring, iteratedLatticeSum_add_one] at h
  exact eq_sub_of_add_eq' h.symm

/-- **DLMF 20.6.10**: `β_k(τ) = 2^k γ_k(2τ) − γ_k(τ)` for `Im τ ≠ 0`. -/
theorem thetaBeta_eq_two_pow_mul_thetaGamma_sub (k : ℕ) (hτ : τ.im ≠ 0) :
    thetaBeta k τ = 2 ^ k * thetaGamma k (2 * τ) - thetaGamma k τ := by
  have h := two_pow_mul_iteratedLatticeSum k hτ (-τ / 2)
  rw [show 2 * (-τ / 2) = -(2 * τ) / 2 by ring,
    show -τ / 2 + 1 / 2 = -1 / 2 - τ / 2 + 1 by ring, iteratedLatticeSum_add_one] at h
  exact eq_sub_of_add_eq' h.symm

end TauCeti
