/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.PSeries
public import TauCeti.Analysis.PSeries.Integer
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre

/-!
# The lattice sums of the power series of the theta functions

For `Im τ > 0`, normalize `θ₁(πz|τ)` by dividing by `πz θ₁′(0|τ)` and filling in the value
at zero. Divide each of `θ₂, θ₃, θ₄` by its value at zero. In the logarithms of these normalized
functions near zero, the coefficients of `z^k` for positive even `k` are respectively
`−δ_k/k`, `−α_k/k`, `−β_k/k` and `−γ_k/k`, where the lattice sums are (DLMF 20.6.6–20.6.9)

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
* `TauCeti.iteratedLatticeSum_eq_sumInvPow`, `TauCeti.thetaDelta_eq_G`,
  `TauCeti.thetaDelta_two_eq_G2`: for `k ≥ 3` the sums are Mathlib's `PeriodPair.sumInvPow` and
  `PeriodPair.G` of the lattice `ℤ + ℤτ`, and `δ₂` is the Eisenstein series `G₂`.
* `TauCeti.two_pow_mul_iteratedLatticeSum`: the duplication formula.
* `TauCeti.thetaAlpha_eq_two_pow_mul_thetaDelta_sub`,
  `TauCeti.thetaBeta_eq_two_pow_mul_thetaGamma_sub`: DLMF 20.6.10.

## Implementation notes

With `0⁻¹ = 0` the term at a lattice point `m + nτ + c = 0` is `0` for `k ≥ 1`, so `δ_k` needs no
separate condition `(m, n) ≠ (0, 0)`; `TauCeti.thetaDelta_eq_tsum_ite` is the form with it.

For `k = 2`, adding the row expansions of the Weierstrass function and the quasi-period
of `1` cancels the unshifted rows and proves summability of the shifted rows.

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
  rw [thetaDelta_def, iteratedLatticeSum_def]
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
    thetaAlpha k τ = ∑' n : ℤ, ∑' m : ℤ, ((m - 1 / 2 + n * τ) ^ k : ℂ)⁻¹ := by
  rw [thetaAlpha_def, iteratedLatticeSum_def]
  exact tsum_congr fun n ↦ tsum_congr fun m ↦ by ring_nf

/-- **DLMF 20.6.8**: `β_k(τ) = ∑_n ∑_m (m − ½ + (n − ½)τ)^{−k}`. -/
theorem thetaBeta_eq_tsum (k : ℕ) (τ : ℂ) :
    thetaBeta k τ = ∑' n : ℤ, ∑' m : ℤ, ((m - 1 / 2 + (n - 1 / 2) * τ) ^ k : ℂ)⁻¹ := by
  rw [thetaBeta_def, iteratedLatticeSum_def]
  exact tsum_congr fun n ↦ tsum_congr fun m ↦ by ring_nf

/-- **DLMF 20.6.9**: `γ_k(τ) = ∑_n ∑_m (m + (n − ½)τ)^{−k}`. -/
theorem thetaGamma_eq_tsum (k : ℕ) (τ : ℂ) :
    thetaGamma k τ = ∑' n : ℤ, ∑' m : ℤ, ((m + (n - 1 / 2) * τ) ^ k : ℂ)⁻¹ := by
  rw [thetaGamma_def, iteratedLatticeSum_def]
  exact tsum_congr fun n ↦ tsum_congr fun m ↦ by ring_nf

/-! ### Convergence -/

/-- For `k ≥ 3` and `Im τ ≠ 0` the double series `∑_{m,n} (m + nτ + c)^{−k}` converges
absolutely, to Mathlib's shifted lattice sum of the lattice `ℤ + ℤτ`. -/
private theorem hasSum_inv_lattice_add_pow (hk : 3 ≤ k) (hτ : τ.im ≠ 0) (c : ℂ) :
    HasSum (fun p : ℤ × ℤ ↦ ((p.1 + p.2 * τ + c) ^ k)⁻¹)
      ((PeriodPair.ofReal 1 τ one_ne_zero hτ).sumInvPow (-c) k) := by
  let L := PeriodPair.ofReal 1 τ one_ne_zero hτ
  refine (L.latticeEquivProd.symm.toEquiv.hasSum_iff.2
    (L.hasSum_sumInvPow (-c) hk)).congr_fun fun p ↦ ?_
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, PeriodPair.latticeEquiv_symm_apply,
    sub_neg_eq_add, L, PeriodPair.ofReal_ω₁, PeriodPair.ofReal_ω₂, ofReal_one, mul_one]

/-- For `Im τ ≠ 0` the inner sums `∑_m (m + nτ + c)^{−k}` are summable over `n`. -/
private theorem summable_tsum_inv_lattice_add_pow (k : ℕ) (hτ : τ.im ≠ 0) (c : ℂ) :
    Summable fun n : ℤ ↦ ∑' m : ℤ, ((m + n * τ + c) ^ k)⁻¹ := by
  rcases lt_or_ge k 2 with hk | hk
  · simp only [add_assoc, tsum_inv_intCast_add_pow_eq_zero hk, summable_zero]
  rcases hk.lt_or_eq with hk | rfl
  · exact (hasSum_inv_lattice_add_pow hk hτ c).summable.prod_symm.prod
  have rows (z : UpperHalfPlane) :
      Summable fun n : ℤ ↦ UpperHalfPlane.rowSum (c - n * (z : ℂ)) := by
    simpa only [sub_add_cancel] using
      ((UpperHalfPlane.hasSum_weierstrassP_periodPair_rows z c).add
        (UpperHalfPlane.hasSum_quasiPeriod_ω₂_periodPair z)).summable
  rcases hτ.lt_or_gt with h | h
  · refine (rows ⟨-τ, by simpa using h⟩).congr fun n ↦ ?_
    simp [UpperHalfPlane.rowSum_def, one_div, add_comm, add_assoc]
  · refine ((rows ⟨τ, h⟩).comp_injective (neg_injective (G := ℤ))).congr fun n ↦ ?_
    simp [UpperHalfPlane.rowSum_def, one_div, add_comm, add_assoc]

/-- **Absolute convergence** of the lattice sums for `k ≥ 3` and `Im τ ≠ 0`:
the double series converges to `iteratedLatticeSum k c τ` in every order. -/
theorem hasSum_iteratedLatticeSum (hk : 3 ≤ k) (hτ : τ.im ≠ 0) (c : ℂ) :
    HasSum (fun p : ℤ × ℤ ↦ ((p.1 + p.2 * τ + c) ^ k)⁻¹) (iteratedLatticeSum k c τ) := by
  have hs := (hasSum_inv_lattice_add_pow hk hτ c).summable.prod_symm
  rw [iteratedLatticeSum_def, ← (Equiv.prodComm ℤ ℤ).hasSum_iff]
  exact (hs.hasSum_iff.2 hs.tsum_prod)

/-- **Convergence of the iterated sum** for `Im τ ≠ 0`:
the inner sums `∑_m (m + nτ + c)^{−k}` add up to `iteratedLatticeSum k c τ`.
The inner series converge absolutely for `k ≥ 2`. For `k ≤ 1` they
diverge, and all sums are `0` by convention. -/
theorem hasSum_tsum_iteratedLatticeSum (k : ℕ) (hτ : τ.im ≠ 0) (c : ℂ) :
    HasSum (fun n : ℤ ↦ ∑' m : ℤ, ((m + n * τ + c) ^ k)⁻¹) (iteratedLatticeSum k c τ) := by
  rw [iteratedLatticeSum_def]
  exact (summable_tsum_inv_lattice_add_pow k hτ c).hasSum

/-! ### Lattice sums of odd order -/

/-- The lattice sum of odd order `k` vanishes if the shift `c` is half a lattice point,
`2c = a + bτ` with `a, b ∈ ℤ`. -/
theorem iteratedLatticeSum_eq_zero_of_odd {k : ℕ} (hk : Odd k) {c τ : ℂ} {a b : ℤ}
    (hc : 2 * c = a + b * τ) : iteratedLatticeSum k c τ = 0 := by
  rw [← CharZero.eq_neg_self_iff]
  conv_lhs => rw [iteratedLatticeSum_def, ← (Equiv.subLeft (-b)).tsum_eq]
  rw [iteratedLatticeSum_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [← tsum_neg, ← (Equiv.subLeft (-a)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [Equiv.subLeft_apply, Equiv.subLeft_apply, ← inv_neg, ← hk.neg_pow]
  congr 2
  push_cast
  linear_combination hc

/-! ### Comparison with the lattice sums of a period pair and with the Eisenstein series `G₂` -/

/-- For `k ≥ 3` and `Im τ ≠ 0` the iterated sum is Mathlib's shifted lattice sum
`PeriodPair.sumInvPow` of the lattice `ℤ + ℤτ`, at the point `-c`. -/
theorem iteratedLatticeSum_eq_sumInvPow (hk : 3 ≤ k) (hτ : τ.im ≠ 0) (c : ℂ) :
    iteratedLatticeSum k c τ = (PeriodPair.ofReal 1 τ one_ne_zero hτ).sumInvPow (-c) k :=
  (hasSum_iteratedLatticeSum hk hτ c).unique (hasSum_inv_lattice_add_pow hk hτ c)

open _root_.UpperHalfPlane (periodPair_ω₁ periodPair_ω₂)
open scoped PeriodPair

/-- `℘(x) + η₁` is the lattice sum of order `2` with shift `-x`. Here `η₁` is the quasi-period
of `1`. -/
theorem _root_.UpperHalfPlane.weierstrassP_periodPair_add_quasiPeriod_ω₂_eq_iteratedLatticeSum
    (t : UpperHalfPlane) (x : ℂ) :
    ℘[t.periodPair] x + t.periodPair.quasiPeriod ⟨_, t.periodPair.ω₂_mem_lattice⟩ =
      iteratedLatticeSum 2 (-x) t := by
  have h := (t.hasSum_weierstrassP_periodPair_rows x).add t.hasSum_quasiPeriod_ω₂_periodPair
  rw [iteratedLatticeSum_def, ← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [sub_add_cancel, ← UpperHalfPlane.rowSum_neg, UpperHalfPlane.rowSum_def]
  refine tsum_congr fun m ↦ ?_
  rw [one_div]
  ring_nf

/-- For `k ≥ 3` Mathlib's shifted lattice sum at `x` is the lattice sum with shift `-x`. -/
theorem _root_.UpperHalfPlane.sumInvPow_periodPair_eq_iteratedLatticeSum
    (t : UpperHalfPlane) (x : ℂ) {k : ℕ} (hk : 3 ≤ k) :
    t.periodPair.sumInvPow x k = iteratedLatticeSum k (-x) t := by
  have ht : (t : ℂ).im ≠ 0 := t.im_ne_zero
  have hL : t.periodPair.lattice = (PeriodPair.ofReal 1 (t : ℂ) one_ne_zero ht).lattice := by
    rw [PeriodPair.lattice_ofReal, ofReal_one, PeriodPair.lattice, periodPair_ω₁, periodPair_ω₂,
      Set.pair_comm]
  rw [iteratedLatticeSum_eq_sumInvPow hk ht, neg_neg, PeriodPair.sumInvPow,
    PeriodPair.sumInvPow, hL]

/-- For `k ≥ 3` and `Im τ ≠ 0`, `δ_k(τ)` is the lattice sum `PeriodPair.G k` of `ℤ + ℤτ`. -/
theorem thetaDelta_eq_G (hk : 3 ≤ k) (hτ : τ.im ≠ 0) :
    thetaDelta k τ = (PeriodPair.ofReal 1 τ one_ne_zero hτ).G k := by
  rw [thetaDelta_def, iteratedLatticeSum_eq_sumInvPow hk hτ, neg_zero, PeriodPair.sumInvPow_zero]

/-- On the upper half-plane, `δ₂` is the Eisenstein series `G₂`. -/
theorem thetaDelta_two_eq_G2 (z : UpperHalfPlane) :
    thetaDelta 2 z = EisensteinSeries.G2 z := by
  rw [← UpperHalfPlane.quasiPeriod_ω₂_periodPair,
    ← (UpperHalfPlane.hasSum_quasiPeriod_ω₂_periodPair z).tsum_eq, thetaDelta_def,
    iteratedLatticeSum_def]
  refine tsum_congr fun n ↦ ?_
  simp [UpperHalfPlane.rowSum_def, one_div, add_comm]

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
  refine (summable_one_div_add_add_pow_iff (c := 2) (k := 2)).not.mpr (lt_irrefl 2)
    (.of_nonneg_of_le (fun _ ↦ by positivity)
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
  rw [norm_inv, norm_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (pow_pos hpos 2)]
  simpa [mul_pow] using pow_le_pow_left₀ hpos.le hle 2

/-! ### The duplication formula and DLMF 20.6.10 -/

/-- The lattice sum is unchanged under `c ↦ c + 1`. -/
@[simp]
theorem iteratedLatticeSum_add_one (k : ℕ) (c τ : ℂ) :
    iteratedLatticeSum k (c + 1) τ = iteratedLatticeSum k c τ := by
  simp only [iteratedLatticeSum_def]
  refine tsum_congr fun n ↦ ?_
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun m : ℤ ↦ ((m + n * τ + c) ^ k)⁻¹]
  refine tsum_congr fun m ↦ ?_
  rw [Equiv.coe_addRight]
  push_cast
  ring_nf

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
  rw [thetaAlpha_def, thetaDelta_def, thetaDelta_def]
  exact eq_sub_of_add_eq' h.symm

/-- **DLMF 20.6.10**: `β_k(τ) = 2^k γ_k(2τ) − γ_k(τ)` for `Im τ ≠ 0`. -/
theorem thetaBeta_eq_two_pow_mul_thetaGamma_sub (k : ℕ) (hτ : τ.im ≠ 0) :
    thetaBeta k τ = 2 ^ k * thetaGamma k (2 * τ) - thetaGamma k τ := by
  have h := two_pow_mul_iteratedLatticeSum k hτ (-τ / 2)
  rw [show 2 * (-τ / 2) = -(2 * τ) / 2 by ring,
    show -τ / 2 + 1 / 2 = -1 / 2 - τ / 2 + 1 by ring, iteratedLatticeSum_add_one] at h
  rw [thetaBeta_def, thetaGamma_def, thetaGamma_def]
  exact eq_sub_of_add_eq' h.symm

end TauCeti
