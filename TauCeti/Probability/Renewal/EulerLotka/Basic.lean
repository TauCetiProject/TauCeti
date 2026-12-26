/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecificLimits.InvPowSeries

/-!
# The discrete Euler-Lotka equation

A net maternity is a sequence `k : ℕ → ℝ` with `k s ≥ 0` and `k 0 = 0`: `k s` is the expected
number of daughters produced at age `s`. Its discrete Euler-Lotka equation is
`∑ k s * (ρ ^ s)⁻¹ = 1`, read as `HasSum (fun s => k s * (ρ ^ s)⁻¹) 1`, so that the convergence
of the series is part of the equation. It is the characteristic equation of the discrete renewal
equation `b t = g t + ∑ k s * b (t - s)` of the births, and a root `ρ` turns `k s * (ρ ^ s)⁻¹`
into a law on the positive integers.

The transform `F y = ∑' s, k s * (y ^ s)⁻¹` is continuous, tends to `k 0` at infinity and is
strictly decreasing on each half-line `[z, ∞)` of convergence
(`TauCeti.Analysis.SpecificLimits.InvPowSeries`). These facts give the unique positive root of
the Euler-Lotka equation, and, for summable `k`, its position relative to one and to the net
reproductive number `R₀ = ∑' s, k s`.

## Main statements

* `TauCeti.exists_pos_of_eulerLotka_root`: a root of the Euler-Lotka equation of a nonnegative
  `k` with `k 0 ≠ 1` gives an age `s ≠ 0` with `0 < k s`.
* `TauCeti.eulerLotka_root_unique`: the Euler-Lotka equation has at most one positive root.
* `TauCeti.exists_eulerLotka_root_ge`: convergence at `z > 0` to a value at least one gives a
  root `ρ ≥ z`.
* `TauCeti.existsUnique_eulerLotka_root`: if `k s ≥ 0`, `k 0 = 0` and the series converges at
  some `z > 0` to a value at least one, then the Euler-Lotka equation has exactly one positive
  root.
* `TauCeti.eulerLotka_root_compare`: for summable `k`, the root `ρ` and `R₀` lie on the same side
  of one, and if some age `s ≥ 2` is fertile and `R₀ ≠ 1`, then `ρ` lies strictly between one
  and `R₀`.

## References

* B. Boldin, O. Diekmann, J. A. J. Metz, *Population growth in discrete time: a renewal
  equation oriented survey*, J. Difference Equ. Appl. (2023); arXiv:2306.09193v2: §2.1
  ((2.1)-(2.8), Theorem 2.1, pp. 4-6).
-/

public section

open Filter Topology

namespace TauCeti

variable {k : ℕ → ℝ} {z : ℝ}

/-- A root of the Euler-Lotka equation of a nonnegative sequence `k` with `k 0 ≠ 1` gives a
fertile age `s ≠ 0`. -/
theorem exists_pos_of_eulerLotka_root (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 ≠ 1) {ρ : ℝ}
    (h : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) : ∃ s ≠ 0, 0 < k s := by
  by_contra hcon
  push Not at hcon
  have hfun : (fun s => k s * (ρ ^ s)⁻¹) = fun s => if s = 0 then k 0 else 0 := funext fun s => by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [hs, le_antisymm (hcon s hs) (hk s)]
  rw [hfun] at h
  exact hk0 (h.unique (hasSum_ite_eq 0 (k 0))).symm

/-- For `k` nonnegative with `k 0 = 0`, the discrete Euler-Lotka equation
`∑ k s * (ρ ^ s)⁻¹ = 1` has at most one positive root. -/
theorem eulerLotka_root_unique (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 = 0) {ρ ρ' : ℝ} (hρ : 0 < ρ)
    (h : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) (hρ' : 0 < ρ')
    (h' : HasSum (fun s => k s * (ρ' ^ s)⁻¹) 1) : ρ = ρ' := by
  have hm : Summable fun s => k s * (min ρ ρ' ^ s)⁻¹ := by
    rcases le_total ρ ρ' with hle | hle
    · simpa only [min_eq_left hle] using h.summable
    · simpa only [min_eq_right hle] using h'.summable
  refine (strictAntiOn_tsum_mul_inv_pow hk (exists_pos_of_eulerLotka_root hk (by simp [hk0]) h)
    (lt_min hρ hρ') hm).injOn (min_le_left ρ ρ') (min_le_right ρ ρ') ?_
  rw [h.tsum_eq, h'.tsum_eq]

/-- If `k 0 < 1` and the series `∑ k s * (z ^ s)⁻¹` converges at `z > 0` to a value at least
one, then the discrete Euler-Lotka equation `∑ k s * (ρ ^ s)⁻¹ = 1` has a root `ρ ≥ z`. -/
theorem exists_eulerLotka_root_ge (hk0 : k 0 < 1) (hz : 0 < z) {c : ℝ} (hc : 1 ≤ c)
    (h : HasSum (fun s => k s * (z ^ s)⁻¹) c) :
    ∃ ρ, z ≤ ρ ∧ HasSum (fun s => k s * (ρ ^ s)⁻¹) 1 := by
  obtain ⟨y, hy1, hzy⟩ := (((tendsto_tsum_mul_inv_pow_atTop hz h.summable).eventually_lt_const
    hk0).and (eventually_ge_atTop z)).exists
  have h1 : (1 : ℝ) ∈ Set.Icc (∑' s, k s * (y ^ s)⁻¹) (∑' s, k s * (z ^ s)⁻¹) :=
    ⟨hy1.le, hc.trans h.tsum_eq.ge⟩
  obtain ⟨ρ, hρ, hρ1⟩ := intermediate_value_Icc' hzy
    ((continuousOn_tsum_mul_inv_pow hz h.summable).mono Set.Icc_subset_Ici_self) h1
  exact ⟨ρ, hρ.1, (summable_mul_inv_pow_of_le hz hρ.1 h.summable).hasSum_iff.2 hρ1⟩

/-- The **discrete Euler-Lotka equation** has exactly one positive root: if `k s ≥ 0`,
`k 0 = 0`, and the series `∑ k s * (z ^ s)⁻¹` converges at some `z > 0` to a value at least
one, then exactly one `ρ > 0` satisfies `∑ k s * (ρ ^ s)⁻¹ = 1`. -/
theorem existsUnique_eulerLotka_root (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 = 0)
    (hz : ∃ z > 0, ∃ c ≥ 1, HasSum (fun s => k s * (z ^ s)⁻¹) c) :
    ∃! ρ : ℝ, 0 < ρ ∧ HasSum (fun s => k s * (ρ ^ s)⁻¹) 1 := by
  obtain ⟨z, hz, c, hc, h⟩ := hz
  obtain ⟨ρ, hzρ, hρ⟩ := exists_eulerLotka_root_ge (hk0.trans_lt one_pos) hz hc h
  exact ⟨ρ, ⟨hz.trans_le hzρ, hρ⟩, fun ρ' hρ' =>
    eulerLotka_root_unique hk hk0 hρ'.1 hρ'.2 (hz.trans_le hzρ) hρ⟩

/-- **The Euler-Lotka root and the net reproductive number.** Let `k` be nonnegative and summable
with `k 0 = 0`, and let `ρ > 0` satisfy `∑ k s * (ρ ^ s)⁻¹ = 1`. Then `ρ` and
`R₀ = ∑' s, k s` lie on the same side of one, and if some age `s ≥ 2` has `0 < k s`, then
`1 < R₀` gives `ρ < R₀` and `R₀ < 1` gives `R₀ < ρ`. -/
theorem eulerLotka_root_compare (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 = 0) (hR : Summable k) {ρ : ℝ}
    (hρ : 0 < ρ) (hEL : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) :
    (1 < ρ ↔ 1 < ∑' s, k s) ∧ (ρ = 1 ↔ ∑' s, k s = 1) ∧
      ((∃ s, 2 ≤ s ∧ 0 < k s) →
        (1 < ∑' s, k s → ρ < ∑' s, k s) ∧ (∑' s, k s < 1 → ∑' s, k s < ρ)) := by
  have h1 : HasSum (fun s => k s * ((1 : ℝ) ^ s)⁻¹) (∑' s, k s) := by
    simpa only [one_pow, inv_one, mul_one] using hR.hasSum
  have hm : Summable fun s => k s * (min ρ 1 ^ s)⁻¹ := by
    rcases le_total ρ 1 with hle | hle
    · simpa only [min_eq_left hle] using hEL.summable
    · simpa only [min_eq_right hle] using h1.summable
  have hanti := strictAntiOn_tsum_mul_inv_pow hk
    (exists_pos_of_eulerLotka_root hk (by simp [hk0]) hEL) (lt_min hρ one_pos) hm
  have hρD : ρ ∈ Set.Ici (min ρ 1) := min_le_left ρ 1
  have h1D : (1 : ℝ) ∈ Set.Ici (min ρ 1) := min_le_right ρ 1
  have hlt : ∑' s, k s * (ρ ^ s)⁻¹ < ∑' s, k s * ((1 : ℝ) ^ s)⁻¹ ↔ 1 < ρ :=
    hanti.lt_iff_gt hρD h1D
  have heq : ∑' s, k s * (ρ ^ s)⁻¹ = ∑' s, k s * ((1 : ℝ) ^ s)⁻¹ ↔ 1 = ρ :=
    hanti.eq_iff_eq hρD h1D
  rw [hEL.tsum_eq, h1.tsum_eq] at hlt heq
  refine ⟨hlt.symm, by rw [eq_comm, ← heq, eq_comm], fun hs => ⟨fun hR1 => ?_, fun hR1 => ?_⟩⟩
  · have hRD : ∑' s, k s ∈ Set.Ici (min ρ 1) := (min_le_right ρ 1).trans hR1.le
    have hF := tsum_mul_inv_pow_lt_tsum_mul_inv hk hk0 hR hs hR1
    rw [mul_inv_cancel₀ (one_pos.trans hR1).ne', ← hEL.tsum_eq] at hF
    exact (hanti.lt_iff_gt hRD hρD).1 hF
  · obtain ⟨s₀, hs₀, hks₀⟩ := hs
    have hR0 : 0 < ∑' s, k s := hR.tsum_pos hk s₀ hks₀
    by_contra hle
    have hRD : ∑' s, k s ∈ Set.Ici (min ρ 1) := (min_le_left ρ 1).trans (not_lt.1 hle)
    have hF := tsum_mul_inv_lt_tsum_mul_inv_pow hk hk0 ⟨s₀, hs₀, hks₀⟩ hR0 hR1
      (summable_mul_inv_pow_of_le hρ (not_lt.1 hle) hEL.summable)
    rw [mul_inv_cancel₀ hR0.ne', ← hEL.tsum_eq] at hF
    exact hle ((hanti.lt_iff_gt hρD hRD).1 hF)

end TauCeti
