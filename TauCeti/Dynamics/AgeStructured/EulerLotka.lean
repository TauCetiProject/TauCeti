/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.IntermediateValue

/-!
# The discrete Euler-Lotka equation

A net maternity is a sequence `k : ℕ → ℝ` with `k s ≥ 0` and `k 0 = 0`: `k s` is the expected
number of daughters produced at age `s`. Its discrete Euler-Lotka equation is
`∑ k s * (ρ ^ s)⁻¹ = 1`, read as `HasSum (fun s => k s * (ρ ^ s)⁻¹) 1`, so that the convergence
of the series is part of the equation.

This file studies the transform `F y = ∑' s, k s * (y ^ s)⁻¹` for real `y > 0`. The set of
`y > 0` where the series converges is upward closed. On `[z, ∞)`, for a point `z > 0` of
convergence, `F` is continuous and tends to `k 0` at infinity, and it is strictly decreasing
when `k` is nonnegative and some age `s ≠ 0` is fertile. These facts give the unique positive
root of the Euler-Lotka equation, and, for summable `k`, its position relative to one and to the
net reproductive number `R₀ = ∑' s, k s`.

## Main statements

* `TauCeti.summable_mul_inv_pow_of_le`: convergence at `z > 0` gives convergence at `y ≥ z`.
* `TauCeti.continuousOn_tsum_mul_inv_pow`: `F` is continuous on `Set.Ici z`.
* `TauCeti.tendsto_tsum_mul_inv_pow_atTop`: `F y → k 0` as `y → ∞`.
* `TauCeti.strictAntiOn_tsum_mul_inv_pow`: `F` is strictly decreasing on `Set.Ici z`.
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

variable {k : ℕ → ℝ} {y z : ℝ}

/-- For `0 < z ≤ y`, the term `a * (y ^ s)⁻¹` is at most `a * (z ^ s)⁻¹` in absolute value. -/
theorem abs_mul_inv_pow_le_of_le (a : ℝ) (hz : 0 < z) (hzy : z ≤ y) (s : ℕ) :
    |a * (y ^ s)⁻¹| ≤ |a * (z ^ s)⁻¹| := by
  have hy : 0 < y := hz.trans_le hzy
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hy s)),
    abs_of_pos (inv_pos.2 (pow_pos hz s))]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hz s) (pow_le_pow_left₀ hz.le hzy s))
    (abs_nonneg a)

/-- If the series `∑ k s * (z ^ s)⁻¹` converges at `z > 0`, then it converges at every
`y ≥ z`. -/
theorem summable_mul_inv_pow_of_le (hz : 0 < z) (hzy : z ≤ y)
    (h : Summable fun s => k s * (z ^ s)⁻¹) : Summable fun s => k s * (y ^ s)⁻¹ :=
  Summable.of_norm_bounded h.abs fun s => by
    simpa only [Real.norm_eq_abs] using abs_mul_inv_pow_le_of_le (k s) hz hzy s

/-- If the series `∑ k s * (z ^ s)⁻¹` converges at `z > 0`, then its sum is continuous in `y`
on `Set.Ici z`. -/
theorem continuousOn_tsum_mul_inv_pow (hz : 0 < z) (h : Summable fun s => k s * (z ^ s)⁻¹) :
    ContinuousOn (fun y => ∑' s, k s * (y ^ s)⁻¹) (Set.Ici z) := by
  refine continuousOn_tsum (f := fun s y => k s * (y ^ s)⁻¹) (fun s => ?_) h.abs
    fun s y hy => ?_
  · exact continuousOn_const.mul ((continuousOn_pow s).inv₀ fun y hy =>
      pow_ne_zero s (hz.trans_le (Set.mem_Ici.1 hy)).ne')
  · simpa only [Real.norm_eq_abs] using abs_mul_inv_pow_le_of_le (k s) hz (Set.mem_Ici.1 hy) s

/-- If the series `∑ k s * (z ^ s)⁻¹` converges at some `z > 0`, then its sum tends to `k 0` as
`y → ∞`. -/
theorem tendsto_tsum_mul_inv_pow_atTop (hz : 0 < z) (h : Summable fun s => k s * (z ^ s)⁻¹) :
    Tendsto (fun y => ∑' s, k s * (y ^ s)⁻¹) atTop (𝓝 (k 0)) := by
  have hlim : ∀ s, Tendsto (fun y : ℝ => k s * (y ^ s)⁻¹) atTop
      (𝓝 (if s = 0 then k s else 0)) := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simpa [hs] using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hs)).const_mul (k s)
  have hbound : ∀ᶠ y in atTop, ∀ s, ‖k s * (y ^ s)⁻¹‖ ≤ |k s * (z ^ s)⁻¹| :=
    (eventually_ge_atTop z).mono fun y hy s => by
      simpa only [Real.norm_eq_abs] using abs_mul_inv_pow_le_of_le (k s) hz hy s
  simpa only [tsum_ite_eq] using
    tendsto_tsum_of_dominated_convergence (f := fun y s => k s * (y ^ s)⁻¹) h.abs hlim hbound

/-- If `k` is nonnegative, some age `s ≠ 0` has `0 < k s`, and the series `∑ k s * (z ^ s)⁻¹`
converges at `z > 0`, then its sum is strictly decreasing in `y` on `Set.Ici z`. -/
theorem strictAntiOn_tsum_mul_inv_pow (hk : ∀ s, 0 ≤ k s) (hs : ∃ s ≠ 0, 0 < k s)
    (hz : 0 < z) (h : Summable fun s => k s * (z ^ s)⁻¹) :
    StrictAntiOn (fun y => ∑' s, k s * (y ^ s)⁻¹) (Set.Ici z) := by
  obtain ⟨s₀, hs₀, hks₀⟩ := hs
  intro x hx y _ hxy
  have hzx : z ≤ x := Set.mem_Ici.1 hx
  have hx0 : 0 < x := hz.trans_le hzx
  refine Summable.tsum_lt_tsum (i := s₀) (fun s => ?_) ?_
    (summable_mul_inv_pow_of_le hz (hzx.trans hxy.le) h) (summable_mul_inv_pow_of_le hz hzx h)
  · exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hx0 s) (pow_le_pow_left₀ hx0.le hxy.le s)) (hk s)
  · exact mul_lt_mul_of_pos_left
      (inv_strictAnti₀ (pow_pos hx0 s₀) (pow_lt_pow_left₀ hxy hx0.le hs₀)) hks₀

/-- If `k` is nonnegative with `k 0 = 0`, and `∑ k s * w s` has a nonzero sum, then some age
`s ≠ 0` has `0 < k s`. -/
theorem exists_ne_zero_pos_of_hasSum {w : ℕ → ℝ} {c : ℝ} (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 = 0)
    (h : HasSum (fun s => k s * w s) c) (hc : c ≠ 0) : ∃ s ≠ 0, 0 < k s := by
  by_contra hcon
  push Not at hcon
  have hzero : (fun s => k s * w s) = 0 := funext fun s => by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [hk0]
    · simp [le_antisymm (hcon s hs) (hk s)]
  rw [hzero] at h
  exact hc (h.unique hasSum_zero)

/-- If `k` is nonnegative and some age `s ≠ 0` has `0 < k s`, then the sum
`∑' s, k s * (y ^ s)⁻¹` is strictly decreasing in `y` on the set of `y > 0` where the series
converges. -/
theorem strictAntiOn_tsum_mul_inv_pow_setOfPred (hk : ∀ s, 0 ≤ k s) (hs : ∃ s ≠ 0, 0 < k s) :
    StrictAntiOn (fun y => ∑' s, k s * (y ^ s)⁻¹)
      {y | 0 < y ∧ Summable fun s => k s * (y ^ s)⁻¹} := fun _ hx _ _ hxy =>
  strictAntiOn_tsum_mul_inv_pow hk hs hx.1 hx.2 Set.self_mem_Ici (Set.mem_Ici.2 hxy.le) hxy

/-- For `k` nonnegative with `k 0 = 0`, the discrete Euler-Lotka equation
`∑ k s * (ρ ^ s)⁻¹ = 1` has at most one positive root. -/
theorem eulerLotka_root_unique (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 = 0) {ρ ρ' : ℝ} (hρ : 0 < ρ)
    (h : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) (hρ' : 0 < ρ')
    (h' : HasSum (fun s => k s * (ρ' ^ s)⁻¹) 1) : ρ = ρ' :=
  (strictAntiOn_tsum_mul_inv_pow_setOfPred hk
    (exists_ne_zero_pos_of_hasSum hk hk0 h one_ne_zero)).injOn ⟨hρ, h.summable⟩
    ⟨hρ', h'.summable⟩ (by rw [h.tsum_eq, h'.tsum_eq])

/-- If `k 0 = 0` and the series `∑ k s * (z ^ s)⁻¹` converges at `z > 0` to a value at least
one, then the discrete Euler-Lotka equation `∑ k s * (ρ ^ s)⁻¹ = 1` has a root `ρ ≥ z`. -/
theorem exists_eulerLotka_root_ge (hk0 : k 0 = 0) (hz : 0 < z) {c : ℝ} (hc : 1 ≤ c)
    (h : HasSum (fun s => k s * (z ^ s)⁻¹) c) :
    ∃ ρ, z ≤ ρ ∧ HasSum (fun s => k s * (ρ ^ s)⁻¹) 1 := by
  have hlim := tendsto_tsum_mul_inv_pow_atTop hz h.summable
  rw [hk0] at hlim
  obtain ⟨y, hy1, hzy⟩ := ((hlim.eventually_lt_const one_pos).and (eventually_ge_atTop z)).exists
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
  obtain ⟨ρ, hzρ, hρ⟩ := exists_eulerLotka_root_ge hk0 hz hc h
  exact ⟨ρ, ⟨hz.trans_le hzρ, hρ⟩, fun ρ' hρ' =>
    eulerLotka_root_unique hk hk0 hρ'.1 hρ'.2 (hz.trans_le hzρ) hρ⟩

/-- If `k` is nonnegative and summable with `k 0 = 0`, some age `s ≥ 2` has `0 < k s`, and
`1 < x`, then `∑' s, k s * (x ^ s)⁻¹ < (∑' s, k s) * x⁻¹`. -/
theorem tsum_mul_inv_pow_lt_tsum_mul_inv (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 = 0) (hR : Summable k)
    (hs : ∃ s, 2 ≤ s ∧ 0 < k s) {x : ℝ} (hx : 1 < x) :
    ∑' s, k s * (x ^ s)⁻¹ < (∑' s, k s) * x⁻¹ := by
  obtain ⟨s₀, hs₀, hks₀⟩ := hs
  have hx0 : 0 < x := one_pos.trans hx
  rw [← tsum_mul_right]
  refine Summable.tsum_lt_tsum (i := s₀) (fun s => ?_) ?_
    (summable_mul_inv_pow_of_le one_pos hx.le
      (by simpa only [one_pow, inv_one, mul_one] using hR))
    (hR.mul_right x⁻¹)
  · rcases eq_or_ne s 0 with rfl | hs
    · simp [hk0]
    · exact mul_le_mul_of_nonneg_left (inv_anti₀ hx0 (le_self_pow₀ hx.le hs)) (hk s)
  · exact mul_lt_mul_of_pos_left (inv_strictAnti₀ hx0 (lt_self_pow₀ hx hs₀)) hks₀

/-- If `k` is nonnegative with `k 0 = 0`, some age `s ≥ 2` has `0 < k s`, `0 < x < 1`, and
the series `∑ k s * (x ^ s)⁻¹` converges, then `(∑' s, k s) * x⁻¹ < ∑' s, k s * (x ^ s)⁻¹`. -/
theorem tsum_mul_inv_lt_tsum_mul_inv_pow (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 = 0)
    (hs : ∃ s, 2 ≤ s ∧ 0 < k s) {x : ℝ} (hx0 : 0 < x) (hx : x < 1)
    (hsx : Summable fun s => k s * (x ^ s)⁻¹) :
    (∑' s, k s) * x⁻¹ < ∑' s, k s * (x ^ s)⁻¹ := by
  obtain ⟨s₀, hs₀, hks₀⟩ := hs
  have hR : Summable k := Summable.of_nonneg_of_le hk (fun s => le_mul_of_one_le_right (hk s)
    ((one_le_inv₀ (pow_pos hx0 s)).2 (pow_le_one₀ hx0.le hx.le))) hsx
  rw [← tsum_mul_right]
  refine Summable.tsum_lt_tsum (i := s₀) (fun s => ?_) ?_ (hR.mul_right x⁻¹) hsx
  · rcases eq_or_ne s 0 with rfl | hs
    · simp [hk0]
    · exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hx0 s) (pow_le_of_le_one hx0.le hx.le hs)) (hk s)
  · exact mul_lt_mul_of_pos_left
      (inv_strictAnti₀ (pow_pos hx0 s₀) (pow_lt_self_of_lt_one₀ hx0 hx hs₀)) hks₀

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
  have hanti := strictAntiOn_tsum_mul_inv_pow_setOfPred hk
    (exists_ne_zero_pos_of_hasSum hk hk0 hEL one_ne_zero)
  have hρD : ρ ∈ {y | 0 < y ∧ Summable fun s => k s * (y ^ s)⁻¹} := ⟨hρ, hEL.summable⟩
  have h1D : (1 : ℝ) ∈ {y | 0 < y ∧ Summable fun s => k s * (y ^ s)⁻¹} := ⟨one_pos, h1.summable⟩
  have hlt : ∑' s, k s * (ρ ^ s)⁻¹ < ∑' s, k s * ((1 : ℝ) ^ s)⁻¹ ↔ 1 < ρ :=
    hanti.lt_iff_gt hρD h1D
  have heq : ∑' s, k s * (ρ ^ s)⁻¹ = ∑' s, k s * ((1 : ℝ) ^ s)⁻¹ ↔ 1 = ρ :=
    hanti.eq_iff_eq hρD h1D
  rw [hEL.tsum_eq, h1.tsum_eq] at hlt heq
  refine ⟨hlt.symm, by rw [eq_comm, ← heq, eq_comm], fun hs => ⟨fun hR1 => ?_, fun hR1 => ?_⟩⟩
  · have hRD : ∑' s, k s ∈ {y | 0 < y ∧ Summable fun s => k s * (y ^ s)⁻¹} :=
      ⟨one_pos.trans hR1, summable_mul_inv_pow_of_le one_pos hR1.le h1.summable⟩
    have hF := tsum_mul_inv_pow_lt_tsum_mul_inv hk hk0 hR hs hR1
    rw [mul_inv_cancel₀ (one_pos.trans hR1).ne', ← hEL.tsum_eq] at hF
    exact (hanti.lt_iff_gt hRD hρD).1 hF
  · obtain ⟨s₀, hs₀, hks₀⟩ := hs
    have hR0 : 0 < ∑' s, k s := hR.tsum_pos hk s₀ hks₀
    by_contra hle
    have hRD : ∑' s, k s ∈ {y | 0 < y ∧ Summable fun s => k s * (y ^ s)⁻¹} :=
      ⟨hR0, summable_mul_inv_pow_of_le hρ (not_lt.1 hle) hEL.summable⟩
    have hF := tsum_mul_inv_lt_tsum_mul_inv_pow hk hk0 ⟨s₀, hs₀, hks₀⟩ hR0 hR1 hRD.2
    rw [mul_inv_cancel₀ hR0.ne', ← hEL.tsum_eq] at hF
    exact hle ((hanti.lt_iff_gt hρD hRD).1 hF)

end TauCeti
