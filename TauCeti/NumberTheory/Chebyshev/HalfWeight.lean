/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.NumberTheory.PrimeCounting.RiemannPrimeCount

import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Half-weight prime-counting functions

The explicit formula for `ψ` and the explicit bounds proved from it (Schoenfeld, Büthe) concern
the *half-weight* versions of the prime-counting step functions, which give weight `1 / 2` to a
jump at the endpoint. For `f : ℕ → ℝ` and real `x` put `w_x(n) = 1 / 2` if `n = x` and
`w_x(n) = 1` if `n < x`, and define `TauCeti.halfWeightSum f x = ∑_{0 < n ≤ x} w_x(n) f(n)`.
Its four instances are
`ψ₀(x) = ∑ w_x(n) Λ(n)`, `θ₀(x) = ∑_p w_x(p) log p`, `π₀(x) = ∑_p w_x(p)` and
`π*₀(x) = ∑ w_x(n) Λ(n) / log n`.

Each half-weight function is the average of the step function and its left limit,
`F₀(x) = (F(x) + F(x⁻))/2` for every real `x`. Hence `F₀` agrees with `F` away from the integers,
`F - F₀` is half the jump of `F` at `x`, and a bound `|F(y) - G(y)| ≤ B(y)` on a range `(a, x]`,
with `G` and `B` continuous from the left at `x`, also holds for `F₀(x)`: every bound on an open
range for `ψ`, `θ`, `π` or `π*` holds for its half-weight version. Abel summation for `π*` gives
`π*₀(x) = ψ₀(x) / log x + ∫₂ˣ ψ(t) / (t log² t) dt` for `x ≥ 2`.

## Main definitions

* `TauCeti.halfWeightSum`: the summatory function of `f : ℕ → ℝ` with the endpoint term halved.
* `TauCeti.psiHalf`, `TauCeti.thetaHalf`, `TauCeti.primeCountingHalf`,
  `TauCeti.riemannPrimeCountHalf`: the half-weight versions of `ψ`, `θ`, `π` and `π*`.

## Main results

* `TauCeti.halfWeightSum_eq_add_leftLim_div_two`: `F₀(x) = (F(x) + F(x⁻))/2`, and its instances
  `TauCeti.psiHalf_eq_add_leftLim_div_two` and so on.
* `TauCeti.abs_halfWeightSum_sub_le`: a bound on `(a, x]` for the step function passes to the
  half-weight sum at `x`, and its instances `TauCeti.abs_psiHalf_sub_le` and so on.
* `TauCeti.psi_sub_psiHalf_le`, `TauCeti.primeCounting_sub_primeCountingHalf_le`: the bounds
  `0 ≤ ψ(x) - ψ₀(x) ≤ (log x)/2` for `x ≥ 1` and `0 ≤ π(x) - π₀(x) ≤ 1/2`.
* `TauCeti.riemannPrimeCountHalf_eq_psiHalf_div_log_add_integral`: Abel summation for `π*₀`.

## References

* J. Büthe, *Estimating π(x) and related functions under partial RH assumptions*, Math. Comp. 85
  (2016), Theorem 2, for the normalisation by half weights.
-/

public section

open Finset Filter Real Topology
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace TauCeti

/-! ### The summatory function and its left limit -/

section LeftLim

variable {M : Type*} [AddCommMonoid M] [TopologicalSpace M]

/-- Just to the left of `x`, the integer part is `⌈x⌉₊ - 1`. -/
private theorem eventually_floor_eq_ceil_sub_one (x : ℝ) :
    ∀ᶠ y in 𝓝[<] x, ⌊y⌋₊ = ⌈x⌉₊ - 1 := by
  rcases le_or_gt x 0 with hx | hx
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Nat.floor_of_nonpos ((Set.mem_Iio.mp hy).le.trans hx), Nat.ceil_eq_zero.mpr hx]
  · have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
    have hm : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := by
      rw [Nat.cast_sub h1, Nat.cast_one, sub_lt_iff_lt_add]
      exact Nat.ceil_lt_add_one hx.le
    filter_upwards [Ioo_mem_nhdsLT hm] with y ⟨hy1, hy2⟩
    rw [Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hy1.le)]
    refine ⟨hy1.le, ?_⟩
    rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
    exact hy2.trans_le (Nat.le_ceil x)

private theorem filter_natCast_lt_eq (x : ℝ) :
    {n ∈ Ioc 0 ⌊x⌋₊ | ((n : ℕ) : ℝ) < x} = Ioc 0 (⌈x⌉₊ - 1) := by
  ext n
  simp only [mem_filter, mem_Ioc, ← Nat.lt_ceil]
  constructor
  · rintro ⟨⟨h0, -⟩, h⟩
    omega
  · rintro ⟨h0, h⟩
    exact ⟨⟨h0, Nat.le_floor (Nat.lt_ceil.mp (by omega)).le⟩, by omega⟩

/-- The summatory function `y ↦ ∑_{0 < n ≤ y} f(n)` tends, from the left of `x`, to the sum over
`0 < n < x`. -/
theorem tendsto_sum_Ioc_floor_nhdsLT (f : ℕ → M) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, f n) (𝓝[<] x)
      (𝓝 (∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ℝ) < x, f n)) := by
  rw [filter_natCast_lt_eq]
  exact tendsto_const_nhds.congr'
    ((eventually_floor_eq_ceil_sub_one x).mono fun y hy ↦ by simp only [hy])

/-- The left limit at `x` of the summatory function `y ↦ ∑_{0 < n ≤ y} f(n)` is the sum over
`0 < n < x`. -/
theorem leftLim_sum_Ioc_floor [T2Space M] (f : ℕ → M) (x : ℝ) :
    Function.leftLim (fun y : ℝ ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, f n) x =
      ∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ℝ) < x, f n :=
  leftLim_eq_of_tendsto (tendsto_sum_Ioc_floor_nhdsLT f x)

end LeftLim

/-! ### The half-weight sum -/

/-- The **half-weight sum** `∑_{0 < n ≤ x} w_x(n) f(n)`, where `w_x(n) = 1 / 2` if `n = x` and
`w_x(n) = 1` if `n < x`: the summatory function of `f` with the term at an integer endpoint
halved. -/
noncomputable def halfWeightSum (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, (if ((n : ℕ) : ℝ) = x then 1 / 2 else 1) * f n

theorem halfWeightSum_def (f : ℕ → ℝ) (x : ℝ) :
    halfWeightSum f x = ∑ n ∈ Ioc 0 ⌊x⌋₊, (if ((n : ℕ) : ℝ) = x then 1 / 2 else 1) * f n := (rfl)

variable (f : ℕ → ℝ)

/-- The half-weight sum is the summatory function less half the term at the endpoint. -/
theorem halfWeightSum_eq_sum_sub (x : ℝ) :
    halfWeightSum f x =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, f n - (∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ℝ) = x, f n) / 2 := by
  rw [halfWeightSum_def, sum_filter, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> ring

/-- At a positive integer `n` the half-weight sum is `∑_{0 < k ≤ n} f(k) - f(n) / 2`. -/
theorem halfWeightSum_natCast {n : ℕ} (hn : n ≠ 0) :
    halfWeightSum f n = ∑ k ∈ Ioc 0 n, f k - f n / 2 := by
  have hJ : {k ∈ Ioc 0 n | ((k : ℕ) : ℝ) = n} = {n} := by
    ext k
    simp only [mem_filter, mem_Ioc, Nat.cast_inj, mem_singleton]
    constructor
    · exact fun h ↦ h.2
    · rintro rfl
      exact ⟨⟨Nat.pos_of_ne_zero hn, le_rfl⟩, rfl⟩
  rw [halfWeightSum_eq_sum_sub, Nat.floor_natCast, hJ, sum_singleton]

/-- Away from the nonnegative integers the half-weight sum is the summatory function. -/
theorem halfWeightSum_of_natCast_floor_ne {x : ℝ} (hx : (⌊x⌋₊ : ℝ) ≠ x) :
    halfWeightSum f x = ∑ n ∈ Ioc 0 ⌊x⌋₊, f n := by
  rw [halfWeightSum_eq_sum_sub,
    filter_false_of_mem fun n _ h ↦ hx (by rw [← h, Nat.floor_natCast]), sum_empty, zero_div,
    sub_zero]

/-- **The half-weight sum is the average of the step function and its left limit**:
`F₀(x) = (F(x) + F(x⁻))/2` for `F(y) = ∑_{0 < n ≤ y} f(n)` and every real `x`. -/
theorem halfWeightSum_eq_add_leftLim_div_two (x : ℝ) :
    halfWeightSum f x = (∑ n ∈ Ioc 0 ⌊x⌋₊, f n +
      Function.leftLim (fun y : ℝ ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, f n) x) / 2 := by
  have hsplit := sum_filter_add_sum_filter_not (Ioc 0 ⌊x⌋₊) (fun n : ℕ ↦ ((n : ℕ) : ℝ) = x) f
  have hlt : {n ∈ Ioc 0 ⌊x⌋₊ | ¬((n : ℕ) : ℝ) = x} = {n ∈ Ioc 0 ⌊x⌋₊ | ((n : ℕ) : ℝ) < x} := by
    refine filter_congr fun n hn ↦ ⟨fun h ↦ lt_of_le_of_ne ?_ h, ne_of_lt⟩
    obtain ⟨h0, hle⟩ := mem_Ioc.mp hn
    exact (Nat.le_floor_iff' h0.ne').mp hle
  rw [halfWeightSum_eq_sum_sub, leftLim_sum_Ioc_floor, ← hlt]
  linarith

/-- **Bounds pass to the half-weight sum**: if `|F(y) - G(y)| ≤ B(y)` for every `y ∈ (a, x]`,
where `F(y) = ∑_{0 < n ≤ y} f(n)` and `G`, `B` are continuous from the left at `x`, then
`|F₀(x) - G(x)| ≤ B(x)`. In particular a bound on an open interval for `F` holds there for `F₀`. -/
theorem abs_halfWeightSum_sub_le {G B : ℝ → ℝ} {a x : ℝ} (ha : a < x)
    (h : ∀ y ∈ Set.Ioc a x, |∑ n ∈ Ioc 0 ⌊y⌋₊, f n - G y| ≤ B y)
    (hG : ContinuousWithinAt G (Set.Iio x) x) (hB : ContinuousWithinAt B (Set.Iio x) x) :
    |halfWeightSum f x - G x| ≤ B x := by
  set S : ℝ → ℝ := fun y ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, f n
  have hS : Tendsto S (𝓝[<] x) (𝓝 (Function.leftLim S x)) := by
    rw [leftLim_sum_Ioc_floor]
    exact tendsto_sum_Ioc_floor_nhdsLT f x
  -- The bound at the points just left of `x` passes to the left limit.
  have hL : |Function.leftLim S x - G x| - B x ≤ 0 :=
    le_of_tendsto (((hS.sub hG).abs).sub hB) <| by
      filter_upwards [Ioo_mem_nhdsLT ha] with y hy
      exact sub_nonpos.mpr (h y (Set.Ioo_subset_Ioc_self hy))
  have hx := h x ⟨ha, le_rfl⟩
  rw [halfWeightSum_eq_add_leftLim_div_two]
  rw [sub_nonpos, abs_le] at hL
  rw [abs_le] at hx ⊢
  constructor <;> linarith [hL.1, hL.2, hx.1, hx.2]

variable {f}

/-- The half-weight sum of a function nonnegative at `⌊x⌋₊` is at most the summatory function. -/
theorem halfWeightSum_le_sum {x : ℝ} (hf : 0 ≤ f ⌊x⌋₊) :
    halfWeightSum f x ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, f n := by
  rw [halfWeightSum_eq_sum_sub, sub_le_self_iff]
  refine div_nonneg (sum_nonneg fun n hn ↦ ?_) zero_le_two
  rwa [← (mem_filter.mp hn).2, Nat.floor_natCast] at hf

/-- The summatory function exceeds the half-weight sum by at most half the term at `⌊x⌋₊`. -/
theorem sum_sub_halfWeightSum_le {x : ℝ} (hf : 0 ≤ f ⌊x⌋₊) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, f n - halfWeightSum f x ≤ f ⌊x⌋₊ / 2 := by
  rw [halfWeightSum_eq_sum_sub, sub_sub_cancel]
  gcongr
  rcases subset_singleton_iff.mp (show {n ∈ Ioc 0 ⌊x⌋₊ | ((n : ℕ) : ℝ) = x} ⊆ {⌊x⌋₊} from
    fun n hn ↦ by rw [mem_singleton, ← (mem_filter.mp hn).2, Nat.floor_natCast]) with h | h
  · rw [h, sum_empty]
    exact hf
  · rw [h, sum_singleton]

/-! ### The half-weight Chebyshev functions -/

/-- The **half-weight Chebyshev function** `ψ₀(x) = ∑_{0 < n ≤ x} w_x(n) Λ(n)`, which gives weight
`1 / 2` to a prime power at `n = x`. -/
noncomputable def psiHalf (x : ℝ) : ℝ :=
  halfWeightSum (fun n ↦ Λ n) x

theorem psiHalf_def (x : ℝ) : psiHalf x = halfWeightSum (fun n ↦ Λ n) x := (rfl)

private theorem psi_eq_fun_sum : ψ = fun y ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n :=
  funext fun y ↦ by rw [Chebyshev.psi]

/-- `ψ₀(x) = (ψ(x) + ψ(x⁻))/2` for every real `x`. -/
theorem psiHalf_eq_add_leftLim_div_two (x : ℝ) :
    psiHalf x = (ψ x + Function.leftLim ψ x) / 2 := by
  rw [psi_eq_fun_sum, psiHalf_def, halfWeightSum_eq_add_leftLim_div_two]

/-- `ψ₀(n) = ψ(n) - Λ(n) / 2` at every natural number `n`. -/
theorem psiHalf_natCast (n : ℕ) : psiHalf n = ψ n - Λ n / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [psiHalf_def, halfWeightSum_def]
  · rw [psiHalf_def, halfWeightSum_natCast _ hn, Chebyshev.psi, Nat.floor_natCast]

theorem psiHalf_of_natCast_floor_ne {x : ℝ} (hx : (⌊x⌋₊ : ℝ) ≠ x) : psiHalf x = ψ x := by
  rw [psiHalf_def, halfWeightSum_of_natCast_floor_ne _ hx, Chebyshev.psi]

theorem psiHalf_le_psi (x : ℝ) : psiHalf x ≤ ψ x := by
  rw [psiHalf_def, Chebyshev.psi]
  exact halfWeightSum_le_sum ArithmeticFunction.vonMangoldt_nonneg

private theorem log_floor_le_log {x : ℝ} (hx : 1 ≤ x) : log ⌊x⌋₊ ≤ log x := by
  rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h | h
  · rw [h, Nat.cast_zero, log_zero]
    exact log_nonneg hx
  · exact log_le_log (Nat.cast_pos.mpr h) (Nat.floor_le (by linarith))

/-- `ψ(x) - ψ₀(x) ≤ (log x)/2` for `x ≥ 1`: the jump of `ψ` at `x` is `Λ(x) ≤ log x`. -/
theorem psi_sub_psiHalf_le {x : ℝ} (hx : 1 ≤ x) : ψ x - psiHalf x ≤ log x / 2 := by
  rw [psiHalf_def, Chebyshev.psi]
  refine (sum_sub_halfWeightSum_le ArithmeticFunction.vonMangoldt_nonneg).trans ?_
  gcongr
  exact ArithmeticFunction.vonMangoldt_le_log.trans (log_floor_le_log hx)

/-- A bound `|ψ(y) - G(y)| ≤ B(y)` on `(a, x]`, with `G` and `B` continuous from the left at `x`,
holds for `ψ₀(x)`. -/
theorem abs_psiHalf_sub_le {G B : ℝ → ℝ} {a x : ℝ} (ha : a < x)
    (h : ∀ y ∈ Set.Ioc a x, |ψ y - G y| ≤ B y)
    (hG : ContinuousWithinAt G (Set.Iio x) x) (hB : ContinuousWithinAt B (Set.Iio x) x) :
    |psiHalf x - G x| ≤ B x := by
  rw [psi_eq_fun_sum] at h
  exact abs_halfWeightSum_sub_le _ ha h hG hB

/-- The **half-weight Chebyshev function** `θ₀(x) = ∑_{p ≤ x} w_x(p) log p`, which gives weight
`1 / 2` to a prime at `p = x`. -/
noncomputable def thetaHalf (x : ℝ) : ℝ :=
  halfWeightSum (fun n ↦ if n.Prime then log n else 0) x

theorem thetaHalf_def (x : ℝ) :
    thetaHalf x = halfWeightSum (fun n ↦ if n.Prime then log n else 0) x := (rfl)

private theorem theta_eq_sum (x : ℝ) :
    θ x = ∑ n ∈ Ioc 0 ⌊x⌋₊, if n.Prime then log n else 0 := by
  rw [Chebyshev.theta, sum_filter]

private theorem theta_eq_fun_sum :
    θ = fun y ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, if n.Prime then log n else 0 :=
  funext theta_eq_sum

/-- `θ₀(x) = (θ(x) + θ(x⁻))/2` for every real `x`. -/
theorem thetaHalf_eq_add_leftLim_div_two (x : ℝ) :
    thetaHalf x = (θ x + Function.leftLim θ x) / 2 := by
  rw [theta_eq_fun_sum, thetaHalf_def, halfWeightSum_eq_add_leftLim_div_two]

/-- `θ₀(n) = θ(n) - (log n) / 2` if `n` is prime, and `θ₀(n) = θ(n)` otherwise. -/
theorem thetaHalf_natCast (n : ℕ) :
    thetaHalf n = θ n - (if n.Prime then log n else 0) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [thetaHalf_def, halfWeightSum_def]
  · rw [thetaHalf_def, halfWeightSum_natCast _ hn, theta_eq_sum, Nat.floor_natCast]

theorem thetaHalf_of_natCast_floor_ne {x : ℝ} (hx : (⌊x⌋₊ : ℝ) ≠ x) : thetaHalf x = θ x := by
  rw [thetaHalf_def, halfWeightSum_of_natCast_floor_ne _ hx, theta_eq_fun_sum]

private theorem ite_prime_log_nonneg (n : ℕ) : 0 ≤ if n.Prime then log n else 0 := by
  split_ifs
  exacts [log_natCast_nonneg n, le_rfl]

theorem thetaHalf_le_theta (x : ℝ) : thetaHalf x ≤ θ x := by
  rw [thetaHalf_def, theta_eq_fun_sum]
  exact halfWeightSum_le_sum (ite_prime_log_nonneg _)

/-- `θ(x) - θ₀(x) ≤ (log x)/2` for `x ≥ 1`. -/
theorem theta_sub_thetaHalf_le {x : ℝ} (hx : 1 ≤ x) : θ x - thetaHalf x ≤ log x / 2 := by
  rw [thetaHalf_def, theta_eq_fun_sum]
  refine (sum_sub_halfWeightSum_le (ite_prime_log_nonneg _)).trans ?_
  gcongr
  refine le_trans ?_ (log_floor_le_log hx)
  split_ifs
  exacts [le_rfl, log_natCast_nonneg _]

/-- A bound `|θ(y) - G(y)| ≤ B(y)` on `(a, x]`, with `G` and `B` continuous from the left at `x`,
holds for `θ₀(x)`. -/
theorem abs_thetaHalf_sub_le {G B : ℝ → ℝ} {a x : ℝ} (ha : a < x)
    (h : ∀ y ∈ Set.Ioc a x, |θ y - G y| ≤ B y)
    (hG : ContinuousWithinAt G (Set.Iio x) x) (hB : ContinuousWithinAt B (Set.Iio x) x) :
    |thetaHalf x - G x| ≤ B x := by
  rw [theta_eq_fun_sum] at h
  exact abs_halfWeightSum_sub_le _ ha h hG hB

/-! ### The half-weight prime counts -/

/-- The **half-weight prime-counting function** `π₀(x) = ∑_{p ≤ x} w_x(p)`, which counts a prime
at `p = x` with weight `1 / 2`. -/
noncomputable def primeCountingHalf (x : ℝ) : ℝ :=
  halfWeightSum (fun n ↦ if n.Prime then 1 else 0) x

theorem primeCountingHalf_def (x : ℝ) :
    primeCountingHalf x = halfWeightSum (fun n ↦ if n.Prime then 1 else 0) x := (rfl)

private theorem primeCounting_eq_fun_sum :
    (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ)) =
      fun y ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, if n.Prime then 1 else 0 :=
  funext fun y ↦ by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero, card_eq_sum_ones,
      Nat.cast_sum, sum_filter, Nat.cast_one]

private theorem primeCounting_eq_sum (x : ℝ) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) = ∑ n ∈ Ioc 0 ⌊x⌋₊, if n.Prime then 1 else 0 :=
  congrFun primeCounting_eq_fun_sum x

/-- `π₀(x) = (π(x) + π(x⁻))/2` for every real `x`, where `π(x) = π(⌊x⌋₊)`. -/
theorem primeCountingHalf_eq_add_leftLim_div_two (x : ℝ) :
    primeCountingHalf x = (Nat.primeCounting ⌊x⌋₊ +
      Function.leftLim (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ)) x) / 2 := by
  rw [primeCounting_eq_fun_sum, primeCounting_eq_sum, primeCountingHalf_def,
    halfWeightSum_eq_add_leftLim_div_two]

/-- `π₀(n) = π(n) - 1 / 2` if `n` is prime, and `π₀(n) = π(n)` otherwise. -/
theorem primeCountingHalf_natCast (n : ℕ) :
    primeCountingHalf n = Nat.primeCounting n - (if n.Prime then 1 else 0) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [primeCountingHalf_def, halfWeightSum_def, Nat.not_prime_zero]
  · rw [primeCountingHalf_def, halfWeightSum_natCast _ hn, ← Nat.floor_natCast (R := ℝ) n,
      primeCounting_eq_sum, Nat.floor_natCast]

theorem primeCountingHalf_of_natCast_floor_ne {x : ℝ} (hx : (⌊x⌋₊ : ℝ) ≠ x) :
    primeCountingHalf x = Nat.primeCounting ⌊x⌋₊ := by
  rw [primeCountingHalf_def, halfWeightSum_of_natCast_floor_ne _ hx, primeCounting_eq_sum]

private theorem ite_prime_one_nonneg (n : ℕ) : (0 : ℝ) ≤ if n.Prime then 1 else 0 := by
  split_ifs
  exacts [zero_le_one, le_rfl]

theorem primeCountingHalf_le_primeCounting (x : ℝ) :
    primeCountingHalf x ≤ Nat.primeCounting ⌊x⌋₊ := by
  rw [primeCountingHalf_def, primeCounting_eq_sum]
  exact halfWeightSum_le_sum (ite_prime_one_nonneg _)

/-- `π(x) - π₀(x) ≤ 1/2` for every real `x`. -/
theorem primeCounting_sub_primeCountingHalf_le (x : ℝ) :
    Nat.primeCounting ⌊x⌋₊ - primeCountingHalf x ≤ 1 / 2 := by
  rw [primeCountingHalf_def, primeCounting_eq_sum]
  refine (sum_sub_halfWeightSum_le (ite_prime_one_nonneg _)).trans ?_
  gcongr
  split_ifs
  exacts [le_rfl, zero_le_one]

/-- A bound `|π(y) - G(y)| ≤ B(y)` on `(a, x]`, with `G` and `B` continuous from the left at `x`,
holds for `π₀(x)`. -/
theorem abs_primeCountingHalf_sub_le {G B : ℝ → ℝ} {a x : ℝ} (ha : a < x)
    (h : ∀ y ∈ Set.Ioc a x, |(Nat.primeCounting ⌊y⌋₊ : ℝ) - G y| ≤ B y)
    (hG : ContinuousWithinAt G (Set.Iio x) x) (hB : ContinuousWithinAt B (Set.Iio x) x) :
    |primeCountingHalf x - G x| ≤ B x := by
  simp only [primeCounting_eq_sum] at h
  exact abs_halfWeightSum_sub_le _ ha h hG hB

/-- The **half-weight Riemann prime count** `π*₀(x) = ∑_{0 < n ≤ x} w_x(n) Λ(n) / log n`, which
counts a prime power `p ^ k = x` with weight `1 / (2k)`. -/
noncomputable def riemannPrimeCountHalf (x : ℝ) : ℝ :=
  halfWeightSum (fun n ↦ Λ n / log n) x

theorem riemannPrimeCountHalf_def (x : ℝ) :
    riemannPrimeCountHalf x = halfWeightSum (fun n ↦ Λ n / log n) x := (rfl)

private theorem riemannPrimeCount_eq_fun_sum :
    riemannPrimeCount = fun y ↦ ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n / log n :=
  funext riemannPrimeCount_def

/-- `π*₀(x) = (π*(x) + π*(x⁻))/2` for every real `x`. -/
theorem riemannPrimeCountHalf_eq_add_leftLim_div_two (x : ℝ) :
    riemannPrimeCountHalf x = (riemannPrimeCount x + Function.leftLim riemannPrimeCount x) / 2 := by
  rw [riemannPrimeCount_eq_fun_sum, riemannPrimeCountHalf_def,
    halfWeightSum_eq_add_leftLim_div_two]

/-- `π*₀(n) = π*(n) - Λ(n) / (2 log n)`: at `n = p ^ k` the jump `1 / k` is halved. -/
theorem riemannPrimeCountHalf_natCast (n : ℕ) :
    riemannPrimeCountHalf n = riemannPrimeCount n - Λ n / log n / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [riemannPrimeCountHalf_def, halfWeightSum_def, riemannPrimeCount_def]
  · rw [riemannPrimeCountHalf_def, halfWeightSum_natCast _ hn, riemannPrimeCount_def,
      Nat.floor_natCast]

theorem riemannPrimeCountHalf_of_natCast_floor_ne {x : ℝ} (hx : (⌊x⌋₊ : ℝ) ≠ x) :
    riemannPrimeCountHalf x = riemannPrimeCount x := by
  rw [riemannPrimeCountHalf_def, halfWeightSum_of_natCast_floor_ne _ hx, riemannPrimeCount_def]

theorem riemannPrimeCountHalf_le_riemannPrimeCount (x : ℝ) :
    riemannPrimeCountHalf x ≤ riemannPrimeCount x := by
  rw [riemannPrimeCountHalf_def, riemannPrimeCount_def]
  exact halfWeightSum_le_sum (ArithmeticFunction.vonMangoldt.div_log_nonneg _)

/-- `π*(x) - π*₀(x) ≤ 1/2` for every real `x`. -/
theorem riemannPrimeCount_sub_riemannPrimeCountHalf_le (x : ℝ) :
    riemannPrimeCount x - riemannPrimeCountHalf x ≤ 1 / 2 := by
  rw [riemannPrimeCountHalf_def, riemannPrimeCount_def]
  refine (sum_sub_halfWeightSum_le (ArithmeticFunction.vonMangoldt.div_log_nonneg _)).trans ?_
  gcongr
  exact ArithmeticFunction.vonMangoldt.div_log_le_one _

/-- A bound `|π*(y) - G(y)| ≤ B(y)` on `(a, x]`, with `G` and `B` continuous from the left at `x`,
holds for `π*₀(x)`. -/
theorem abs_riemannPrimeCountHalf_sub_le {G B : ℝ → ℝ} {a x : ℝ} (ha : a < x)
    (h : ∀ y ∈ Set.Ioc a x, |riemannPrimeCount y - G y| ≤ B y)
    (hG : ContinuousWithinAt G (Set.Iio x) x) (hB : ContinuousWithinAt B (Set.Iio x) x) :
    |riemannPrimeCountHalf x - G x| ≤ B x := by
  rw [riemannPrimeCount_eq_fun_sum] at h
  exact abs_halfWeightSum_sub_le _ ha h hG hB

/-- **Abel summation for the half-weight Riemann prime count**: for `x ≥ 2`,
`π*₀(x) = ψ₀(x) / log x + ∫₂ˣ ψ(t) / (t log² t) dt`. At `x = p ^ k` both `π*` and `ψ / log`
jump by `1 / k`, so halving the jumps preserves the identity for `π*` and `ψ`. -/
theorem riemannPrimeCountHalf_eq_psiHalf_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    riemannPrimeCountHalf x = psiHalf x / log x + ∫ t in 2..x, ψ t / (t * log t ^ 2) := by
  have hJ : ∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ℝ) = x, Λ n / log n =
      (∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ℝ) = x, Λ n) / log x := by
    rw [sum_div]
    exact sum_congr rfl fun n hn ↦ by rw [(mem_filter.mp hn).2]
  rw [riemannPrimeCountHalf_def, psiHalf_def, halfWeightSum_eq_sum_sub, halfWeightSum_eq_sum_sub,
    ← riemannPrimeCount_def, riemannPrimeCount_eq_psi_div_log_add_integral hx, ← Chebyshev.psi, hJ]
  ring

end TauCeti
