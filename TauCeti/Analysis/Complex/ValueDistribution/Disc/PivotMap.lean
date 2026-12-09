/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.LogDeriv
public import TauCeti.Analysis.Complex.ValueDistribution.Disc.Characteristic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Meromorphic.Basic

/-!
# The pivot rational function `x ^ N / (x ^ N - 1)`

For `N : ℕ` the pivot `p_N(x) = x ^ N / (x ^ N - 1)` is the rational function whose poles are the
`N`-th roots of unity. It is the auxiliary function in the proof of uniform mean-growth bounds for
the universal covering `F` of the plane minus the `N`-th roots of unity, where it compares the
characteristic of `F` with `N` times itself in two ways. On the one hand, on a disc, the disc-local
characteristics of `f ^ N`, of `1 / (f ^ N - 1)` and of `p_N ∘ f` differ by absolute constants
whenever `f` vanishes at the centre, so `T(r, p_N ∘ f)` is at least `N T(r, f) - log 4`. On the
other hand, the chain identity writes `p_N ∘ f` as `f / (N f')` times the logarithmic derivative of
`1 - f ^ N`, which the lemma on the logarithmic derivative bounds from above.

The pivot is totalized by Lean's division, so `pivotMap N x = 0` when `x ^ N = 1`; this value is
not the analytic continuation, the roots of unity being simple poles. Every analytic statement
keeps the guard `x ^ N ≠ 1`.

## Main definitions and results

* `TauCeti.pivotMap N x`: the pivot `x ^ N / (x ^ N - 1)`.
* `TauCeti.pivotMap_eq_one_add`: `p_N = 1 + 1 / (x ^ N - 1)` off the roots of unity.
* `TauCeti.pivotMap_eq_div_mul_sum`: the partial-fraction expansion
  `p_N(x) = (x / N) ∑_{ζ ^ N = 1} 1 / (x - ζ)`.
* `TauCeti.pivotMap_eq_div_mul_logDeriv`: the chain identity
  `p_N(f z) = f z / (N f'(z)) · (1 - f ^ N)'(z) / (1 - f ^ N)(z)` whenever `f'(z) ≠ 0`.
* `TauCeti.analyticAt_pivotMap`, `TauCeti.meromorphicOrderAt_pivotMap_of_pow_eq_one` and
  `TauCeti.meromorphicOrderAt_pivotMap_lt_zero_iff`: for `N ≠ 0` the poles of `p_N` are exactly
  the `N`-th roots of unity, and they are simple.
* `MeromorphicOn.abs_discCharacteristic_pow_sub_discCharacteristic_pivotMap_le`: for `f`
  meromorphic on `closedBall 0 r` with a zero (of positive meromorphic order) at the centre,
  `|T(r, f ^ N) - T(r, p_N ∘ f)| ≤ log 4`, and hence
  `MeromorphicOn.mul_discCharacteristic_sub_log_four_le_discCharacteristic_pivotMap`:
  `N T(r, f) - log 4 ≤ T(r, p_N ∘ f)`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  **38** (2025), 627–702, §6.2.2, equations (6.2.3), (6.2.4) and (6.2.7).
-/

public section

open Filter Metric Polynomial Set

namespace TauCeti

/-- The pivot rational function `p_N(x) = x ^ N / (x ^ N - 1)`. It is totalized by Lean's division:
`pivotMap N x = 0` when `x ^ N = 1`, which is not the value of an analytic extension, since the
`N`-th roots of unity are simple poles (`TauCeti.meromorphicOrderAt_pivotMap_of_pow_eq_one`). -/
noncomputable def pivotMap (N : ℕ) (x : ℂ) : ℂ :=
  x ^ N / (x ^ N - 1)

theorem pivotMap_def (N : ℕ) (x : ℂ) : pivotMap N x = x ^ N / (x ^ N - 1) := by
  rfl

variable {N : ℕ} {x : ℂ}

/-- The pivot vanishes at the origin, for every `N` (for `N = 0` through the totalized `1 / 0`). -/
@[simp]
theorem pivotMap_apply_zero (N : ℕ) : pivotMap N 0 = 0 := by
  rcases eq_or_ne N 0 with rfl | hN <;> simp [pivotMap_def, *]

/-- Off the `N`-th roots of unity the pivot is `1 + u_N(x)`, where `u_N(x) = 1 / (x ^ N - 1)`. -/
theorem pivotMap_eq_one_add (hx : x ^ N ≠ 1) : pivotMap N x = 1 + 1 / (x ^ N - 1) := by
  have hx' : x ^ N - 1 ≠ 0 := sub_ne_zero.2 hx
  rw [pivotMap_def]
  field_simp
  ring

/-- **Partial fractions of the pivot.** Off the `N`-th roots of unity,
`p_N(x) = (x / N) ∑_{ζ ^ N = 1} 1 / (x - ζ)`, the sum running over the `N` distinct roots. -/
theorem pivotMap_eq_div_mul_sum (hx : x ^ N ≠ 1) :
    pivotMap N x = x / N * ∑ ζ ∈ nthRootsFinset N (1 : ℂ), 1 / (x - ζ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [pivotMap_def]
  have hx' : x ^ N - 1 ≠ 0 := sub_ne_zero.2 hx
  have heval : (X ^ N - C 1 : ℂ[X]).eval x ≠ 0 := by simpa using hx'
  have hsum := (IsAlgClosed.splits (X ^ N - C (1 : ℂ))).eval_derivative_div_eval_of_ne_zero heval
  have hnodup : (nthRoots N (1 : ℂ)).Nodup :=
    (Complex.isPrimitiveRoot_exp N hN).nthRoots_one_nodup
  classical
  rw [← nthRoots, ← hnodup.dedup, ← Multiset.toFinset_val, ← nthRootsFinset_def,
    ← Finset.sum_eq_multiset_sum] at hsum
  rw [← hsum, pivotMap_def]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN
  simp only [map_one, derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul,
    eval_C, eval_pow, eval_X, eval_sub, eval_one, Nat.cast_add_one, Nat.add_sub_cancel]
  field_simp
  ring

/-- **The pivot chain identity.** If `deriv f z ≠ 0`, then
`p_N(f z) = f z / (N f'(z)) · logDeriv (1 - f ^ N) z`. Both sides vanish when `f z ^ N = 1`. -/
theorem pivotMap_eq_div_mul_logDeriv {f : ℂ → ℂ} {z : ℂ} (hf : deriv f z ≠ 0) :
    pivotMap N (f z) = f z / (N * deriv f z) * logDeriv (fun w ↦ 1 - f w ^ N) z := by
  have hd : DifferentiableAt ℂ f z := differentiableAt_of_deriv_ne_zero hf
  rcases eq_or_ne N 0 with rfl | hN
  · simp [pivotMap_def]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN
  rw [logDeriv_apply, deriv_const_sub, deriv_fun_pow hd, pivotMap_def]
  rcases eq_or_ne (f z ^ (n + 1)) 1 with h1 | h1
  · simp [h1]
  have h1' : f z ^ (n + 1) - 1 ≠ 0 := sub_ne_zero.2 h1
  have h1'' : 1 - f z ^ (n + 1) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  simp only [Nat.cast_add_one, Nat.add_sub_cancel]
  field_simp
  ring

/-- The pivot is analytic off the `N`-th roots of unity. -/
theorem analyticAt_pivotMap (hx : x ^ N ≠ 1) : AnalyticAt ℂ (pivotMap N) x := by
  rw [show pivotMap N = fun x ↦ x ^ N / (x ^ N - 1) from funext (pivotMap_def N)]
  exact (analyticAt_id.pow N).div ((analyticAt_id.pow N).sub analyticAt_const) (sub_ne_zero.2 hx)

/-- Every `N`-th root of unity is a simple pole of the pivot (`N ≠ 0`). -/
theorem meromorphicOrderAt_pivotMap_of_pow_eq_one (hN : N ≠ 0) (hx : x ^ N = 1) :
    meromorphicOrderAt (pivotMap N) x = -1 := by
  rw [show pivotMap N = (fun x ↦ x ^ N) / (fun x ↦ x ^ N - 1) from funext (pivotMap_def N)]
  have hnum : AnalyticAt ℂ (fun x : ℂ ↦ x ^ N) x := analyticAt_id.pow N
  have hden : AnalyticAt ℂ (fun x : ℂ ↦ x ^ N - 1) x := hnum.sub analyticAt_const
  have hnum0 : analyticOrderAt (fun x : ℂ ↦ x ^ N) x = 0 :=
    hnum.analyticOrderAt_eq_zero.2 (by simp [hx])
  have hden1 : analyticOrderAt (fun x : ℂ ↦ x ^ N - 1) x = 1 := by
    refine hden.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [hx]) ?_
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp [zero_pow hN] at hx
    simp [hN, hx0]
  rw [meromorphicOrderAt_div hnum.meromorphicAt hden.meromorphicAt, hnum.meromorphicOrderAt_eq,
    hden.meromorphicOrderAt_eq, hnum0, hden1]
  rfl

/-- For `N ≠ 0` the poles of the pivot are exactly the `N`-th roots of unity. -/
theorem meromorphicOrderAt_pivotMap_lt_zero_iff (hN : N ≠ 0) :
    meromorphicOrderAt (pivotMap N) x < 0 ↔ x ^ N = 1 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ by
    rw [meromorphicOrderAt_pivotMap_of_pow_eq_one hN hx]
    decide⟩
  by_contra hx
  exact (analyticAt_pivotMap hx).meromorphicOrderAt_nonneg.not_gt h

/-- The pivot is meromorphic on `ℂ`. -/
theorem meromorphic_pivotMap (N : ℕ) : Meromorphic (pivotMap N) := by
  rw [show pivotMap N = fun x ↦ x ^ N / (x ^ N - 1) from funext (pivotMap_def N)]
  intro x
  exact (MeromorphicAt.id x).pow N |>.div (((MeromorphicAt.id x).pow N).sub (.const 1 x))

end TauCeti

open TauCeti

variable {N : ℕ} {f : ℂ → ℂ}

/-- The pivot composed with an analytic function omitting the `N`-th roots of unity is analytic. -/
theorem AnalyticAt.pivotMap {z : ℂ} (hf : AnalyticAt ℂ f z) (hz : f z ^ N ≠ 1) :
    AnalyticAt ℂ (fun w ↦ TauCeti.pivotMap N (f w)) z :=
  (analyticAt_pivotMap hz).comp hf

/-- The pivot composed with an analytic function omitting the `N`-th roots of unity is analytic. -/
theorem AnalyticOnNhd.pivotMap {s : Set ℂ} (hf : AnalyticOnNhd ℂ f s)
    (hs : ∀ z ∈ s, f z ^ N ≠ 1) : AnalyticOnNhd ℂ (fun w ↦ TauCeti.pivotMap N (f w)) s :=
  fun z hz ↦ (hf z hz).pivotMap (hs z hz)

/-- The pivot of a meromorphic function is meromorphic. -/
theorem MeromorphicAt.pivotMap {z : ℂ} (hf : MeromorphicAt f z) :
    MeromorphicAt (fun w ↦ TauCeti.pivotMap N (f w)) z := by
  simp_rw [pivotMap_def]
  exact (hf.pow N).div ((hf.pow N).sub (.const 1 z))

/-- The pivot of a meromorphic function is meromorphic. -/
theorem MeromorphicOn.pivotMap {U : Set ℂ} (hf : MeromorphicOn f U) :
    MeromorphicOn (fun w ↦ TauCeti.pivotMap N (f w)) U :=
  fun z hz ↦ (hf z hz).pivotMap

/-- If `f` has a zero at the centre, then `f ^ N - 1` has trailing coefficient `-1` there, and in
particular finite meromorphic order. -/
private theorem meromorphicTrailingCoeffAt_pow_sub_one (h0 : 0 < meromorphicOrderAt f 0)
    (hN : N ≠ 0) : meromorphicTrailingCoeffAt (fun z ↦ f z ^ N - 1) 0 = -1 := by
  have hf : MeromorphicAt f 0 := meromorphicAt_of_meromorphicOrderAt_ne_zero h0.ne'
  have hpow : 0 < meromorphicOrderAt (fun z ↦ f z ^ N) 0 := by
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos (f := fun z ↦ f z ^ N) (hf.pow N)]
    simpa [zero_pow hN] using (tendsto_zero_of_meromorphicOrderAt_pos h0).pow N
  have h1 : meromorphicTrailingCoeffAt (fun z ↦ 1 - f z ^ N) 0 = 1 := by
    rw [MeromorphicAt.meromorphicTrailingCoeffAt_fun_sub_eq_left_of_lt (f₁ := fun _ ↦ (1 : ℂ))
      (f₂ := fun z ↦ f z ^ N) (hf.pow N)]
    · simp
    · simpa [meromorphicOrderAt_const] using hpow
  rw [show (fun z ↦ f z ^ N - 1) = -fun z ↦ 1 - f z ^ N by ext; simp,
    meromorphicTrailingCoeffAt_neg, h1]

namespace MeromorphicOn

variable {r : ℝ}

/-- **First-main-theorem comparison for the omitted value one.** If `f` is meromorphic on
`closedBall 0 r` (`0 < r`) with a zero at the centre, then
`|T(r, f ^ N) - T(r, 1 / (f ^ N - 1))| ≤ log 2`. -/
theorem abs_discCharacteristic_pow_sub_discCharacteristic_one_div_pow_sub_one_le
    (hf : MeromorphicOn f (closedBall 0 r)) (h0 : 0 < meromorphicOrderAt f 0) (hr : 0 < r)
    (N : ℕ) :
    |discCharacteristic (f ^ N) r - discCharacteristic (fun z ↦ 1 / (f z ^ N - 1)) r| ≤
      Real.log 2 := by
  have h := (hf.pow N).abs_discCharacteristic_sub_discCharacteristic_inv_sub_sub_log_le 1 hr
  have hc : Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z ^ N - 1) 0‖ = 0 := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · simp [meromorphicTrailingCoeffAt_pow_sub_one h0 hN]
  simpa [hc, one_div] using h

/-- **Shifting the pivot by one.** If `f` is meromorphic on `closedBall 0 r` (`0 < r`) with a zero
at the centre, then `|T(r, 1 / (f ^ N - 1)) - T(r, p_N ∘ f)| ≤ log 2`. The two functions differ by
the constant `1` away from the discrete set where `f ^ N = 1`. -/
theorem abs_discCharacteristic_one_div_pow_sub_one_sub_discCharacteristic_pivotMap_le
    (hf : MeromorphicOn f (closedBall 0 r)) (h0 : 0 < meromorphicOrderAt f 0) (hr : 0 < r)
    (N : ℕ) :
    |discCharacteristic (fun z ↦ 1 / (f z ^ N - 1)) r -
        discCharacteristic (fun z ↦ TauCeti.pivotMap N (f z)) r| ≤ Real.log 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simpa [pivotMap_def] using Real.log_nonneg one_le_two
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r := by simpa using hr.le
  have hg : MeromorphicOn (fun z ↦ f z ^ N - 1) (closedBall 0 r) :=
    (hf.pow N).fun_sub (MeromorphicOn.const 1)
  have hgtop : ∀ z ∈ closedBall (0 : ℂ) r, meromorphicOrderAt (fun z ↦ f z ^ N - 1) z ≠ ⊤ := by
    refine fun z hz ↦ hg.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall 0 r).isPreconnected h0mem hz fun htop ↦ ?_
    have := MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top htop
    rw [meromorphicTrailingCoeffAt_pow_sub_one h0 hN] at this
    norm_num at this
  set u : ℂ → ℂ := fun z ↦ 1 / (f z ^ N - 1)
  have hu : MeromorphicOn u (closedBall 0 r) := (MeromorphicOn.const 1).div hg
  have heq : (fun z ↦ TauCeti.pivotMap N (f z)) =ᶠ[codiscreteWithin (closedBall 0 r)]
      fun z ↦ u z - (-1) := by
    filter_upwards [hg.eventually_codiscreteWithin_apply_ne_zero hgtop] with z hz
    rw [pivotMap_eq_one_add (sub_ne_zero.1 hz)]
    ring
  rw [hf.pivotMap.discCharacteristic_congr_codiscreteWithin hr (hu.fun_sub (.const (-1))) heq]
  simpa using
    (hu.sphere_abs_of_closedBall hr.le).abs_discCharacteristic_sub_discCharacteristic_shift_le (-1)

/-- **The pivot and the `N`-th power have comparable characteristics.** If `f` is meromorphic on
`closedBall 0 r` (`0 < r`) with a zero at the centre, then `|T(r, f ^ N) - T(r, p_N ∘ f)| ≤ log 4`.
-/
theorem abs_discCharacteristic_pow_sub_discCharacteristic_pivotMap_le
    (hf : MeromorphicOn f (closedBall 0 r)) (h0 : 0 < meromorphicOrderAt f 0) (hr : 0 < r)
    (N : ℕ) :
    |discCharacteristic (f ^ N) r - discCharacteristic (fun z ↦ TauCeti.pivotMap N (f z)) r| ≤
      Real.log 4 := by
  have h₁ := hf.abs_discCharacteristic_pow_sub_discCharacteristic_one_div_pow_sub_one_le h0 hr N
  have h₂ :=
    hf.abs_discCharacteristic_one_div_pow_sub_one_sub_discCharacteristic_pivotMap_le h0 hr N
  have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul two_ne_zero two_ne_zero]
    norm_num
  rw [h4]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- **The pivot characteristic lower bound.** If `f` is meromorphic on `closedBall 0 r` (`0 < r`)
with a zero at the centre, then `N T(r, f) - log 4 ≤ T(r, p_N ∘ f)`. -/
theorem mul_discCharacteristic_sub_log_four_le_discCharacteristic_pivotMap
    (hf : MeromorphicOn f (closedBall 0 r)) (h0 : 0 < meromorphicOrderAt f 0) (hr : 0 < r)
    (N : ℕ) :
    N * discCharacteristic f r - Real.log 4 ≤
      discCharacteristic (fun z ↦ TauCeti.pivotMap N (f z)) r := by
  have h := hf.abs_discCharacteristic_pow_sub_discCharacteristic_pivotMap_le h0 hr N
  rw [hf.discCharacteristic_pow N] at h
  linarith [le_abs_self (N * discCharacteristic f r -
    discCharacteristic (fun z ↦ TauCeti.pivotMap N (f z)) r)]

end MeromorphicOn
