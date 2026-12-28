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
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Meromorphic.Basic
import TauCeti.Analysis.Meromorphic.TrailingCoefficient

/-!
# The pivot rational function `x ^ N / (x ^ N - 1)`

For `N : ℕ` the pivot is `p_N(x) = x ^ N / (x ^ N - 1)`. For `N ≠ 0` it is the rational function
whose poles are the `N`-th roots of unity; for `N = 0` every `x` satisfies `x ^ 0 = 1`, so the
totalized `pivotMap 0` is identically zero, and in particular analytic. The pivot is the auxiliary
function in the proof of uniform mean-growth bounds for the universal covering `F` of the plane
minus the `N`-th roots of unity, where it compares the characteristic of `F` with `N` times itself
in two ways. On the one hand, on a disc, the disc-local characteristics of `f ^ N`, of
`1 / (f ^ N - 1)` and of `p_N ∘ f` differ by absolute constants whenever `f` vanishes at the
centre, so `T(r, p_N ∘ f)` is at least `N T(r, f) - log 4`. On the other hand, the chain identity
writes `p_N ∘ f` as `f / (N f')` times the logarithmic derivative of `1 - f ^ N`, which the lemma
on the logarithmic derivative bounds from above.

The pivot is totalized by Lean's division, so `pivotMap N x = 0` when `x ^ N = 1`; for `N ≠ 0` this
value is not the analytic continuation, the roots of unity being simple poles. Every analytic
statement keeps the guard `x ^ N ≠ 1`.

## Main definitions and results

* `TauCeti.pivotMap N x`: the pivot `x ^ N / (x ^ N - 1)`.
* `TauCeti.pivotMap_eq_one_add`: `p_N = 1 + 1 / (x ^ N - 1)` off the roots of unity.
* `TauCeti.pivotMap_eq_div_mul_sum`: the partial-fraction expansion
  `p_N(x) = (x / N) ∑_{ζ ^ N = 1} 1 / (x - ζ)`.
* `TauCeti.pivotMap_eq_div_mul_logDeriv`: the chain identity
  `p_N(f z) = f z / (N f'(z)) · (1 - f ^ N)'(z) / (1 - f ^ N)(z)` whenever `f'(z) ≠ 0`.
* `TauCeti.analyticAt_pivotMap`, `TauCeti.meromorphicOrderAt_pivotMap_eq_neg_one` and
  `TauCeti.meromorphicOrderAt_pivotMap_lt_zero_iff`: for `N ≠ 0` the poles of `p_N` are exactly
  the `N`-th roots of unity, and they are simple.
* `MeromorphicOn.abs_discCharacteristic_pow_sub_discCharacteristic_pivotMap_le`: for `f`
  meromorphic on `closedBall 0 r` with a zero (of positive meromorphic order) at the centre,
  `|T(r, f ^ N) - T(r, p_N ∘ f)| ≤ log 4`, and hence
  `MeromorphicOn.mul_discCharacteristic_sub_log_four_le_discCharacteristic_pivotMap`:
  `N T(r, f) - log 4 ≤ T(r, p_N ∘ f)`.
* `MeromorphicOn.proximity_pivotMap_top_le`: if the zeros of `f'` on the circle of radius `r ≠ 0`
  are isolated, then `m(r, p_N ∘ f) ≤ m(r, f / f') + m(r, (1 - f ^ N)' / (1 - f ^ N))`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  **38** (2025), 627–702, §6.2.2, equations (6.2.3), (6.2.4) and (6.2.7).
-/

public section

open Filter Metric Polynomial Set

namespace TauCeti

/-- The pivot rational function `p_N(x) = x ^ N / (x ^ N - 1)`. It is totalized by Lean's division:
`pivotMap N x = 0` when `x ^ N = 1`. For `N ≠ 0` this is not the value of an analytic extension,
since the `N`-th roots of unity are simple poles
(`TauCeti.meromorphicOrderAt_pivotMap_eq_neg_one`). For `N = 0` every `x` satisfies
`x ^ 0 = 1`, so `pivotMap 0` is identically zero. -/
noncomputable def pivotMap (N : ℕ) (x : ℂ) : ℂ :=
  x ^ N / (x ^ N - 1)

theorem pivotMap_def (N : ℕ) (x : ℂ) : pivotMap N x = x ^ N / (x ^ N - 1) := by
  rfl

/-- The pivot as a function, `p_N = fun x ↦ x ^ N / (x ^ N - 1)`. -/
theorem pivotMap_eq (N : ℕ) : pivotMap N = fun x ↦ x ^ N / (x ^ N - 1) := by
  rfl

variable {N : ℕ} {x : ℂ}

/-- The pivot vanishes at the origin, for every `N` (for `N = 0` through the totalized `1 / 0`). -/
@[simp]
theorem pivotMap_apply_zero (N : ℕ) : pivotMap N 0 = 0 := by
  rcases eq_or_ne N 0 with rfl | hN <;> simp [pivotMap_def, *]

/-- At an `N`-th root of unity the totalized pivot takes the value `0`. For `N ≠ 0` this is a junk
value: the root is a simple pole of the analytic pivot
(`TauCeti.meromorphicOrderAt_pivotMap_eq_neg_one`). For `N = 0` it says that `pivotMap 0` is
identically zero. -/
@[simp]
theorem pivotMap_eq_zero_of_pow_eq_one (hx : x ^ N = 1) : pivotMap N x = 0 := by
  simp [pivotMap_def, hx]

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
  · simp
  have hx' : x ^ N - 1 ≠ 0 := sub_ne_zero.2 hx
  have heval : (X ^ N - C 1 : ℂ[X]).eval x ≠ 0 := by simpa using hx'
  have hsum := (IsAlgClosed.splits (X ^ N - C (1 : ℂ))).eval_derivative_div_eval_of_ne_zero heval
  -- `nthRoots N 1` is by definition the multiset of roots of `X ^ N - C 1`.
  have hroots_eq : (X ^ N - C 1 : ℂ[X]).roots = nthRoots N (1 : ℂ) := rfl
  have hnodup : (nthRoots N (1 : ℂ)).Nodup := (Complex.isPrimitiveRoot_exp N hN).nthRoots_one_nodup
  have hroots : ((X ^ N - C 1 : ℂ[X]).roots.map fun ζ ↦ 1 / (x - ζ)).sum =
      ∑ ζ ∈ nthRootsFinset N (1 : ℂ), 1 / (x - ζ) := by
    classical
    rw [hroots_eq]
    simp only [nthRootsFinset_def, Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup.dedup]
  rw [← hroots, ← hsum, pivotMap_def]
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
  · simp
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
  rw [pivotMap_eq]
  exact (analyticAt_id.pow N).div ((analyticAt_id.pow N).sub analyticAt_const) (sub_ne_zero.2 hx)

/-- Every `N`-th root of unity is a simple pole of the pivot (`N ≠ 0`). -/
theorem meromorphicOrderAt_pivotMap_eq_neg_one (hN : N ≠ 0) (hx : x ^ N = 1) :
    meromorphicOrderAt (pivotMap N) x = -1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [zero_pow hN] at hx
  have hnum : AnalyticAt ℂ (fun x : ℂ ↦ x ^ N) x := analyticAt_id.pow N
  rw [pivotMap_eq]
  exact Contour.meromorphicOrderAt_div_eq_neg_one hnum (by simp [hx]) (hnum.sub analyticAt_const)
    (by simp [hx]) (by simp [hN, hx0])

/-- For `N ≠ 0` the poles of the pivot are exactly the `N`-th roots of unity. -/
theorem meromorphicOrderAt_pivotMap_lt_zero_iff (hN : N ≠ 0) :
    meromorphicOrderAt (pivotMap N) x < 0 ↔ x ^ N = 1 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ by
    rw [meromorphicOrderAt_pivotMap_eq_neg_one hN hx]
    decide⟩
  by_contra hx
  exact (analyticAt_pivotMap hx).meromorphicOrderAt_nonneg.not_gt h

/-- The pivot is meromorphic on `ℂ`. -/
theorem meromorphic_pivotMap (N : ℕ) : Meromorphic (pivotMap N) := by
  rw [pivotMap_eq]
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

namespace MeromorphicOn

variable {r : ℝ}

/-- **First-main-theorem comparison at the value one.** If `f` is meromorphic on
`closedBall 0 r` (`0 < r`) with a zero at the centre, then
`|T(r, f ^ N) - T(r, 1 / (f ^ N - 1))| ≤ log 2`. -/
theorem abs_discCharacteristic_pow_sub_discCharacteristic_one_div_pow_sub_one_le
    (hf : MeromorphicOn f (closedBall 0 r)) (h0 : 0 < meromorphicOrderAt f 0) (hr : 0 < r)
    (N : ℕ) :
    |discCharacteristic (fun z ↦ f z ^ N) r - discCharacteristic (fun z ↦ 1 / (f z ^ N - 1)) r| ≤
      Real.log 2 := by
  have h := (hf.fun_pow N).abs_discCharacteristic_sub_discCharacteristic_inv_sub_sub_log_le 1 hr
  have hc : Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z ^ N - 1) 0‖ = 0 := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    have hpow : 0 < meromorphicOrderAt (fun z ↦ f z ^ N) 0 := by
      rw [← tendsto_zero_iff_meromorphicOrderAt_pos (f := fun z ↦ f z ^ N)
        ((meromorphicAt_of_meromorphicOrderAt_ne_zero h0.ne').pow N)]
      simpa [zero_pow hN] using (tendsto_zero_of_meromorphicOrderAt_pos h0).pow N
    simp [meromorphicTrailingCoeffAt_fun_sub_const_of_meromorphicOrderAt_pos hpow one_ne_zero]
  simpa [hc, one_div] using h

/-- **Shifting the pivot by one.** If `f` is meromorphic on `closedBall 0 r` (`0 < r`), then
`|T(r, 1 / (f ^ N - 1)) - T(r, p_N ∘ f)| ≤ log 2`. The two functions differ by the constant `1`
away from the discrete set where `f ^ N = 1`, unless `f ^ N = 1` identically, when both vanish. -/
theorem abs_discCharacteristic_one_div_pow_sub_one_sub_discCharacteristic_pivotMap_le
    (hf : MeromorphicOn f (closedBall 0 r)) (hr : 0 < r) (N : ℕ) :
    |discCharacteristic (fun z ↦ 1 / (f z ^ N - 1)) r -
        discCharacteristic (fun z ↦ TauCeti.pivotMap N (f z)) r| ≤ Real.log 2 := by
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r := by simpa using hr.le
  have hball : IsPreconnected (closedBall (0 : ℂ) r) := (convex_closedBall 0 r).isPreconnected
  have hg : MeromorphicOn (fun z ↦ f z ^ N - 1) (closedBall 0 r) :=
    (hf.pow N).fun_sub (MeromorphicOn.const 1)
  set u : ℂ → ℂ := fun z ↦ 1 / (f z ^ N - 1)
  have hu : MeromorphicOn u (closedBall 0 r) := (MeromorphicOn.const 1).div hg
  by_cases htop : meromorphicOrderAt (fun z ↦ f z ^ N - 1) 0 = ⊤
  · -- `f ^ N = 1` off a discrete set, where both `u` and `p_N ∘ f` vanish.
    have hzero : (fun z ↦ TauCeti.pivotMap N (f z)) =ᶠ[codiscreteWithin (closedBall 0 r)] u := by
      have hg0 : ∀ᶠ z in codiscreteWithin (closedBall 0 r), f z ^ N - 1 = 0 := by
        rw [Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
        intro z hz
        filter_upwards [meromorphicOrderAt_eq_top_iff.1
          (hg.meromorphicOrderAt_eq_top_of_isPreconnected hball h0mem hz htop)] with w hw
        exact Or.inl hw
      filter_upwards [hg0] with z hz
      simp [u, pivotMap_eq_zero_of_pow_eq_one (sub_eq_zero.1 hz), hz]
    rw [hf.pivotMap.discCharacteristic_congr_codiscreteWithin hr hu hzero]
    simpa using Real.log_nonneg one_le_two
  have hgtop : ∀ z ∈ closedBall (0 : ℂ) r, meromorphicOrderAt (fun z ↦ f z ^ N - 1) z ≠ ⊤ :=
    fun z hz ↦ hg.meromorphicOrderAt_ne_top_of_isPreconnected hball h0mem hz htop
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
    |discCharacteristic (fun z ↦ f z ^ N) r -
        discCharacteristic (fun z ↦ TauCeti.pivotMap N (f z)) r| ≤ Real.log 4 := by
  have h₁ := hf.abs_discCharacteristic_pow_sub_discCharacteristic_one_div_pow_sub_one_le h0 hr N
  have h₂ := hf.abs_discCharacteristic_one_div_pow_sub_one_sub_discCharacteristic_pivotMap_le hr N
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
  rw [hf.discCharacteristic_fun_pow N] at h
  linarith [le_abs_self (N * discCharacteristic f r -
    discCharacteristic (fun z ↦ TauCeti.pivotMap N (f z)) r)]

/-- **The pivot upper bound.** If `f` is meromorphic on the circle `‖z‖ = |r|`, where `f'` has only
isolated zeros, then the chain identity `TauCeti.pivotMap_eq_div_mul_logDeriv` bounds
`m(r, p_N ∘ f)` by `m(r, f / f')` plus the proximity function of the logarithmic derivative of
`1 - f ^ N`. The factor `1 / N` of the identity has norm at most `1` and is discarded. -/
theorem proximity_pivotMap_top_le (hf : MeromorphicOn f (sphere 0 |r|)) (hr : r ≠ 0)
    (hf' : ∀ᶠ z in codiscreteWithin (sphere 0 |r|), deriv f z ≠ 0) (N : ℕ) :
    ValueDistribution.proximity (fun z ↦ TauCeti.pivotMap N (f z)) ⊤ r ≤
      ValueDistribution.proximity (f / deriv f) ⊤ r +
        ValueDistribution.proximity (logDeriv fun z ↦ 1 - f z ^ N) ⊤ r := by
  have hcongr : (fun z ↦ TauCeti.pivotMap N (f z)) =ᶠ[codiscreteWithin (sphere 0 |r|)]
      ((fun _ ↦ (N : ℂ)⁻¹) * (f / deriv f)) * logDeriv fun z ↦ 1 - f z ^ N := by
    filter_upwards [hf'] with z hz
    rw [TauCeti.pivotMap_eq_div_mul_logDeriv hz]
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul _ (N : ℂ)]
  have hN : Real.posLog ‖(N : ℂ)⁻¹‖ = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_norm, norm_inv, Complex.norm_natCast]
    exact Nat.cast_inv_le_one N
  have hq : MeromorphicOn (f / deriv f) (sphere 0 |r|) := hf.div hf.deriv
  rw [ValueDistribution.proximity_congr_codiscreteWithin hcongr hr]
  have h₁ := ((MeromorphicOn.const (N : ℂ)⁻¹).mul hq).proximity_mul_top_le
    ((MeromorphicOn.const 1).fun_sub (hf.fun_pow N)).logDeriv
  have h₂ := (MeromorphicOn.const (N : ℂ)⁻¹).proximity_mul_top_le hq
  simp only [ValueDistribution.proximity_const, hN, zero_add] at h₂
  linarith

end MeromorphicOn
