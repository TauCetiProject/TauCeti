/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fixed points of maps of Volterra type on continuous paths

Let `X` be a nonempty complete metric space. A map `Φ` of `C([a, b], X)` into itself is of Volterra
type if the value of `Φ y` at time `t` depends on `y` only through its past, in the quantitative
sense that

`dist (Φ y t) (Φ z t) ^ m ≤ K ∫ₐᵗ dist (y s) (z s) ^ m ds`

for some exponent `m ≥ 1` and some constant `K`. This file proves that such a map has exactly one
fixed point. Neither `K` nor the length of the interval has to be small, because some iterate of
`Φ` is a contraction.

The exponent `m = 1` is the case of an integral equation with a Lipschitz nonlinearity. The exponent
`m = 2` occurs for parabolic equations, in which the energy estimate bounds the square of the
solution by the time integral of the square of the forcing.

The proof adapts the Picard–Lindelöf argument of Mathlib,
`ODE.FunSpace.dist_iterate_next_apply_le` and `ODE.FunSpace.exists_contractingWith_iterate_next` in
`Mathlib/Analysis/ODE/PicardLindelof.lean`, from the Picard iteration of an ODE to an arbitrary map
of Volterra type.

## Main declarations

* `ContinuousMap.dist_iterate_apply_pow_le_of_dist_pow_le_integral`: the `n`-th iterate of a map of
  Volterra type moves two paths by at most `(K (t - a)) ^ n / n!` times their distance.
* `ContinuousMap.existsUnique_isFixedPt_of_dist_pow_le_integral`: a map of Volterra type has exactly
  one fixed point.
-/

public section

open Function MeasureTheory Set
open scoped Nat NNReal

namespace ContinuousMap

variable {X : Type*} [MetricSpace X] {a b K : ℝ} {m : ℕ} (hab : a ≤ b)
  {Φ : C(Icc a b, X) → C(Icc a b, X)}

/-- The `n`-th iterate of a map of Volterra type moves two paths at time `t`, in the `m`-th power of
the distance, by at most `(K (t - a)) ^ n / n!` times the `m`-th power of their distance. This is
the bound behind `ContinuousMap.existsUnique_isFixedPt_of_dist_pow_le_integral`. -/
theorem dist_iterate_apply_pow_le_of_dist_pow_le_integral (hK : 0 ≤ K)
    (hΦ : ∀ (y z : C(Icc a b, X)) (t : Icc a b), dist (Φ y t) (Φ z t) ^ m ≤
      K * ∫ s in a..t, dist (IccExtend hab y s) (IccExtend hab z s) ^ m)
    (n : ℕ) (y z : C(Icc a b, X)) (t : Icc a b) :
    dist (Φ^[n] y t) (Φ^[n] z t) ^ m ≤ (K * (t - a)) ^ n / n ! * dist y z ^ m := by
  induction n generalizing t with
  | zero => simpa using pow_le_pow_left₀ dist_nonneg (ContinuousMap.dist_apply_le_dist t) m
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    have hcont (w : C(Icc a b, X)) : Continuous (IccExtend hab w) := w.continuous.Icc_extend'
    calc dist (Φ (Φ^[n] y) t) (Φ (Φ^[n] z) t) ^ m
        ≤ K * ∫ s in a..t, dist (IccExtend hab (Φ^[n] y) s) (IccExtend hab (Φ^[n] z) s) ^ m :=
          hΦ _ _ t
      _ ≤ K * ∫ s in a..t, K ^ n / n ! * dist y z ^ m * (s - a) ^ n := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on t.property.1
            (((hcont _).dist (hcont _)).pow m |>.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_) hK
          have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.property.2⟩
          rw [IccExtend_of_mem hab _ hs', IccExtend_of_mem hab _ hs']
          exact (ih ⟨s, hs'⟩).trans_eq (by rw [mul_pow]; ring)
      _ = (K * (t - a)) ^ (n + 1) / (n + 1)! * dist y z ^ m := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ n) a, integral_pow, sub_self,
            zero_pow n.succ_ne_zero, Nat.factorial_succ, mul_pow]
          push_cast
          field_simp
          ring

/-- **Maps of Volterra type have exactly one fixed point.** Let `X` be a complete nonempty metric
space, and let `Φ` map `C([a, b], X)` into itself. If
`dist (Φ y t) (Φ z t) ^ m ≤ K ∫ₐᵗ dist (y s) (z s) ^ m ds` for all paths `y`, `z` and all
`t ∈ [a, b]`, where `m ≥ 1`, then `Φ` has exactly one fixed point. The paths are extended to `ℝ` by
their values at the endpoints, which does not change the integral. -/
theorem existsUnique_isFixedPt_of_dist_pow_le_integral [CompleteSpace X] [Nonempty X]
    (hm : m ≠ 0)
    (hΦ : ∀ (y z : C(Icc a b, X)) (t : Icc a b), dist (Φ y t) (Φ z t) ^ m ≤
      K * ∫ s in a..t, dist (IccExtend hab y s) (IccExtend hab z s) ^ m) :
    ∃! y, IsFixedPt Φ y := by
  -- We may increase `K` to make it nonnegative.
  have hΦ' (y z : C(Icc a b, X)) (t : Icc a b) : dist (Φ y t) (Φ z t) ^ m ≤
      max K 0 * ∫ s in a..t, dist (IccExtend hab y s) (IccExtend hab z s) ^ m :=
    (hΦ y z t).trans <| mul_le_mul_of_nonneg_right (le_max_left K 0) <|
      intervalIntegral.integral_nonneg t.property.1 fun _ _ ↦ by positivity
  set L := max K 0
  have hL : 0 ≤ L := le_max_right K 0
  -- Some iterate of `Φ` is a contraction.
  obtain ⟨n, hn⟩ := FloorSemiring.tendsto_pow_div_factorial_atTop (L * (b - a))
    |>.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 2) ^ m by positivity)) |>.exists
  have hcontr : ContractingWith (1 / 2) Φ^[n] := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    refine le_of_pow_le_pow_left₀ hm (by positivity) ?_
    rw [mul_pow]
    refine (dist_iterate_apply_pow_le_of_dist_pow_le_integral hab hL hΦ' n y z t).trans ?_
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (hn.le.trans_eq (by norm_num))) (by positivity)
    have ht : (t : ℝ) ≤ b := t.property.2
    have ht' : 0 ≤ (t : ℝ) - a := sub_nonneg.2 t.property.1
    gcongr
  have : Nonempty C(Icc a b, X) := ‹Nonempty X›.map (ContinuousMap.const _)
  exact ⟨_, hcontr.isFixedPt_fixedPoint_iterate,
    fun y hy ↦ hcontr.fixedPoint_unique (hy.iterate n)⟩

end ContinuousMap
