/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.EquispacedNode
public import TauCeti.Analysis.Polynomial.LebesgueConstant
import Mathlib.Algebra.Polynomial.CoeffList
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.Analysis.Polynomial.EquispacedNode.Lebesgue
import TauCeti.Analysis.Polynomial.LebesgueConstant.Equispaced

/-!
# Small Lebesgue constants of equally spaced points

For two and three nodes on `[-1, 1]` the Lebesgue constants are exactly `1` and `5 / 4`.
For four through nine nodes we enclose each constant in an interval of width `0.00001`.
A sample in the first gap proves the strict lower bound and polynomial inequalities on a
partition of the full interval give the upper bound. These enclosures illustrate how
much room remains between the general exponential estimates for small `n`. For eleven
nodes we also compute the value at the midpoint of the first gap.

The evaluations use `TauCeti.eval_basis_equispacedNode` in the coordinate `t = n (x + 1) / 2`.

## References

* L. N. Trefethen and J. A. C. Weideman, *Two results on polynomial interpolation in equally
  spaced points*, J. Approx. Theory 65 (1991), 247–260, Theorem 2, (4.3) for the exponential
  lower bound used in the comparisons. The decimal enclosures below are separate calculations.
-/

public section

namespace TauCeti.Examples.Equispaced

open Finset

/-- For the two endpoints the Lebesgue constant is one. -/
theorem lebesgueConstant_equispacedNode_one :
    lebesgueConstant (-1) 1 (range 2) (equispacedNode 1) = 1 := by
  refine le_antisymm ((lebesgueConstant_le_iff zero_le_one).2 fun x hx ↦ ?_)
    (one_le_lebesgueConstant (equispacedNode_injective one_ne_zero).injOn
      (by simp) (by norm_num))
  simp only [lebesgueFunction_def, sum_range_succ, sum_range_zero, eval_basis_equispacedNode]
  norm_num [range_add_one, erase_insert_of_ne, abs_div,
    abs_of_nonneg (neg_le_iff_add_nonneg.mp hx.1),
    abs_of_nonpos (by linarith [hx.2] : (x + 1) / 2 - 1 ≤ 0)]

/-- The Lebesgue function of the nodes `-1, 0, 1` on the interpolation interval. -/
theorem lebesgueFunction_equispacedNode_two {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    lebesgueFunction (range 3) (equispacedNode 2) x = 1 + |x| - x ^ 2 := by
  simp only [lebesgueFunction_def, sum_range_succ, sum_range_zero, eval_basis_equispacedNode]
  norm_num [range_add_one, erase_insert_of_ne, abs_mul, abs_div,
    abs_of_nonneg (neg_le_iff_add_nonneg.mp hx.1),
    abs_of_nonpos (by linarith [hx.2] : x + 1 - 2 ≤ 0)]
  ring

/-- The Lebesgue function for three nodes takes the value `5 / 4` at `x = ±1 / 2`. -/
theorem lebesgueFunction_equispacedNode_two_eq_of_abs_eq_half {x : ℝ} (hx : |x| = 1 / 2) :
    lebesgueFunction (range 3) (equispacedNode 2) x = 5 / 4 := by
  have hx' : |x| ≤ 1 := by norm_num [hx]
  rw [lebesgueFunction_equispacedNode_two (Set.mem_Icc.mpr (abs_le.mp hx')), ← sq_abs x, hx]
  norm_num

/-- For the nodes `-1, 0, 1` the Lebesgue constant is `5 / 4`. -/
theorem lebesgueConstant_equispacedNode_two :
    lebesgueConstant (-1) 1 (range 3) (equispacedNode 2) = 5 / 4 := by
  refine le_antisymm ((lebesgueConstant_le_iff (by norm_num)).2 fun x hx ↦ ?_) ?_
  · rw [lebesgueFunction_equispacedNode_two hx, ← sq_abs x]
    linarith [sq_nonneg (|x| - 1 / 2)]
  · rw [← lebesgueFunction_equispacedNode_two_eq_of_abs_eq_half (x := 1 / 2) (by norm_num)]
    exact lebesgueFunction_le_lebesgueConstant (by norm_num)

/-- The midpoint of the first gap for eleven nodes gives `λ = 24.660987…`. -/
theorem lebesgueFunction_equispacedNode_ten :
    lebesgueFunction (range 11) (equispacedNode 10) (-1 + 1 / 10) =
      3232365 / 131072 := by
  simp only [lebesgueFunction_def, eval_basis_equispacedNode]
  norm_num [range_add_one, erase_insert_of_ne]

/-- For eleven nodes the Lebesgue constant exceeds `24.66`. -/
theorem lt_lebesgueConstant_equispacedNode_ten :
    24.66 < lebesgueConstant (-1) 1 (range 11) (equispacedNode 10) := by
  refine lt_of_lt_of_le ?_ (lebesgueFunction_le_lebesgueConstant (x := -1 + 1 / 10) (by norm_num))
  rw [lebesgueFunction_equispacedNode_ten]
  norm_num

/-- The intervals `(2 ^ n / (4 n ^ 2), 2 ^ n]` for two through nine nodes and eleven nodes. -/
theorem lebesgueConstant_equispacedNode_mem_Ioc_pow {n : ℕ} {a b : ℝ}
    (h : (n, a, b) ∈ [(1, 1 / 2, 2), (2, 1 / 4, 4), (3, 2 / 9, 8), (4, 1 / 4, 16),
      (5, 8 / 25, 32), (6, 4 / 9, 64), (7, 32 / 49, 128), (8, 1, 256), (10, 2.56, 1024)]) :
    lebesgueConstant (-1) 1 (range (n + 1)) (equispacedNode n) ∈ Set.Ioc a b := by
  have bounds : a = 2 ^ n / (4 * n ^ 2) ∧ b = 2 ^ n := by
    fin_cases h <;> norm_num
  obtain ⟨rfl, rfl⟩ := bounds
  exact ⟨lt_lebesgueConstant_equispacedNode, lebesgueConstant_equispacedNode_le⟩

/-! ### Upper bounds on the individual gaps

Write `t = n (x + 1) / 2`. On a subinterval `a ≤ 10000 t < b`, put
`10000 t = (a + b r) / (1 + r)` with `r ≥ 0`. After multiplication by `10000 (1 + r)`,
each distance `|t - k|` is bounded by the linear polynomial
`|a - 10000 k| + |b - 10000 k| r`. This gives a polynomial upper bound for the scaled
Lebesgue function by `TauCeti.abs_eval_basis_equispacedNode`.

We certify that the difference from the desired bound has nonnegative coefficients.
For polynomials over the naturals, equality at a base larger than both coefficient sums
implies equality of polynomials (`Polynomial.eq_of_eval_eq_of_eval_one_lt`). Thus we can
recover a candidate difference by reading off digits, then verify it with integer arithmetic.
-/

open Polynomial
open scoped Nat

-- Lists make the finite sums and products directly computable in the kernel.
private def majorant {R : Type*} [Semiring R] (n a b : ℕ) (r : R) : R :=
  100000 * ((List.range (n + 1)).map fun j ↦ (n.choose j : R) *
    (((List.range (n + 1)).filter (· ≠ j)).map fun (k : ℕ) ↦
      (((a : ℤ) - 10000 * k).natAbs : R) + ((b : ℤ) - 10000 * k).natAbs * r).prod).sum

private theorem _root_.RingHom.map_majorant {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n a b : ℕ) (r : R) :
    f (majorant n a b r) = majorant n a b (f r) := by
  simp [majorant, map_ofNat, map_list_sum, map_list_prod, Function.comp_def]

private theorem majorant_eq_sum (n a b : ℕ) (r : ℝ) :
    majorant n a b r = 100000 * ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
      ∏ k ∈ (range (n + 1)).erase j,
        (|(a : ℝ) - 10000 * k| + |(b : ℝ) - 10000 * k| * r) := by
  simp only [majorant, ← List.sum_toFinset _ List.nodup_range,
    ← List.prod_toFinset _ (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range, decide_eq_true_eq, filter_ne']
  simp [Nat.cast_natAbs, Int.cast_abs]

-- Clearing the denominator in the proposed bound λ ≤ q / 100000.
private def scaledBound {R : Type*} [Semiring R] (n q : ℕ) (r : R) : R :=
  (q : R) * n ! * (10000 * (1 + r)) ^ n

private theorem _root_.RingHom.map_scaledBound {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n q : ℕ) (r : R) :
    f (scaledBound n q r) = scaledBound n q (f r) := by
  simp [scaledBound, map_ofNat]

private def checkGap (n q a b : ℕ) : Bool :=
  let d := 10 ^ 60
  let p := Nat.digits d (scaledBound n q d - majorant n a b d)
  decide (majorant n a b d + Nat.ofDigits d p = scaledBound n q d ∧
    majorant n a b 1 + Nat.ofDigits 1 p < d ∧ scaledBound n q (1 : ℕ) < d)

private theorem majorant_le_of_checkGap {n q a b : ℕ} (hc : checkGap n q a b)
    {r : ℝ} (hr : 0 ≤ r) :
    majorant n a b r ≤ q * (n ! : ℝ) * (10000 * (1 + r)) ^ n := by
  simp only [checkGap, decide_eq_true_eq] at hc
  obtain ⟨d, p, he, hl, hu⟩ : ∃ (d : ℕ) (p : List ℕ),
      majorant n a b d + Nat.ofDigits d p = scaledBound n q d ∧
      majorant n a b 1 + Nat.ofDigits 1 p < d ∧ scaledBound n q (1 : ℕ) < d :=
    ⟨10 ^ 60, _, hc⟩
  -- At 1 the two polynomials give their coefficient sums, both smaller than the base d.
  have hp : majorant n a b (X : ℕ[X]) + ofCoeffList p = scaledBound n q X := by
    apply eq_of_eval_eq_of_eval_one_lt (b := d)
    all_goals
      simp only [← coe_evalRingHom, map_add, RingHom.map_majorant, RingHom.map_scaledBound]
      simp only [coe_evalRingHom, eval_X, eval_ofCoeffList_eq_ofDigits]
    · exact he
    · exact hl
    · exact hu
  -- Evaluating the identity at r adds a nonnegative remainder to the majorant.
  have h := congrArg (eval₂RingHom (Nat.castRingHom ℝ) r) hp
  have hpos : 0 ≤ eval₂ (Nat.castRingHom ℝ) r (ofCoeffList p) := by
    rw [eval₂_eq_eval_map]
    exact eval_nonneg_of_coeff_nonneg (by simp [coeff_map]) hr
  simp only [map_add, RingHom.map_majorant, RingHom.map_scaledBound, coe_eval₂RingHom, eval₂_X] at h
  rw [scaledBound] at h
  exact (le_add_of_nonneg_right hpos).trans_eq h

private noncomputable def gridCoordinate (n : ℕ) (x : ℝ) : ℝ := n * (x + 1) / 2

private theorem gridCoordinate_apply (n : ℕ) (x : ℝ) :
    gridCoordinate n x = n * (x + 1) / 2 := rfl

private theorem scaled_lebesgueFunction_le_majorant (n : ℕ) {a b : ℕ} {r x : ℝ}
    (hr : 0 ≤ r) (ht : 10000 * gridCoordinate n x * (1 + r) = a + b * r) :
    100000 * ((n ! : ℝ) * (10000 * (1 + r)) ^ n *
      lebesgueFunction (range (n + 1)) (equispacedNode n) x) ≤ majorant n a b r := by
  rw [lebesgueFunction_def, majorant_eq_sum, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦ ?_) (by norm_num)
  rw [abs_eval_basis_equispacedNode (Nat.lt_succ_iff.mp (mem_range.mp hj)),
    ← gridCoordinate_apply]
  calc
    _ = (n.choose j : ℝ) * ∏ k ∈ (range (n + 1)).erase j,
        (10000 * (1 + r) * |gridCoordinate n x - k|) := by
      rw [prod_mul_distrib, prod_const, card_erase_of_mem hj, card_range, Nat.add_sub_cancel]
      field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun k _ ↦ ?_) (by positivity)
      have he : 10000 * (1 + r) * (gridCoordinate n x - k) =
          (a - 10000 * k) + (b - 10000 * k) * r := by linear_combination ht
      rw [← abs_of_nonneg (by positivity : 0 ≤ 10000 * (1 + r)), ← abs_mul, he]
      simpa only [abs_mul, abs_of_nonneg hr] using
        abs_add_le ((a : ℝ) - 10000 * k) (((b : ℝ) - 10000 * k) * r)

private theorem lebesgueFunction_le_of_checkGap {n q a b : ℕ} (hc : checkGap n q a b)
    {x : ℝ} (hx : 10000 * gridCoordinate n x ∈ Set.Ico (a : ℝ) b) :
    lebesgueFunction (range (n + 1)) (equispacedNode n) x ≤ q / 100000 := by
  let t := gridCoordinate n x
  let r := (10000 * t - a) / (b - 10000 * t)
  have hb : 0 < b - 10000 * t := sub_pos.mpr hx.2
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hx.1) hb.le
  have ht : 10000 * t * (1 + r) = a + b * r := by
    linear_combination -(div_mul_cancel₀ (10000 * t - a) hb.ne')
  have h := (scaled_lebesgueFunction_le_majorant n hr ht).trans (majorant_le_of_checkGap hc hr)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n ! : ℝ) * (10000 * (1 + r)) ^ n)
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]
  linarith

private theorem lebesgueConstant_le_of_partition (n q : ℕ) (cuts : List ℕ)
    (hc : (0 :: cuts ++ [10000 * n]).IsChain (fun a b ↦ checkGap n q a b)) :
    lebesgueConstant (-1) 1 (range (n + 1)) (equispacedNode n) ≤ q / 100000 := by
  refine (lebesgueConstant_le_iff (by positivity)).2 fun x hx ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hb := hc.rel_head? (List.head_mem_head? (by simp))
    have hq : (100000 : ℝ) ≤ q := by
      simpa [majorant_eq_sum] using majorant_le_of_checkGap hb (r := 0) le_rfl
    rw [le_div_iff₀ (by norm_num)]
    simpa using hq
  rw [← closure_Ico (by norm_num : (-1 : ℝ) ≠ 1)] at hx
  refine le_on_closure ?_ continuous_lebesgueFunction.continuousOn continuousOn_const hx
  intro y hy
  let t := 10000 * gridCoordinate n y
  have hpos : 0 < (n : ℝ) := by positivity
  have hlo : 0 ≤ t := by
    have := neg_le_iff_add_nonneg.mp hy.1
    simp only [t, gridCoordinate_apply]
    positivity
  have hhi : t < ↑(10000 * n : ℕ) := by
    simp only [t, gridCoordinate_apply, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [hy.2]
  -- If the bound fails, each checked gap starting at or below t also ends at or below t.
  by_contra h
  apply hhi.not_ge
  refine hc.cons_induction (fun a : ℕ ↦ (a : ℝ) ≤ t) _ ?_ (by simpa using hlo) _
    List.mem_concat_self
  intro a b hab ha
  exact le_of_not_gt fun hb ↦ h (lebesgueFunction_le_of_checkGap hab ⟨ha, hb⟩)

/-- For each row `(n, l, u)`, the Lebesgue constant of the `n + 1` equally spaced nodes
lies in `(l, u]`. In particular the constants for four through nine nodes round to
`1.631`, `2.208`, `3.106`, `4.549`, `6.930` and `10.946` to three decimal places. For four
nodes the value rounds to `1.6311` to four decimal places. -/
theorem lebesgueConstant_equispacedNode_mem_Ioc {n : ℕ} {l u : ℝ}
    (h : (n, l, u) ∈ [(3, 1.63113, 1.63114), (4, 2.20782, 2.20783), (5, 3.10630, 3.10631),
      (6, 4.54934, 4.54935), (7, 6.92973, 6.92974), (8, 10.94564, 10.94565)]) :
    lebesgueConstant (-1) 1 (range (n + 1)) (equispacedNode n) ∈ Set.Ioc l u := by
  -- Each row records a sample point, the upper bound in units of 10⁻⁵, and cuts in units
  -- of 10⁻⁴ in the t coordinate. Each outer gap has two cuts near the estimated maximum.
  let data : ℕ → ℝ × ℕ × List ℕ
    | 3 => (-0.6991, 163114, [4514, 4515, 10000, 20000, 25485, 25486])
    | 4 => (-0.7920, 220783, [4161, 4162, 10000, 20000, 30000, 35838, 35839])
    | 5 => (-0.8446, 310631, [3884, 3885, 10000, 20000, 30000, 40000, 46115, 46116])
    | 6 => (-0.8781, 454935, [3658, 3659, 10000, 20000, 30000, 40000, 50000, 56341, 56342])
    | 7 => (-0.9009, 692974,
        [3470, 3471, 10000, 20000, 30000, 40000, 50000, 60000, 66529, 66530])
    | _ => (-0.9172, 1094565,
        [3312, 3313, 10000, 20000, 30000, 40000, 50000, 60000, 70000, 76687, 76688])
  suffices ∃ (x : ℝ) (q : ℕ) (cuts : List ℕ), x ∈ Set.Icc (-1) 1 ∧
      l < lebesgueFunction (range (n + 1)) (equispacedNode n) x ∧ (q : ℝ) / 100000 = u ∧
      (0 :: cuts ++ [10000 * n]).IsChain (fun a b ↦ checkGap n q a b) by
    obtain ⟨x, q, cuts, hx, hl, rfl, hc⟩ := this
    exact ⟨hl.trans_le (lebesgueFunction_le_lebesgueConstant hx),
      lebesgueConstant_le_of_partition n q cuts hc⟩
  refine ⟨(data n).1, (data n).2.1, (data n).2.2, ?_⟩
  fin_cases h
  all_goals
    dsimp only [data]
    refine ⟨by norm_num, ?_, by norm_num, by decide +kernel⟩
    simp only [lebesgueFunction_def, eval_basis_equispacedNode]
    norm_num [range_add_one, erase_insert_of_ne]

end TauCeti.Examples.Equispaced
