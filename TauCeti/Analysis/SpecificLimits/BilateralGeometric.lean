/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.MeanInequalities
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Trilinear sums with the bilateral geometric kernel on `ℤ`

For `0 ≤ r < 1` let `S = ∑_{m ∈ ℤ} r^|m|` be the sum of the bilateral geometric series
(`TauCeti.tsum_pow_natAbs`). The kernel `r^|k - j| r^|k - l|` on triples `(j, l, k)` of integers
has the row sums `∑_{l, k} r^|k - j| r^|k - l| = S²`, so the trilinear form
`∑_{j, l, k} r^|k - j| r^|k - l| aⱼ bₗ` is bounded on `ℓ² × ℓ²` with norm at most `S²`, by the
Cauchy–Schwarz inequality for this weight. This is how bilinear estimates whose dyadic pieces decay
geometrically away from the diagonal `j = l = k` are summed, for instance for the products of
Littlewood–Paley blocks in homogeneous Besov spaces.

## Main results

* `TauCeti.hasSum_pow_natAbs_mul`: the sum of `r^|k - j| r^|k - l| gⱼ` over `(j, l, k)` is
  `S² ∑ⱼ gⱼ`, for nonnegative summable `g`.
* `TauCeti.summable_and_tsum_pow_natAbs_mul_le`: the trilinear sum is summable and at most
  `S² ‖a‖₂ ‖b‖₂` for nonnegative square summable `a` and `b`.
* `TauCeti.tsum_ite_pow_natAbs_mul_zpow_lt_top`: for `M w < 1`, the sum of `M^|k| w^k` over the
  integers `k ≥ c` is finite.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

/-- For `M w < 1`, the sum of `M^|k| w^k` over the integers `k ≥ c` is finite. -/
theorem tsum_ite_pow_natAbs_mul_zpow_lt_top {M w : ℝ≥0} (h : M * w < 1) (c : ℤ) :
    ∑' k : ℤ, (if c ≤ k then ((M ^ k.natAbs * w ^ k : ℝ≥0) : ℝ≥0∞) else 0) < ∞ := by
  have hS : Summable fun k : ℤ ↦ if c ≤ k then M ^ k.natAbs * w ^ k else (0 : ℝ≥0) := by
    rw [← NNReal.summable_coe]
    refine Summable.of_nat_of_neg ?_ ?_
    · refine NNReal.summable_coe.2
        (NNReal.summable_of_le (fun k ↦ ?_) (NNReal.summable_geometric h))
      split_ifs <;> simp [mul_pow]
    · refine summable_of_hasFiniteSupport ((Set.finite_Iic (-c).toNat).subset fun k hk ↦ ?_)
      by_contra hk'
      rw [Set.mem_Iic] at hk'
      exact hk (by beta_reduce; rw [ite_eq_right (by lia), NNReal.coe_zero])
  convert ENNReal.coe_lt_top (r := ∑' k : ℤ, if c ≤ k then M ^ k.natAbs * w ^ k else 0)
  rw [ENNReal.coe_tsum hS]
  exact tsum_congr fun k ↦ by split_ifs <;> simp

/-- For `0 ≤ r < 1`, the sum over `(j, l, k)` of `r^|k - j| r^|k - l| gⱼ` is `S² ∑ⱼ gⱼ`, where
`S = ∑ₘ r^|m|`. -/
theorem hasSum_pow_natAbs_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {g : ℤ → ℝ}
    (hg : ∀ j, 0 ≤ g j) (hgs : Summable g) :
    HasSum (fun x : (ℤ × ℤ) × ℤ ↦
        r ^ (x.2 - x.1.1).natAbs * r ^ (x.2 - x.1.2).natAbs * g x.1.1)
      ((∑' m : ℤ, r ^ m.natAbs) ^ 2 * ∑' j, g j) := by
  have hr := summable_pow_natAbs hr0 hr1
  have hr' (m : ℤ) : 0 ≤ r ^ m.natAbs := by positivity
  have hrr := hr.mul_of_nonneg hr hr' hr'
  have h := (hr.hasSum.mul hr.hasSum hrr).mul hgs.hasSum
    (hrr.mul_of_nonneg hgs (fun _ ↦ mul_nonneg (hr' _) (hr' _)) hg)
  -- Substitute `(p, q, j) = (k - j, k - l, j)`.
  let e : (ℤ × ℤ) × ℤ ≃ (ℤ × ℤ) × ℤ :=
    { toFun := fun x ↦ ((x.2 - x.1.1, x.2 - x.1.2), x.1.1)
      invFun := fun y ↦ ((y.2, y.1.1 + y.2 - y.1.2), y.1.1 + y.2)
      left_inv := fun x ↦ by ext <;> simp
      right_inv := fun y ↦ by ext <;> simp }
  rw [sq]
  exact ((e.hasSum_iff (f := fun y ↦ r ^ y.1.1.natAbs * r ^ y.1.2.natAbs * g y.2)).2 h).congr_fun
    fun x ↦ rfl

/-- **The trilinear geometric sum.** For square summable nonnegative `a` and `b`, the sum over
`(j, l, k)` of `r^|k - j| r^|k - l| aⱼ bₗ` is at most `S² ‖a‖₂ ‖b‖₂`, `S = ∑ₘ r^|m|`. -/
theorem summable_and_tsum_pow_natAbs_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {a b : ℤ → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (has : Summable fun j ↦ a j ^ 2)
    (hbs : Summable fun j ↦ b j ^ 2) :
    Summable (fun x : (ℤ × ℤ) × ℤ ↦
        r ^ (x.2 - x.1.1).natAbs * r ^ (x.2 - x.1.2).natAbs * (a x.1.1 * b x.1.2)) ∧
      ∑' x : (ℤ × ℤ) × ℤ,
          r ^ (x.2 - x.1.1).natAbs * r ^ (x.2 - x.1.2).natAbs * (a x.1.1 * b x.1.2) ≤
        (∑' m : ℤ, r ^ m.natAbs) ^ 2 * (√(∑' j, a j ^ 2) * √(∑' j, b j ^ 2)) := by
  set S := ∑' m : ℤ, r ^ m.natAbs
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  let w (x : (ℤ × ℤ) × ℤ) : ℝ := r ^ (x.2 - x.1.1).natAbs * r ^ (x.2 - x.1.2).natAbs
  have hw (x) : 0 ≤ w x := by positivity
  have hA := hasSum_pow_natAbs_mul hr0 hr1 (fun j ↦ sq_nonneg (a j)) has
  have hB : HasSum (fun x ↦ w x * b x.1.2 ^ 2) (S ^ 2 * ∑' j, b j ^ 2) := by
    have h := hasSum_pow_natAbs_mul hr0 hr1 (fun j ↦ sq_nonneg (b j)) hbs
    refine ((((Equiv.prodComm ℤ ℤ).prodCongr (.refl ℤ)).hasSum_iff).2 h).congr_fun fun x ↦ ?_
    simp only [w, Function.comp_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodComm_apply,
      Prod.swap, Equiv.refl_apply]
    ring
  -- Cauchy–Schwarz for the weight `w`.
  have hfA : (fun x : (ℤ × ℤ) × ℤ ↦ (√(w x) * a x.1.1) ^ (2 : ℝ)) = fun x ↦ w x * a x.1.1 ^ 2 := by
    funext x
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hw x)]
  have hfB : (fun x : (ℤ × ℤ) × ℤ ↦ (√(w x) * b x.1.2) ^ (2 : ℝ)) = fun x ↦ w x * b x.1.2 ^ 2 := by
    funext x
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hw x)]
  have hprod : (fun x : (ℤ × ℤ) × ℤ ↦ (√(w x) * a x.1.1) * (√(w x) * b x.1.2)) =
      fun x ↦ w x * (a x.1.1 * b x.1.2) := by
    funext x
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw x)]
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (f := fun x : (ℤ × ℤ) × ℤ ↦ √(w x) * a x.1.1) (g := fun x ↦ √(w x) * b x.1.2)
    (fun x ↦ mul_nonneg (Real.sqrt_nonneg _) (ha _))
    (fun x ↦ mul_nonneg (Real.sqrt_nonneg _) (hb _)) (hfA ▸ hA.summable) (hfB ▸ hB.summable)
  rw [hprod, hfA, hfB, hA.tsum_eq, hB.tsum_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (sq_nonneg S), Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS] at h
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

end TauCeti
