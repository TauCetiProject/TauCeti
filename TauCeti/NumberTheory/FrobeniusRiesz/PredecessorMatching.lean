/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecificLimits.OddGeometric
public import TauCeti.Data.ZMod.ClosestPredecessor

/-!
# Matching odd tops to terms of the Frobenius prime-power sum

On a cycle of even length, match each odd top to its closest preceding even top and the
odd forward distance from that top. The matched terms of the odd reciprocal-power sums
are distinct, even when several odd tops have the same predecessor. This bounds the
main local depth cost by the minima removed by the caps at the even tops.

See Levent Alpöge, `Formalism.MainNotions.AuxBlock8.Pf.St.kink`, in the
[published formalization][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

namespace TauCeti

open Finset

/-- The sum of the minima charged to odd marks using their closest even predecessors is at
most the sum over all even marks and all positive odd offsets. The offset in the right-hand
sum is taken modulo the cycle length when reading the cap, but not in the denominator. -/
theorem sum_min_closest_predecessor_le {n : ℕ} [NeZero n] (hn : Even n)
    {s : Finset (ZMod n)} (hs : s.Nonempty) (t : Finset (ZMod n))
    (he : ∀ x ∈ s, Even x.val) (ho : ∀ y ∈ t, Odd y.val)
    {p : ℝ} (hp : 1 < p) (a w : ZMod n → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hw : ∀ y, Odd y.val → 0 ≤ w y) :
    (∑ y ∈ t, min (a (y.closestPredecessor s hs) / p ^ (y - y.closestPredecessor s hs).val)
      (w y)) ≤ ∑ x ∈ s, ∑' j : ℕ, min (a x / p ^ (2 * j + 1)) (w (x + (2 * j + 1 : ℕ))) := by
  classical
  let pred (y : ZMod n) : s := ⟨y.closestPredecessor s hs, y.closestPredecessor_mem hs⟩
  let d (y : ZMod n) : ℕ := (y - pred y).val
  let slot (y : ZMod n) : s × ℕ := (pred y, d y / 2)
  let cost (z : s × ℕ) : ℝ :=
    min (a z.1 / p ^ (2 * z.2 + 1)) (w (z.1 + (2 * z.2 + 1 : ℕ)))
  let π := ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2)
  have hπ (z : ZMod n) : π z = (z.val : ZMod 2) := ZMod.cast_eq_val z
  have hEven (x : s) : π x = 0 := by rw [hπ, ZMod.natCast_eq_zero_iff_even]; exact he _ x.property
  have hOdd (z : ZMod n) : π z = 1 ↔ Odd z.val := by rw [hπ, ZMod.natCast_eq_one_iff_odd]
  have hd (y : ZMod n) (hy : y ∈ t) : 2 * (d y / 2) + 1 = d y := by
    apply Nat.two_mul_div_two_add_one_of_odd
    apply (hOdd _).mp
    rw [map_sub, (hOdd y).mpr (ho y hy), hEven, sub_zero]
  -- Recover the odd mark from its slot, including when the forward step wraps around.
  have hslot (y : ZMod n) (hy : y ∈ t) :
      (slot y).1.val + (2 * (slot y).2 + 1 : ℕ) = y := by
    dsimp only [slot]
    rw [hd y hy, ZMod.natCast_zmod_val]
    abel
  have hinj : Set.InjOn slot (↑t : Set (ZMod n)) := by
    intro y hy z hz h
    rw [← hslot y hy, ← hslot z hz, h]
  have hcap (x : s) (j : ℕ) : 0 ≤ w (x.val + (2 * j + 1 : ℕ)) := by
    apply hw _ ((hOdd _).mp ?_)
    rw [map_add, hEven, zero_add, map_natCast, ZMod.natCast_eq_one_iff_odd]
    exact ⟨j, by omega⟩
  have hcost (z : s × ℕ) : 0 ≤ cost z :=
    le_min (div_nonneg (ha _ z.1.property) (pow_nonneg (zero_le_one.trans hp.le) _))
      (hcap z.1 z.2)
  have hsum : Summable cost := (summable_prod_of_nonneg hcost).mpr
    ⟨fun x ↦ summable_min_div_pow_two_mul_add_one (a x) hp _ (Filter.Eventually.of_forall (hcap x)),
      (hasSum_fintype _).summable⟩
  calc
    _ = ∑ z ∈ t.image slot, cost z := by
      rw [sum_image hinj]
      refine sum_congr rfl fun y hy ↦ ?_
      dsimp only [cost, slot, pred]
      rw [hd y hy]
      simpa only [slot, hd y hy] using
        congrArg (fun z ↦ min (a (pred y) / p ^ d y) (w z)) (hslot y hy).symm
    _ ≤ ∑' z, cost z := hsum.sum_le_tsum _ (fun z _ ↦ hcost z)
    _ = _ := by
      rw [hsum.tsum_prod, tsum_fintype]
      exact sum_coe_sort s (fun x ↦ ∑' j : ℕ,
        min (a x / p ^ (2 * j + 1)) (w (x + (2 * j + 1 : ℕ))))

end TauCeti
