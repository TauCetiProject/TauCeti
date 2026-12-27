/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BCHGroup

/-!
# Evaluation of the Baker–Campbell–Hausdorff series

For `x` and `y` in any Lie algebra over `ℚ`, `TauCeti.bchSeriesTerm x y n` is the image of
`TauCeti.FreeLieAlgebra.bchTerm n` under the Lie homomorphism sending `X` to `x` and `Y` to `y`.
By `TauCeti.FreeLieAlgebra.decompose_eq_bchTerm`, one can read this homogeneous term from
Dynkin's formula at any cutoff at least `n` (see `TauCeti.Algebra.Lie.Free.Dynkin.Formula`).
The evaluated terms through degree three are
`0`, `x + y`, `½ ⁅x, y⁆` and `1/12 (⁅x, ⁅x, y⁆⁆ + ⁅y, ⁅y, x⁆⁆)`.
By `LieHom.map_bchSeriesTerm`, a Lie homomorphism between rational Lie algebras preserves
each term even when the homomorphism is defined over another commutative ring.
The degree-`(n + 1)` term lies in the `n`-th term of the lower central series
(`TauCeti.bchSeriesTerm_succ_mem_lowerCentralSeries`), so in a nilpotent Lie algebra the series is
finite, and its sum is the BCH product `TauCeti.bch` (`TauCeti.bch_eq_sum_bchSeriesTerm`).

Given a topology on the Lie algebra, `TauCeti.bchSum x y` sums these evaluations by degree.
It is defined for every pair and takes the value zero if the series is not summable
(`TauCeti.bchSum_eq_zero_of_not_summable`). This convention makes no assertion of convergence.
When the series is summable, it converges to `bchSum x y` (`Summable.hasSum_bchSum`).
In a Hausdorff space any sum equals this value (`HasSum.bchSum_eq`).
If `⁅x, y⁆` commutes with both inputs, every term of degree greater than two vanishes.
The series then converges to `x + y + ½ ⁅x, y⁆` in any topology
(`TauCeti.hasSum_bchSeriesTerm_of_lie_lie_eq_zero`), and this is also the value of
`bchSum x y` (`TauCeti.bchSum_eq_of_lie_lie_eq_zero`).
For commuting inputs only the linear term can be nonzero, so the series converges to `x + y`
(`TauCeti.hasSum_bchSeriesTerm_of_lie_eq_zero`). In particular, `bchSum 0 y = y` and
`bchSum x 0 = x` hold on the entire coordinate axes.

Both evaluation and the total value use a Lie algebra over `ℚ`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer (1989), Chapter II, §6,
  for the formal Baker–Campbell–Hausdorff series.
-/

public section

namespace TauCeti

local notation "𝔣" => _root_.FreeLieAlgebra ℚ (Fin 2)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- The degree-`n` BCH term evaluated at `x` and `y` in a Lie algebra over `ℚ`. -/
noncomputable def bchSeriesTerm (x y : L) (n : ℕ) : L :=
  _root_.FreeLieAlgebra.lift ℚ ![x, y] (FreeLieAlgebra.bchTerm n : 𝔣)

/-- The free Lie lift of `X ↦ x`, `Y ↦ y` evaluates the homogeneous BCH term. -/
theorem bchSeriesTerm_def (x y : L) (n : ℕ) :
    bchSeriesTerm x y n =
      _root_.FreeLieAlgebra.lift ℚ ![x, y] (FreeLieAlgebra.bchTerm n : 𝔣) := (rfl)

/-- An `R`-linear Lie homomorphism between rational Lie algebras preserves each BCH term. -/
-- Map before the low-degree formulas introduce rational scalar multiples.
@[simp↓]
theorem _root_.LieHom.map_bchSeriesTerm {L' : Type*} [LieRing L'] [LieAlgebra ℚ L']
    {R : Type*} [CommRing R] [LieAlgebra R L] [LieAlgebra R L']
    (f : L →ₗ⁅R⁆ L') (x y : L) (n : ℕ) :
    f (bchSeriesTerm x y n) = bchSeriesTerm (f x) (f y) n := by
  simp only [bchSeriesTerm_def, ← f.toRatLieHom_apply, ← LieHom.comp_apply,
    FreeLieAlgebra.comp_lift_pair]

/-- The degree-`(n + 1)` BCH term lies in the `n`-th term of the lower central series, since it is a
combination of brackets of `n + 1` elements. -/
theorem bchSeriesTerm_succ_mem_lowerCentralSeries (x y : L) (n : ℕ) :
    bchSeriesTerm x y (n + 1) ∈ LieModule.lowerCentralSeries ℚ L L n := by
  rw [bchSeriesTerm_def]
  refine LieIdeal.map_lowerCentralSeries_le n (LieIdeal.mem_map ?_)
  rw [← LieSubmodule.mem_toSubmodule, FreeLieAlgebra.lowerCentralSeries_toSubmodule_eq_iSup]
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (Nat.lt_succ_self n)
    (FreeLieAlgebra.bchTerm (n + 1)).property)

/-- **The BCH product is the sum of the BCH series.** In a nilpotent Lie algebra over `ℚ` of class
at most `c`, the terms of degree greater than `c` vanish, and the remaining ones add up to the BCH
product. -/
theorem bch_eq_sum_bchSeriesTerm [LieRing.IsNilpotent L] {c : ℕ}
    (hc : LieModule.lowerCentralSeries ℚ L L c = ⊥) (x y : L) :
    bch x y = ∑ n ∈ Finset.range (c + 1), bchSeriesTerm x y n := by
  rw [bch_eq_liftQ x y (LieHom.lowerCentralSeries_le_ker _ hc),
    ← FreeLieAlgebra.mk_sum_range_bchTerm, LieIdeal.liftQ_apply, map_sum]
  simp only [bchSeriesTerm_def]

/-- The BCH series has zero constant term. -/
@[simp]
theorem bchSeriesTerm_zero (x y : L) : bchSeriesTerm x y 0 = 0 := by
  simp [bchSeriesTerm_def]

/-- The linear BCH term is the sum of the inputs. -/
@[simp]
theorem bchSeriesTerm_one (x y : L) : bchSeriesTerm x y 1 = x + y := by
  simp [bchSeriesTerm_def]

/-- The quadratic BCH term is half the bracket of the inputs. -/
@[simp]
theorem bchSeriesTerm_two (x y : L) : bchSeriesTerm x y 2 = (1 / 2 : ℚ) • ⁅x, y⁆ := by
  simp [bchSeriesTerm_def]

/-- The cubic BCH term is the sum of the two repeated brackets divided by twelve. -/
@[simp]
theorem bchSeriesTerm_three (x y : L) :
    bchSeriesTerm x y 3 = (1 / 12 : ℚ) • (⁅x, ⁅x, y⁆⁆ + ⁅y, ⁅y, x⁆⁆) := by
  simp [bchSeriesTerm_def]

/-- If the bracket commutes with both inputs, every BCH term above degree two vanishes. -/
theorem bchSeriesTerm_eq_zero_of_lie_lie_eq_zero {x y : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0)
    (hy : ⁅y, ⁅x, y⁆⁆ = 0) {n : ℕ} (hn : 2 < n) : bchSeriesTerm x y n = 0 := by
  rw [bchSeriesTerm_def, ← LieHom.mem_ker]
  apply FreeLieAlgebra.lowerCentralSeries_two_le_ker_lift hx hy
  -- The second lower central ideal contains every homogeneous piece of degree at least three.
  rw [← LieSubmodule.mem_toSubmodule, ← FreeLieAlgebra.degreeTail_eq_lowerCentralSeries]
  exact DirectSum.le_degreeTail _ _ (by simpa using Nat.succ_le_of_lt hn)
    (FreeLieAlgebra.bchTerm n).property

/-- For commuting inputs every BCH term except the linear one vanishes. -/
theorem bchSeriesTerm_eq_zero_of_lie_eq_zero {x y : L} (h : ⁅x, y⁆ = 0) {n : ℕ} (hn : n ≠ 1) :
    bchSeriesTerm x y n = 0 := by
  obtain rfl | rfl | hn' : n = 0 ∨ n = 2 ∨ 2 < n := by omega
  · exact bchSeriesTerm_zero x y
  · rw [bchSeriesTerm_two, h, smul_zero]
  · exact bchSeriesTerm_eq_zero_of_lie_lie_eq_zero (by rw [h, lie_zero]) (by rw [h, lie_zero]) hn'

/-- With first input zero, the BCH term vanishes in every degree other than one. -/
@[simp]
theorem bchSeriesTerm_zero_left_of_ne_one (y : L) {n : ℕ} (hn : n ≠ 1) :
    bchSeriesTerm 0 y n = 0 :=
  bchSeriesTerm_eq_zero_of_lie_eq_zero (zero_lie y) hn

/-- With second input zero, the BCH term vanishes in every degree other than one. -/
@[simp]
theorem bchSeriesTerm_zero_right_of_ne_one (x : L) {n : ℕ} (hn : n ≠ 1) :
    bchSeriesTerm x 0 n = 0 :=
  bchSeriesTerm_eq_zero_of_lie_eq_zero (lie_zero x) hn

/-- Every term of the BCH series of `-x` and `x` vanishes. -/
@[simp]
theorem bchSeriesTerm_neg_self (x : L) (n : ℕ) : bchSeriesTerm (-x) x n = 0 := by
  obtain rfl | hn := eq_or_ne n 1
  · rw [bchSeriesTerm_one, neg_add_cancel]
  · exact bchSeriesTerm_eq_zero_of_lie_eq_zero (by rw [neg_lie, lie_self, neg_zero]) hn

variable [TopologicalSpace L]

/-- The total value of the BCH series, with value zero when the terms are not summable. -/
noncomputable def bchSum (x y : L) : L := ∑' n, bchSeriesTerm x y n

/-- The BCH series is the `tsum` of its homogeneous terms evaluated at the given pair. -/
theorem bchSum_def (x y : L) : bchSum x y = ∑' n, bchSeriesTerm x y n := (rfl)

/-- A summable BCH series converges to its total value. -/
theorem _root_.Summable.hasSum_bchSum {x y : L} (h : Summable (bchSeriesTerm x y)) :
    HasSum (bchSeriesTerm x y) (bchSum x y) := by
  rw [bchSum_def]
  exact h.hasSum

/-- In a Hausdorff space the total BCH value equals any sum of the series. -/
theorem _root_.HasSum.bchSum_eq [T2Space L] {x y s : L} (h : HasSum (bchSeriesTerm x y) s) :
    bchSum x y = s := by
  rw [bchSum_def, h.tsum_eq]

/-- The value of the BCH series at a pair with nonsummable terms is zero. -/
@[simp]
theorem bchSum_eq_zero_of_not_summable {x y : L} (h : ¬ Summable (bchSeriesTerm x y)) :
    bchSum x y = 0 := by
  rw [bchSum_def, tsum_eq_zero_of_not_summable h]

/-- If the bracket commutes with both inputs, the BCH value is their sum plus half the bracket. -/
theorem bchSum_eq_of_lie_lie_eq_zero {x y : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0)
    (hy : ⁅y, ⁅x, y⁆⁆ = 0) : bchSum x y = x + y + (1 / 2 : ℚ) • ⁅x, y⁆ := by
  rw [bchSum_def, tsum_eq_sum (s := Finset.Iic 2)]
  · simp [← Nat.range_succ_eq_Iic, Finset.sum_range_succ]
  · intro n hn
    exact bchSeriesTerm_eq_zero_of_lie_lie_eq_zero hx hy (by simpa using hn)

/-- If the bracket commutes with both inputs, the BCH series converges to their sum plus
half the bracket. -/
theorem hasSum_bchSeriesTerm_of_lie_lie_eq_zero {x y : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0)
    (hy : ⁅y, ⁅x, y⁆⁆ = 0) : HasSum (bchSeriesTerm x y) (x + y + (1 / 2 : ℚ) • ⁅x, y⁆) := by
  rw [← bchSum_eq_of_lie_lie_eq_zero hx hy]
  apply Summable.hasSum_bchSum
  exact summable_of_ne_finset_zero (s := Finset.Iic 2) fun n hn =>
    bchSeriesTerm_eq_zero_of_lie_lie_eq_zero hx hy (by simpa using hn)

/-- For commuting inputs the BCH series converges to the sum of the inputs. -/
theorem hasSum_bchSeriesTerm_of_lie_eq_zero {x y : L} (h : ⁅x, y⁆ = 0) :
    HasSum (bchSeriesTerm x y) (x + y) := by
  simpa only [h, smul_zero, add_zero] using
    hasSum_bchSeriesTerm_of_lie_lie_eq_zero (x := x) (y := y) (by rw [h, lie_zero])
      (by rw [h, lie_zero])

/-- The BCH terms of two commuting elements are summable. -/
theorem summable_bchSeriesTerm_of_lie_eq_zero {x y : L} (h : ⁅x, y⁆ = 0) :
    Summable (bchSeriesTerm x y) :=
  (hasSum_bchSeriesTerm_of_lie_eq_zero h).summable

/-- The BCH series with first input zero converges to the second input. -/
@[simp]
theorem hasSum_bchSeriesTerm_zero_left (y : L) : HasSum (bchSeriesTerm 0 y) y := by
  simpa only [zero_add] using hasSum_bchSeriesTerm_of_lie_eq_zero (zero_lie y)

/-- The BCH series with second input zero converges to the first input. -/
@[simp]
theorem hasSum_bchSeriesTerm_zero_right (x : L) : HasSum (bchSeriesTerm x 0) x := by
  simpa only [add_zero] using hasSum_bchSeriesTerm_of_lie_eq_zero (lie_zero x)

/-- The BCH terms are summable when the first input is zero. -/
@[simp]
theorem summable_bchSeriesTerm_zero_left (y : L) : Summable (bchSeriesTerm 0 y) :=
  summable_bchSeriesTerm_of_lie_eq_zero (zero_lie y)

/-- The BCH terms are summable when the second input is zero. -/
@[simp]
theorem summable_bchSeriesTerm_zero_right (x : L) : Summable (bchSeriesTerm x 0) :=
  summable_bchSeriesTerm_of_lie_eq_zero (lie_zero x)

/-- The BCH series of two commuting elements is their sum. -/
theorem bchSum_eq_add_of_lie_eq_zero {x y : L} (h : ⁅x, y⁆ = 0) :
    bchSum x y = x + y := by
  rw [bchSum_eq_of_lie_lie_eq_zero (by rw [h, lie_zero]) (by rw [h, lie_zero]), h, smul_zero,
    add_zero]

/-- Zero is a right identity for the BCH series. -/
@[simp]
theorem bchSum_zero (x : L) : bchSum x 0 = x := by
  rw [bchSum_eq_add_of_lie_eq_zero (lie_zero x), add_zero]

/-- Zero is a left identity for the BCH series. -/
@[simp]
theorem zero_bchSum (y : L) : bchSum 0 y = y := by
  rw [bchSum_eq_add_of_lie_eq_zero (zero_lie y), zero_add]

end TauCeti
