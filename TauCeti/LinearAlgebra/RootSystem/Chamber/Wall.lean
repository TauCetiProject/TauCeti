/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Dominance

/-!
# Positive roots on the walls of the dominant chamber

At a point of the coweight space where all simple roots are positive, all positive roots are
positive (`RootPairing.root'_pos_of_isPos`). This file treats the points where one simple root `αᵢ`
may be zero and the others are positive, such as the points of the open facet `αᵢ = 0` of the
dominant chamber. If the pairing is reduced, every positive root other than `αᵢ` is positive there,
because another simple root occurs in it.

## Main results

* `RootPairing.Base.root'_pos_of_isPos_of_ne`: where one simple root is nonnegative and the others
  are positive, every other positive root is positive.
-/

public section

open TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [Preorder R] [IsOrderedAddMonoid R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- In a reduced pairing, a positive root other than the simple root `αᵢ` is positive wherever
`αᵢ` is nonnegative and the other simple roots are positive. -/
theorem Base.root'_pos_of_isPos_of_ne [P.IsReduced] (b : P.Base) {i : ι}
    (hi : i ∈ b.support) {z : N} (hz0 : 0 ≤ P.root' i z)
    (hz : ∀ l ∈ b.support, l ≠ i → 0 < P.root' l z) {j : ι} (hj : b.IsPos j) (hji : j ≠ i) :
    0 < P.root' j z := by
  let := P.indexNeg
  obtain ⟨n, hn⟩ := (P.rootLE_iff_exists_nat b).mp ((P.rootLE_zero_left_iff b _).mpr
    (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b j).mpr hj)))
  rw [sub_zero] at hn
  have hneg : P.root j ≠ -P.root i := fun h ↦ by
    have : j = -i := P.root.injective (by rw [h, root_neg_index])
    exact (Base.IsPos.neg_iff_not b i).mp (by rwa [← this]) (b.isPos_of_mem_support hi)
  -- some other simple root occurs in `αⱼ`
  obtain ⟨l, hl, hli, hnl⟩ : ∃ l ∈ b.support, l ≠ i ∧ n l ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_single_of_mem i hi fun l hl hli ↦ by rw [h l hl hli, zero_smul]] at hn
    have := LinearIndependent.pair_iff.mp (IsReduced.linearIndependent P hji hneg) 1 (-(n i : R))
      (by rw [hn, one_smul, neg_smul, Nat.cast_smul_eq_nsmul, add_neg_cancel])
    exact one_ne_zero this.1
  have hsum : P.root' j z = ∑ l ∈ b.support, n l • P.root' l z := by
    simp only [root', hn, map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  have : AddLeftStrictMono R := ⟨fun a _ _ h ↦ (OrderIso.addLeft a).strictMono h⟩
  rw [hsum]
  refine Finset.sum_pos' (fun m hm ↦ ?_) ⟨l, hl, nsmul_pos (hz l hl hli) hnl⟩
  rcases eq_or_ne m i with rfl | h
  · exact nsmul_nonneg hz0 _
  · exact nsmul_nonneg (hz m hm h).le _

end RootPairing
