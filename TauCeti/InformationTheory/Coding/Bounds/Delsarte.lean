/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.DistanceDistribution
public import TauCeti.InformationTheory.Coding.Krawtchouk.Kernel
import Mathlib.Algebra.Order.Star.Int
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Delsarte's inequalities and linear-programming bound

For each degree `k`, `TauCeti.posSemidef_krawtchouk_hammingDist` gives a positive semidefinite
integer matrix with entries `Kₖ(d(x,y))` on words. Summing its entries on a code gives
`Finset.sum_distanceDistribution_mul_krawtchouk_nonneg`.
For a nonempty code with separation at least `d`, `Finset.card_nsmul_le_of_krawtchouk`
bounds `#C • f 0` by the value at zero of a feasible Krawtchouk expansion. Over the reals,
a positive constant coefficient `f 0` lets us divide to obtain an upper bound on `#C`.

## References

For the projection decomposition of the Hamming scheme, see C. Godsil,
*Generalized Hamming Schemes* (arXiv:1011.1044), §4, equation (4.2).

These inequalities and the linear-programming method are due to Philippe Delsarte. For the
binary case see Guruswami, Rudra and Sudan, *Essential Coding Theory* (August 2025), §8.2,
constraint (8.4) and inequalities (8.8)–(8.10), pp. 165–166.
-/

public section

open Finset TauCeti

namespace Finset

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (C : Finset (ι → α))

/-- **Delsarte's inequalities**: every Krawtchouk transform coefficient of a code's
unnormalized distance distribution is nonnegative. -/
theorem sum_distanceDistribution_mul_krawtchouk_nonneg (k : ℕ) :
    0 ≤ ∑ i ∈ range (Fintype.card ι + 1),
      (C.distanceDistribution i : ℤ) * krawtchouk (Fintype.card α) (Fintype.card ι) k i := by
  rw [C.sum_distanceDistribution_mul_krawtchouk k]
  simp_rw [← C.sum_coe_sort]
  simpa only [Matrix.submatrix_apply, Matrix.of_apply, Int.cast_id] using
    ((posSemidef_krawtchouk_hammingDist ι α ℤ k).submatrix (fun x : C ↦ x.val)).sum_entries_nonneg

/-- **Delsarte's linear-programming bound** in dual form. Let `C` be a nonempty code whose
distinct words have Hamming distance at least `d`. If the Krawtchouk expansion with coefficients
`f` is nonpositive at distances from `d` to the length and its positive-degree coefficients are
nonnegative, then its value at zero bounds `#C • f 0`. -/
theorem card_nsmul_le_of_krawtchouk {R : Type*} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] [PosSMulReflectLE ℕ R]
    (hC : C.Nonempty) {d : ℕ} (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (f : ℕ → R) (hf : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → 0 ≤ f k)
    (hneg : ∀ i, d ≤ i → i ≤ Fintype.card ι → ∑ k ∈ range (Fintype.card ι + 1),
      krawtchouk (Fintype.card α) (Fintype.card ι) k i • f k ≤ 0) :
    #C • f 0 ≤ ∑ k ∈ range (Fintype.card ι + 1),
      krawtchouk (Fintype.card α) (Fintype.card ι) k 0 • f k := by
  let I := range (Fintype.card ι + 1)
  let K := krawtchouk (Fintype.card α) (Fintype.card ι)
  have hI : {0} ⊆ I := singleton_subset_iff.mpr (mem_range.mpr (Nat.succ_pos _))
  -- Multiply by the code size. All factors acting on the coefficients are integers.
  refine le_of_smul_le_smul_left ?_ hC.card_pos
  calc
    #C • #C • f 0 = ∑ k ∈ ({0} : Finset ℕ),
        (∑ i ∈ I, (C.distanceDistribution i : ℤ) * K k i) • f k := by
      have hmass : ∑ i ∈ I, (C.distanceDistribution i : ℤ) = (#C : ℤ) ^ 2 := by
        exact_mod_cast C.sum_distanceDistribution
      simp only [sum_singleton, K, krawtchouk_zero, mul_one, hmass]
      rw [sq, mul_smul]
      simp
    _ ≤ ∑ k ∈ I, (∑ i ∈ I, (C.distanceDistribution i : ℤ) * K k i) • f k := by
      refine sum_le_sum_of_subset_of_nonneg hI fun k hk hk0 ↦
        zsmul_nonneg (hf k ?_ (Nat.le_of_lt_succ (mem_range.mp hk)))
          (C.sum_distanceDistribution_mul_krawtchouk_nonneg k)
      exact Nat.one_le_iff_ne_zero.mpr (mt mem_singleton.mpr hk0)
    _ = ∑ i ∈ I, C.distanceDistribution i • ∑ k ∈ I, K k i • f k := by
      simp only [sum_smul, mul_smul, natCast_zsmul, smul_sum]
      rw [sum_comm]
    _ ≤ ∑ i ∈ ({0} : Finset ℕ), C.distanceDistribution i • ∑ k ∈ I, K k i • f k := by
      refine sum_le_sum_of_subset_of_nonpos hI fun i _ hi0 ↦ ?_
      by_cases h : C.distanceDistribution i = 0
      · simp [h]
      obtain ⟨x, hx, y, hy, rfl⟩ := C.distanceDistribution_ne_zero_iff.mp h
      have hxy : x ≠ y := by simpa [hammingDist_eq_zero] using hi0
      exact smul_nonpos_of_nonneg_of_nonpos (Nat.zero_le _)
        (hneg _ (hd x hx y hy hxy) hammingDist_le_card_fintype)
    _ = #C • ∑ k ∈ I, K k 0 • f k := by simp

end Finset
